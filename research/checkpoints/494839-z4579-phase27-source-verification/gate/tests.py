#!/usr/bin/env python3
"""Synthetic controller tests. No Lean, network, retained payload, or original archive."""
import argparse
import base64
import copy
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import time
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("cp114_controller", HERE / "controller.py")
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
EXPECTED_TESTS = 37

class ControllerTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="p196-cp114-synthetic-", dir=os.environ.get("RUNNER_TEMP"))
        self.root = Path(self.temporary.name)
        self.module = "P196.Test.Import"
        self.data = b"synthetic original object\x00\x01\n"
        self.source = C.pin_bytes(b"synthetic source\n")
        self.object = C.pin_bytes(self.data)

    def tearDown(self):
        self.temporary.cleanup()

    def make_tar(self, entries):
        path = self.root / ("synthetic-" + str(time.monotonic_ns()) + ".tar")
        with tarfile.open(path, "w") as archive:
            for name, kind, data in entries:
                entry = tarfile.TarInfo(name)
                if kind == "directory":
                    entry.type = tarfile.DIRTYPE
                    archive.addfile(entry)
                elif kind == "link":
                    entry.type = tarfile.SYMTYPE
                    entry.linkname = "../../outside"
                    archive.addfile(entry)
                else:
                    entry.size = len(data)
                    archive.addfile(entry, io.BytesIO(data))
        return path

    def tar_records(self):
        selected_path = ".lake/build/lib/lean/P196/Test/Import.olean"
        ignored_path = ".lake/kernel-replay-ok.json"
        ignored = b'{"synthetic":true}\n'
        cache = {
            selected_path: {"archive_type": "regular", **self.object},
            ignored_path: {"archive_type": "regular", **C.pin_bytes(ignored)},
        }
        selected = [{"module": self.module, "inner_path": selected_path, "object": self.object}]
        return selected_path, ignored_path, ignored, cache, selected

    def activation(self):
        stage, parent, active, tree = "c"*40, "b"*40, "a"*40, "d"*40
        old = {"schema": "synthetic", "ready": False, "source_stage_commit": stage,
               "source_stage_tree": tree, "preserved": [1, 2, 3]}
        previous = (json.dumps(old, indent=2) + "\n").encode()
        current = previous.replace(b'"ready": false', b'"ready": true')
        cfg = C.strict_json(current)
        old_hash = hashlib.sha256(previous).hexdigest()
        new_hash = hashlib.sha256(current).hexdigest()
        old_workflow = ("env:\n  P196_INPUTS_SHA256: " + old_hash + "\n").encode()
        new_workflow = old_workflow.replace(old_hash.encode(), new_hash.encode())
        workflow_path = self.root / C.WORKFLOW
        workflow_path.parent.mkdir(parents=True)
        workflow_path.write_bytes(new_workflow)
        responses = {
            ("rev-parse", "HEAD"): (active+"\n").encode(),
            ("rev-list", "--parents", "-n", "1", "HEAD"): (active+" "+parent+"\n").encode(),
            ("rev-list", "--parents", "-n", "1", parent): (parent+" "+stage+"\n").encode(),
            ("rev-parse", stage+"^{tree}"): (tree+"\n").encode(),
            ("show", parent+":"+C.GATE+"/gate/INPUTS.json"): previous,
            ("show", parent+":"+C.WORKFLOW): old_workflow,
            ("diff", "--name-status", parent, active):
                ("M\t"+C.GATE+"/gate/INPUTS.json\nM\t"+C.WORKFLOW+"\n").encode(),
        }
        env = {"GITHUB_REPOSITORY": C.REPOSITORY, "GITHUB_EVENT_NAME": "push",
               "GITHUB_REF": "refs/heads/"+C.BRANCH, "GITHUB_RUN_ATTEMPT": "1",
               "GITHUB_WORKFLOW_REF": C.REPOSITORY+"/"+C.WORKFLOW+"@refs/heads/"+C.BRANCH,
               "P196_INPUTS_SHA256": new_hash, "GITHUB_SHA": active, "GITHUB_RUN_ID": "123"}
        return current, cfg, responses, env

    def test_01_duplicate_json_rejected(self):
        self.assertEqual(C.strict_json(b'{"a":1,"b":[2]}'), {"a": 1, "b": [2]})
        for raw in (b'{"a":1,"a":2}', b'{"x":{"a":1,"a":2}}'):
            with self.assertRaises(RuntimeError):
                C.strict_json(raw)

    def test_02_exact_pin_and_corruption(self):
        expected = C.pin_bytes(b"abc")
        self.assertEqual(expected["sha256"], "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
        C.verify_bytes(b"abc", expected, "synthetic")
        for key, value in (("bytes", 4), ("sha256", "0"*64), ("git_blob", "0"*40)):
            changed = dict(expected, **{key: value})
            with self.assertRaises(RuntimeError):
                C.verify_bytes(b"abc", changed, "synthetic")

    def test_03_archive_path_validation(self):
        self.assertEqual(C.safe_name("./.lake/build/file"), ".lake/build/file")
        for path in ("", ".", "./", "../file", "/file", "a/../file", "a//file", "a\\file", "a\0file"):
            with self.subTest(path=path), self.assertRaises(RuntimeError):
                C.safe_name(path)

    def test_04_gzip_size_and_integrity(self):
        packed = gzip.compress(self.data, mtime=0)
        self.assertEqual(C.bounded_gzip(packed, self.object), self.data)
        for expected in (dict(self.object, bytes=len(self.data)-1),
                         dict(self.object, sha256="0"*64)):
            with self.assertRaises(RuntimeError):
                C.bounded_gzip(packed, expected)
        with self.assertRaises((EOFError, OSError, RuntimeError)):
            C.bounded_gzip(packed[:-4], self.object)

    def test_05_raw_and_gzip_transports(self):
        for kind, data in (("raw", self.data), ("gzip", gzip.compress(self.data, mtime=0))):
            transport = {"kind": kind, "pin": C.pin_bytes(data)}
            self.assertEqual(C.decode_object(transport, data, self.module, self.object, self.source), self.data)

    def test_06_all_seven_envelope_schemas(self):
        shapes = [
            ("p196-qualified-new-forward-object-original-bytes-v1", "base64", "content", "object"),
            ("p196-qualified-original-object-base64-v1", "base64", "content", "object"),
            ("p196-original-lean-object-base64-v1", "base64", "content", "object"),
            ("p196-qualified-original-object-lossless-v1", "gzip+base64", "data", "original_object"),
            ("p196-original-lean-object-gzip-envelope-v1", "base64-gzip", "content", "original_object"),
            ("p196-lossless-original-lean-object-envelope-v1", "gzip+base64", "payload", "original_object"),
            ("p196-original-qualified-object-envelope-v1", "base64", "content", None),
        ]
        for schema, encoding, field, original_field in shapes:
            with self.subTest(schema=schema):
                payload = self.data if encoding == "base64" else gzip.compress(self.data, mtime=0)
                envelope = {"schema": schema, "module": self.module, "encoding": encoding,
                            field: base64.b64encode(payload).decode(), "source": self.source}
                if original_field is None:
                    envelope.update(self.object)
                else:
                    envelope[original_field] = self.object
                raw = (json.dumps(envelope)+"\n").encode()
                description = {"schema": schema, "encoding": encoding, "content_field": field,
                               "original_field": original_field}
                if encoding != "base64":
                    description["compressed"] = C.pin_bytes(payload)
                transport = {"kind": "envelope", "pin": C.pin_bytes(raw), "envelope": description}
                self.assertEqual(C.decode_object(transport, raw, self.module, self.object, self.source), self.data)

    def test_07_envelope_identity_failures(self):
        original = {"schema": "synthetic-v1", "module": self.module, "encoding": "base64",
                    "content": base64.b64encode(self.data).decode(), "object": self.object, "source": self.source}
        spec = {"schema": "synthetic-v1", "encoding": "base64", "content_field": "content",
                "original_field": "object"}
        changes = [("module", "P196.Test.Other"), ("source", dict(self.source, sha256="0"*64)),
                   ("object", dict(self.object, bytes=3)), ("content", "!invalid-base64!")]
        for key, value in changes:
            envelope = dict(original, **{key: value})
            raw = json.dumps(envelope).encode()
            transport = {"kind": "envelope", "pin": C.pin_bytes(raw), "envelope": spec}
            with self.subTest(key=key), self.assertRaises((RuntimeError, ValueError)):
                C.decode_object(transport, raw, self.module, self.object, self.source)

    def test_08_graph_cycle_and_missing_import(self):
        with self.assertRaises(RuntimeError):
            C.graph_order({"P196.A": ["P196.B"], "P196.B": ["P196.A"]}, ["P196.A"])
        with self.assertRaises(RuntimeError):
            C.graph_order({"P196.A": ["P196.B"]}, ["P196.A"])
        self.assertEqual(C.graph_order({"P196.A": ["Std", "Lean.Meta"]}, ["P196.A"]), {"P196.A"})

    def test_09_subject_dependency_order(self):
        graph = {"P196.A": ["Std"], "P196.B": ["P196.A"]}
        self.assertEqual(C.graph_order(graph, ["P196.A", "P196.B"]), {"P196.A", "P196.B"})
        with self.assertRaises(RuntimeError):
            C.graph_order(graph, ["P196.B", "P196.A"])

    def test_10_frozen_metadata_scope(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        self.assertEqual(len(C.validate_scope(manifest)), 232)
        self.assertEqual(len(manifest["subjects"]), 218)
        self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 424)

    def test_11_scope_changes_refused(self):
        original = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        for field in ("source", "count", "missing_import"):
            changed = copy.deepcopy(original)
            if field == "source":
                changed["subjects"][0]["source"]["git_blob"] = "0"*40
            elif field == "count":
                changed["scope"]["old_source_compiles"] = 1
            else:
                changed["imports"].pop(changed["original_objects"][0]["module"])
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                C.validate_scope(changed)

    def test_12_one_selective_tar_stream(self):
        path, ignored_path, ignored, cache, selected = self.tar_records()
        archive = self.make_tar([(".", "directory", b""), (path, "file", self.data),
                                 (ignored_path, "file", ignored)])
        library = self.root / "lib"
        original_extract = tarfile.TarFile.extractfile
        seen = []
        def extract(stream, member):
            seen.append(member.name)
            self.assertEqual(member.name, path)
            return original_extract(stream, member)
        with mock.patch.object(tarfile.TarFile, "extractfile", extract):
            result = C.read_foundation_tar(archive, cache, selected, library, 10, 1024)
        self.assertEqual(seen, [path])
        self.assertEqual(result["all_regular_members"], 2)
        self.assertEqual(result["unselected_payload_hashes_computed"], 0)
        self.assertEqual((library / C.module_file(self.module, ".olean")).read_bytes(), self.data)

    def test_13_tar_links_refused(self):
        path, ignored_path, ignored, cache, selected = self.tar_records()
        archive = self.make_tar([(path, "link", b"")])
        with self.assertRaises(RuntimeError):
            C.read_foundation_tar(archive, cache, selected, self.root / "lib", 10, 1024)

    def test_14_tar_missing_and_duplicate_members(self):
        path, ignored_path, ignored, cache, selected = self.tar_records()
        for index, entries in enumerate([[(ignored_path, "file", ignored)],
                                        [(path, "file", self.data), (path, "file", self.data)]]):
            archive = self.make_tar(entries)
            with self.subTest(index=index), self.assertRaises(RuntimeError):
                C.read_foundation_tar(archive, cache, selected, self.root / str(index), 10, 1024)

    def test_15_tar_sizes_hashes_and_member_bounds(self):
        path, ignored_path, ignored, cache, selected = self.tar_records()
        archive = self.make_tar([(path, "file", self.data), (ignored_path, "file", ignored)])
        scenarios = [
            (dict(cache, **{path: dict(cache[path], bytes=1)}), selected, 10, 1024),
            (cache, [dict(selected[0], object=dict(self.object, sha256="0"*64))], 10, 1024),
            (cache, selected, 0, 1024), (cache, selected, 10, 1)]
        for index, (records, wanted, members, size) in enumerate(scenarios):
            with self.subTest(index=index), self.assertRaises(RuntimeError):
                C.read_foundation_tar(archive, records, wanted, self.root / str(index), members, size)

    def test_16_tar_root_file_and_traversal_refused(self):
        for index, name in enumerate((".", "../escape")):
            archive = self.make_tar([(name, "file", self.data)])
            with self.subTest(name=name), self.assertRaises(RuntimeError):
                C.read_foundation_tar(archive, {}, [], self.root / str(index), 10, 1024)

    def test_17_process_success_records_stdout_stderr(self):
        out, err = self.root / "out", self.root / "err"
        record = C.run_process([os.sys.executable, "-c", "import sys;print('out');print('err',file=sys.stderr)"],
                               self.root, dict(os.environ), out, err, 5, 536870912, 1048576)
        self.assertEqual(record["returncode"], 0)
        self.assertIsNone(record["termination"])
        self.assertEqual(out.read_bytes(), b"out\n")
        self.assertEqual(err.read_bytes(), b"err\n")
        self.assertEqual(record["stdout"], C.pin_file(out))
        self.assertGreaterEqual(record["peak_rss_kib"], 1)

    def test_18_process_nonzero_is_preserved(self):
        out, err = self.root / "out", self.root / "err"
        record = C.run_process([os.sys.executable, "-c", "import sys;print('failed',file=sys.stderr);sys.exit(7)"],
                               self.root, dict(os.environ), out, err, 5, 536870912, 1048576)
        self.assertEqual(record["returncode"], 7)
        self.assertEqual(err.read_bytes(), b"failed\n")
        self.assertIsNone(record["termination"])

    def test_19_process_wall_timeout(self):
        record = C.run_process([os.sys.executable, "-c", "import time;time.sleep(30)"],
                               self.root, dict(os.environ), self.root/"out", self.root/"err",
                               0.15, 536870912, 1048576)
        self.assertEqual(record["termination"], "WALL_TIMEOUT")
        self.assertLess(record["returncode"], 0)
        self.assertLess(record["elapsed_seconds"], 5)

    def test_20_fast_log_limit_is_not_missed(self):
        record = C.run_process([os.sys.executable, "-c", "import os;os.write(1,b'x'*65536)"],
                               self.root, dict(os.environ), self.root/"out", self.root/"err",
                               5, 536870912, 1048576, 1024)
        self.assertEqual(record["termination"], "LOG_LIMIT")
        self.assertGreater(record["stdout"]["bytes"], 1024)

    def test_21_axiom_identity_and_private_names(self):
        module = "P196.Example"
        text = "'Example.first' depends on axioms: [propext, Quot.sound]\n" \
               "'_private.P196.Example.0.Example.second' does not depend on any axioms\n"
        records = C.audit_axioms(text, module, ["first", "second"])
        self.assertEqual(records[1]["axioms"], [])

    def test_22_axiom_rejections(self):
        cases = ["'Example.first' depends on axioms: [sorryAx]\n",
                 "'Other.first' depends on axioms: [propext]\n",
                 "'Example.first' depends on axioms: [propext]\n'Example.first' depends on axioms: []\n",
                 ""]
        for text in cases:
            with self.subTest(text=text), self.assertRaises(RuntimeError):
                C.audit_axioms(text, "P196.Example", ["first"])

    def test_23_exact_activation_inverse(self):
        raw, cfg, responses, env = self.activation()
        with mock.patch.dict(os.environ, env, clear=True), \
             mock.patch.object(C, "git_read", side_effect=lambda args: responses[tuple(args)]):
            result = C.validate_activation(raw, cfg, self.root)
        self.assertTrue(result["ready_only_inverse"])
        self.assertTrue(result["workflow_hash_only_inverse"])

    def test_24_inert_wrong_branch_and_repeat_refused(self):
        raw, cfg, responses, env = self.activation()
        scenarios = [({"ready": False}, {}), ({}, {"GITHUB_RUN_ATTEMPT": "2"}),
                     ({}, {"GITHUB_REF": "refs/heads/other"}), ({}, {"GITHUB_EVENT_NAME": "workflow_dispatch"})]
        for config_change, env_change in scenarios:
            with self.subTest(config=config_change, env=env_change), \
                 mock.patch.dict(os.environ, dict(env, **env_change), clear=True), \
                 mock.patch.object(C, "git_read", side_effect=lambda args: responses[tuple(args)]), \
                 self.assertRaises(RuntimeError):
                C.validate_activation(raw, dict(cfg, **config_change), self.root)

    def test_25_extra_mutation_and_parent_refused(self):
        raw, cfg, responses, env = self.activation()
        parent, active = "b"*40, "a"*40
        for kind in ("extra_path", "wrong_parent", "changed_config"):
            changed = dict(responses)
            current = raw
            local_cfg = cfg
            local_env = dict(env)
            if kind == "extra_path":
                changed[("diff", "--name-status", parent, active)] += b"M\tother\n"
            elif kind == "wrong_parent":
                changed[("rev-list", "--parents", "-n", "1", parent)] = (parent+" "+"e"*40+"\n").encode()
            else:
                current = raw.replace(b'"preserved": [', b'"changed": [')
                local_cfg = C.strict_json(current)
                local_env["P196_INPUTS_SHA256"] = hashlib.sha256(current).hexdigest()
            with self.subTest(kind=kind), mock.patch.dict(os.environ, local_env, clear=True), \
                 mock.patch.object(C, "git_read", side_effect=lambda args: changed[tuple(args)]), \
                 self.assertRaises(RuntimeError):
                C.validate_activation(current, local_cfg, self.root)

    def test_26_atomic_replacement_preserves_stale_temporary(self):
        path = self.root / "receipt.json"
        stale = self.root / "receipt.json.tmp"
        stale.write_bytes(b"prior incomplete bytes")
        C.atomic_json(path, {"first": 1})
        C.atomic_json(path, {"second": 2})
        self.assertEqual(C.strict_json(path.read_bytes()), {"second": 2})
        self.assertEqual(stale.read_bytes(), b"prior incomplete bytes")
        self.assertEqual([x for x in self.root.iterdir() if ".tmp-" in x.name], [])

    def test_27_original_object_envelope_is_lossless(self):
        envelope = C.original_envelope(self.data, self.module, self.source, {"returncode": 0})
        packed = base64.b64decode(envelope["data"], validate=True)
        self.assertEqual(gzip.decompress(packed), self.data)
        self.assertEqual(envelope["original_object"], self.object)
        self.assertFalse(envelope["canonical_acceptance"])
        self.assertFalse(envelope["old_object_recompiled"])

    def test_28_restoration_deadline_before_inner_payload(self):
        path, ignored_path, ignored, cache, selected = self.tar_records()
        archive = self.make_tar([(path, "file", self.data), (ignored_path, "file", ignored)])
        library = self.root / "lib"
        with self.assertRaises(RuntimeError):
            C.read_foundation_tar(archive, cache, selected, library, 10, 1024, time.monotonic()-1)
        self.assertFalse(library.exists())

    def test_29_invalid_git_pin_before_network(self):
        with mock.patch.object(C, "api_json", side_effect=AssertionError("network must not be reached")):
            for pin in (dict(self.object, git_blob="abc"), dict(self.object, bytes=-1),
                        dict(self.object, bytes=True), dict(self.object, bytes=67108865)):
                with self.subTest(pin=pin), self.assertRaises(RuntimeError):
                    C.git_blob(pin, "synthetic-token")

    def test_30_original_and_new_objects_resolve_in_one_import_root(self):
        old = self.root / "original-lib"
        new = self.root / "new-lib"
        shared = self.root / "import-lib"
        old.mkdir()
        new.mkdir()
        original = "P196.W20ScalarT240.Original"
        subject = "P196.W20ScalarT240.New"
        original_path = old / C.module_file(original, ".olean")
        original_path.parent.mkdir(parents=True)
        original_path.write_bytes(self.data)
        original_path.chmod(0o444)
        record = C.prepare_shared_import_root(old, new, shared, {original}, {subject})
        original_import = shared / C.module_file(original, ".olean")
        subject_import = shared / C.module_file(subject, ".olean")
        subject_path = new / C.module_file(subject, ".olean")
        self.assertEqual(record["original_imports"], 1)
        self.assertEqual(record["new_subject_destinations"], 1)
        self.assertEqual(record["original_payloads_read"], 0)
        self.assertTrue(original_import.is_file())
        self.assertEqual(original_import.resolve(strict=True), original_path.resolve(strict=True))
        self.assertEqual(original_import.read_bytes(), self.data)
        self.assertTrue(subject_import.is_symlink())
        self.assertFalse(subject_import.exists())
        subject_path.parent.mkdir(parents=True)
        subject_path.write_bytes(b"synthetic new object")
        self.assertEqual(subject_import.resolve(strict=True), subject_path.resolve(strict=True))
        self.assertEqual(subject_import.read_bytes(), b"synthetic new object")
        self.assertEqual(original_import.read_bytes(), self.data)
        self.assertEqual(original_path.stat().st_mode & 0o222, 0)
        self.assertEqual(list(new.rglob("*.olean")), [subject_path])
        self.assertEqual({r["module"] for r in record["links"]}, {original, subject})
        with self.assertRaises(RuntimeError):
            C.prepare_shared_import_root(old, new, shared, {original}, {subject})
        subject_path.unlink()
        with self.assertRaises(RuntimeError):
            C.prepare_shared_import_root(old, new, self.root / "overlap", {original}, {original})
        self.assertFalse((self.root / "overlap").exists())
        with self.assertRaises(RuntimeError):
            C.prepare_shared_import_root(old, new, self.root / "missing", {"P196.Absent"}, {subject})
        self.assertFalse((self.root / "missing").exists())

    def prior_official_metadata(self, manifest):
        prior = manifest["prior_official"]["second_run"]
        original = {"schema": "p196-cp114-six-source-verification-result-v1",
                    "status": "SUBJECT_FAILURES_PRESERVED",
                    "activation": {"commit": prior["source_commit"], "run_id": str(prior["run_id"]),
                                   "run_attempt": 1},
                    "official_subjects": 6, "native_invocations": 5, "restored_original_count": 219,
                    "original_labeled_local_outcome": "UNKNOWN",
                    "canonical_acceptance": False, "ledger_changed": False,
                    "old_source_compiles": 0, "old_proof_replays": 0,
                    "old_kernel_object_keys_recomputed": 0, "original_actions_artifact_downloads": 0,
                    "successful_subjects": prior["successful_subjects"],
                    "subjects": copy.deepcopy(prior["subject_rows"])}
        auth = {"schema": "p196-cp114-two-official-original-objects-intake-v1",
                "status": "TWO_ORIGINAL_SUCCESSFUL_OBJECTS_PRESERVED_NOT_REPLAYED",
                "run_id": 51898050315, "job_id": 160454741634,
                "source_result": C.PRIOR_OFFICIAL_RESULT,
                "original_labeled_local_outcome": "UNKNOWN",
                "native_invocations_by_custodian": 0,
                "old_foundation_payload_reads_by_custodian": 0,
                "canonical_acceptance": False, "ledger_changed": False, "objects": []}
        for row in manifest["original_objects"]:
            if row["module"] in C.REUSED_OFFICIAL_OBJECTS:
                auth["objects"].append({"module": row["module"], "source": row["source"],
                    "object": row["object"], "original_execution": copy.deepcopy(row["original_execution"]),
                    "printed_axioms": copy.deepcopy(row["printed_axioms"]),
                    "lossless_envelope_checked": True, "duplicate_output_copy_exact": True,
                    "new_compile_in_intake": False, "replayed": False,
                    "envelope_pin": C.pin_bytes(b"synthetic envelope metadata")})
        return original, auth

    def test_31_two_original_successes_authenticated_without_replay(self):
        basis_raw = (HERE / "OFFICIAL_AUTHENTICATION_BASIS.json").read_bytes()
        C.verify_bytes(basis_raw, C.OFFICIAL_AUTHENTICATION_BASIS, "fixture official authentication basis")
        manifest = C.strict_json(basis_raw)
        manifest["prior_official"] = manifest["prior_official"]["previous_prior_official"]
        original, auth = self.prior_official_metadata(manifest)
        receipt = C.authenticate_reused_official(manifest, original, auth)
        original_rows = {r["module"]: r for r in original["subjects"]}
        self.assertEqual([r["module"] for r in receipt["objects"]], list(C.REUSED_OFFICIAL_OBJECTS))
        for row in receipt["objects"]:
            self.assertEqual(row["original_execution"], original_rows[row["module"]]["execution"])
        self.assertEqual(receipt["new_compile_count"], 0)
        self.assertEqual(receipt["proof_replay_count"], 0)
        changes = ("commit", "run", "count", "success_set", "cost", "returncode", "object",
                   "axiom", "replay", "source", "transport", "custody_result", "duplicate")
        for change in changes:
            bad_manifest, bad_original, bad_auth = copy.deepcopy((manifest, original, auth))
            retained = next(r for r in bad_manifest["original_objects"]
                            if r["module"] == bad_auth["objects"][0]["module"])
            if change == "commit":
                bad_original["activation"]["commit"] = "0"*40
            elif change == "run":
                bad_original["activation"]["run_id"] = "0"
            elif change == "count":
                bad_original["native_invocations"] = 6
            elif change == "success_set":
                bad_original["successful_subjects"].append(C.SUBJECTS[0][0])
            elif change == "cost":
                bad_original["subjects"][0]["execution"]["elapsed_seconds"] += 1
                bad_auth["objects"][0]["original_execution"]["elapsed_seconds"] += 1
                retained["original_execution"]["elapsed_seconds"] += 1
            elif change == "returncode":
                bad_original["subjects"][0]["execution"]["returncode"] = 1
                bad_auth["objects"][0]["original_execution"]["returncode"] = 1
                retained["original_execution"]["returncode"] = 1
            elif change == "object":
                bad_original["subjects"][0]["object"] = dict(self.object)
            elif change == "axiom":
                bad_original["subjects"][0]["axioms"][0]["axioms"].append("sorryAx")
                bad_auth["objects"][0]["printed_axioms"][0]["axioms"].append("sorryAx")
                retained["printed_axioms"][0]["axioms"].append("sorryAx")
            elif change == "replay":
                bad_auth["objects"][0]["replayed"] = True
            elif change == "source":
                bad_auth["objects"][0]["source"] = dict(self.source)
            elif change == "transport":
                retained["transport"]["pin"] = dict(self.object)
            elif change == "custody_result":
                bad_auth["source_result"] = dict(self.source)
            else:
                bad_auth["objects"].append(copy.deepcopy(bad_auth["objects"][0]))
            with self.subTest(change=change), self.assertRaises(RuntimeError):
                C.authenticate_reused_official(bad_manifest, bad_original, bad_auth)
        with mock.patch.object(C, "SUBJECTS", C.SUBJECTS + ((next(iter(C.REUSED_OFFICIAL_OBJECTS)), "0"*40),)):
            with self.assertRaises(RuntimeError):
                C.authenticate_reused_official(manifest, original, auth)

    def test_32_only_218_new_outputs_in_shared_450_module_root(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        restored, selected = set(C.validate_scope(manifest)), set(dict(C.SUBJECTS))
        self.assertEqual(len(restored), 232)
        self.assertEqual(len(selected), 218)
        self.assertTrue(set(C.SELECTED_OFFICIAL_MODULES) <= restored)
        self.assertFalse(set(C.SELECTED_OFFICIAL_MODULES) & selected)
        old, new, shared = self.root / "old", self.root / "new", self.root / "shared"
        old.mkdir()
        new.mkdir()
        for module in sorted(restored):
            path = old / C.module_file(module, ".olean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(self.data)
            path.chmod(0o444)
        receipt = C.prepare_shared_import_root(old, new, shared, restored, selected)
        self.assertEqual(receipt["original_imports"], 232)
        self.assertEqual(receipt["new_subject_destinations"], 218)
        self.assertEqual(len(receipt["links"]), 450)
        for module in C.SELECTED_OFFICIAL_MODULES:
            link = shared / C.module_file(module, ".olean")
            self.assertEqual(link.resolve(strict=True), (old / C.module_file(module, ".olean")).resolve())
            self.assertFalse((new / C.module_file(module, ".olean")).exists())
        for module in set(C.ALL_REUSED_OFFICIAL_OBJECTS) - set(C.SELECTED_OFFICIAL_MODULES):
            self.assertFalse((old / C.module_file(module, ".olean")).exists())
            self.assertFalse((shared / C.module_file(module, ".olean")).exists())
        for module in selected:
            link = shared / C.module_file(module, ".olean")
            self.assertTrue(link.is_symlink())
            self.assertFalse(link.exists())
            target = new / C.module_file(module, ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(b"synthetic new remaining subject")
            self.assertEqual(link.resolve(strict=True), target.resolve())
        self.assertEqual({p.relative_to(new).as_posix() for p in new.rglob("*.olean")},
                         {C.module_file(m, ".olean").as_posix() for m in selected})

    def current_official_metadata(self, manifest, earlier):
        prior = manifest["prior_official"]["third_run"]
        original = {"schema": "p196-cp114-remaining-four-verification-result-v1",
                    "status": "SUBJECT_FAILURES_PRESERVED",
                    "activation": {"commit": prior["source_commit"], "run_id": str(prior["run_id"]),
                                   "run_attempt": 1},
                    "official_subjects": 4, "native_invocations": 3, "restored_original_count": 221,
                    "restored_prior_official_success_count": 2,
                    "original_labeled_local_outcome": "UNKNOWN",
                    "canonical_acceptance": False, "ledger_changed": False,
                    "old_source_compiles": 0, "old_proof_replays": 0,
                    "old_kernel_object_keys_recomputed": 0, "original_actions_artifact_downloads": 0,
                    "successful_subjects": copy.deepcopy(prior["successful_subjects"]),
                    "subjects": copy.deepcopy(prior["subject_rows"]),
                    "reused_official_originals": copy.deepcopy(earlier)}
        auth = {"schema": "p196-cp114-native4-single-reader-custody-authentication-v1",
                "status": "PASS_EXACT_SELECTED_ORIGINAL_BYTES_AND_COMPLETE_OPAQUE_ARCHIVE",
                "original": {"head": prior["source_commit"], "run_id": 51901969723,
                             "run_attempt": 1, "job_id": 160467294160,
                             "result": C.CURRENT_OFFICIAL_RESULT,
                             "artifact": {"artifact_id": 17893832408}},
                "reader": {"head": "2f528dcb8f06ef3f4bc2c70fa3d6f9a6a01e3128",
                           "run_id": 51903910033, "job_id": 160473499966,
                           "run_attempt": 1, "conclusion": "success"},
                "original_four_subjects": copy.deepcopy(original["subjects"]),
                "original_labeled_local_outcome": "UNKNOWN",
                "original_artifact_acquisition_attempts": 1, "original_archive_passes": 1,
                "full_original_archive_retained": True,
                "all_original_members_stored_as_separate_git_blobs": False,
                "selected_original_members_stored_as_separate_git_blobs": 3,
                "selected_original_members": [],
                "additional_archive_passes": 0, "inner_archive_opens": 0,
                "source_compiles_during_custody": 0, "proof_replays_during_custody": 0,
                "old_kernel_object_keys_recomputed": 0,
                "canonical_acceptance": False, "ledger_changed": False}
        for module, expected in C.CURRENT_REUSED_OFFICIAL_OBJECTS.items():
            auth["selected_original_members"].append({
                "path": "raw/p196-cp114-six-source-evidence/subjects/" + module + "/ORIGINAL.olean.bin",
                **expected["object"]})
        failed = next(r for r in original["subjects"] if r["status"] == "OFFICIAL_COMPILE_FAILED")
        auth["selected_original_members"].append({
            "path": "raw/p196-cp114-six-source-evidence/subjects/" + failed["module"] + "/STDOUT.txt",
            **failed["execution"]["stdout"]})
        return original, auth

    def test_33_four_original_successes_preserve_both_batches_and_current_failures(self):
        basis_raw = (HERE / "OFFICIAL_AUTHENTICATION_BASIS.json").read_bytes()
        C.verify_bytes(basis_raw, C.OFFICIAL_AUTHENTICATION_BASIS, "fixture official authentication basis")
        manifest = C.strict_json(basis_raw)
        legacy = copy.deepcopy(manifest)
        legacy["prior_official"] = legacy["prior_official"]["previous_prior_official"]
        old_result, old_auth = self.prior_official_metadata(legacy)
        earlier = C.authenticate_reused_official(legacy, old_result, old_auth)
        original, auth = self.current_official_metadata(manifest, earlier)
        receipt = C.authenticate_current_official(manifest, original, auth, earlier)
        self.assertEqual({r["module"] for r in receipt["objects"]}, set(C.ALL_REUSED_OFFICIAL_OBJECTS))
        self.assertEqual(len(receipt["objects"]), 4)
        self.assertEqual(receipt["earlier_reuse"], earlier)
        self.assertEqual(receipt["new_compile_count"], 0)
        self.assertEqual(receipt["proof_replay_count"], 0)
        self.assertFalse(set(C.ALL_REUSED_OFFICIAL_OBJECTS) & set(dict(C.SUBJECTS)))
        current = {r["module"]: r for r in original["subjects"]}
        for row in receipt["objects"]:
            expected = C.ALL_REUSED_OFFICIAL_OBJECTS[row["module"]]
            self.assertEqual(row["object"], expected["object"])
            self.assertEqual(row["original_execution"]["elapsed_seconds"], expected["elapsed_seconds"])
            if row["module"] in current:
                self.assertEqual(row["original_execution"], current[row["module"]]["execution"])
        changes = ("commit", "run", "count", "success_set", "cost", "returncode", "object",
                   "axiom", "replay", "source", "transport", "custody_result", "duplicate",
                   "reader", "archive_repeat", "old_lineage", "failed_cost")
        for change in changes:
            bad_manifest, bad_original, bad_auth, bad_earlier = copy.deepcopy(
                (manifest, original, auth, earlier))
            module = next(iter(C.CURRENT_REUSED_OFFICIAL_OBJECTS))
            row = next(r for r in bad_original["subjects"] if r["module"] == module)
            bound = next(r for r in bad_auth["original_four_subjects"] if r["module"] == module)
            retained = next(r for r in bad_manifest["original_objects"] if r["module"] == module)
            history = next(r for r in bad_manifest["prior_official"]["third_run"]["subject_rows"]
                           if r["module"] == module)
            if change == "commit":
                bad_original["activation"]["commit"] = "0"*40
            elif change == "run":
                bad_original["activation"]["run_id"] = "0"
            elif change == "count":
                bad_original["native_invocations"] = 4
            elif change == "success_set":
                bad_original["successful_subjects"].append(C.SUBJECTS[0][0])
            elif change in ("cost", "returncode"):
                key, value = ("elapsed_seconds", row["execution"]["elapsed_seconds"] + 1) if change == "cost" else ("returncode", 1)
                for changed_row in (row, bound, history):
                    changed_row["execution"][key] = value
                retained["original_execution"][key] = value
            elif change == "object":
                for changed_row in (row, bound, history):
                    changed_row["object"] = dict(self.object)
            elif change == "axiom":
                for changed_row in (row, bound, history):
                    changed_row["axioms"][0]["axioms"].append("sorryAx")
                retained["printed_axioms"][0]["axioms"].append("sorryAx")
            elif change == "replay":
                retained["proof_replay_requested"] = True
            elif change == "source":
                retained["source"] = dict(self.source)
            elif change == "transport":
                retained["transport"]["pin"] = dict(self.object)
            elif change == "custody_result":
                bad_auth["original"]["result"] = dict(self.source)
            elif change == "duplicate":
                bad_auth["selected_original_members"].append(
                    copy.deepcopy(bad_auth["selected_original_members"][0]))
            elif change == "reader":
                bad_auth["reader"]["run_attempt"] = 2
            elif change == "archive_repeat":
                bad_auth["additional_archive_passes"] = 1
            elif change == "old_lineage":
                bad_original["reused_official_originals"]["new_compile_count"] = 1
            else:
                failed = next(r for r in bad_original["subjects"] if r["status"] == "OFFICIAL_COMPILE_FAILED")
                failed["execution"]["elapsed_seconds"] += 1
            with self.subTest(change=change), self.assertRaises(RuntimeError):
                C.authenticate_current_official(bad_manifest, bad_original, bad_auth, bad_earlier)
        with mock.patch.object(C, "SUBJECTS",
                               C.SUBJECTS + ((next(iter(C.CURRENT_REUSED_OFFICIAL_OBJECTS)), "0"*40),)):
            with self.assertRaises(RuntimeError):
                C.authenticate_current_official(manifest, original, auth, earlier)

    def completed_official_metadata(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        def pinned_json(name, pin):
            raw = (HERE / name).read_bytes()
            C.verify_bytes(raw, pin, "fixture " + name)
            return C.strict_json(raw)
        basis = pinned_json("OFFICIAL_AUTHENTICATION_BASIS.json", C.OFFICIAL_AUTHENTICATION_BASIS)
        field = pinned_json("COMPLETED_OFFICIAL_ORIGINALS.json", C.COMPLETED_OFFICIAL_FIELD)
        self.assertEqual(manifest["completed_official_originals"], field)
        original = pinned_json("COMPLETED_OFFICIAL_RESULT.json", C.COMPLETED_OFFICIAL_RESULT)
        authentication = pinned_json("COMPLETED_OFFICIAL_AUTHENTICATION.json",
                                     C.COMPLETED_OFFICIAL_AUTHENTICATION)
        custody = pinned_json("COMPLETED_OFFICIAL_CUSTODY.json", C.COMPLETED_OFFICIAL_CUSTODY["manifest"])
        publication = pinned_json("COMPLETED_OFFICIAL_PUBLICATION.json",
                                  C.COMPLETED_OFFICIAL_CUSTODY["publication"])
        legacy = copy.deepcopy(basis)
        legacy["prior_official"] = legacy["prior_official"]["previous_prior_official"]
        old_result, old_auth = self.prior_official_metadata(legacy)
        retained_earlier = {r["module"]: r for r in original["reused_official_originals"]["earlier_reuse"]["objects"]}
        for row in old_auth["objects"]:
            row["envelope_pin"] = copy.deepcopy(retained_earlier[row["module"]]["original_envelope"])
        earlier = C.authenticate_reused_official(legacy, old_result, old_auth)
        current_result, current_auth = self.current_official_metadata(basis, earlier)
        historical = C.authenticate_current_official(basis, current_result, current_auth, earlier)
        self.assertEqual(historical, original["reused_official_originals"])
        return manifest, basis, original, authentication, custody, publication, historical
    def test_34_only_selected_official_originals_preserve_complete_metadata(self):
        manifest, basis, original, auth, custody, publication, historical = self.completed_official_metadata()
        authenticated = C.authenticate_completed_official(
            manifest, original, auth, custody, publication, historical)
        before = copy.deepcopy((manifest, basis, authenticated))
        receipt = C.select_official_originals(manifest, basis, authenticated)
        self.assertEqual((manifest, basis, authenticated), before)
        self.assertEqual(receipt["schema"], "p196-z4579-phase27-six-selected-official-originals-v1")
        self.assertEqual(receipt["status"], "SIX_SELECTED_OFFICIAL_ORIGINALS_AUTHENTICATED")
        self.assertEqual(receipt["authentication_basis"], C.OFFICIAL_AUTHENTICATION_BASIS)
        self.assertEqual(receipt["completed_authentication"], C.COMPLETED_OFFICIAL_FIELD)
        self.assertEqual(receipt["selected_modules"], list(C.SELECTED_OFFICIAL_MODULES))
        self.assertEqual(receipt["historical_originals_authenticated"], 6)
        self.assertEqual(receipt["new_compile_count"], 0)
        self.assertEqual(receipt["proof_replay_count"], 0)
        self.assertIs(receipt["canonical_acceptance"], False)
        self.assertIs(receipt["ledger_changed"], False)
        by_module = {r["module"]: r for r in authenticated["objects"]}
        self.assertEqual(receipt["objects"], [by_module[m] for m in C.SELECTED_OFFICIAL_MODULES])
        for row in receipt["objects"]:
            retained = next(r for r in manifest["original_objects"] if r["module"] == row["module"])
            expected = C.ALL_SIX_OFFICIAL_OBJECTS[row["module"]]
            self.assertEqual(row["source"], expected["source"])
            self.assertEqual(row["object"], expected["object"])
            self.assertEqual(row["original_execution"], retained["original_execution"])
            self.assertEqual(row["original_execution"]["elapsed_seconds"], expected["elapsed_seconds"])
            self.assertEqual(row["printed_axioms"], retained["printed_axioms"])
            self.assertEqual(retained["transport"], C.ALL_SIX_OFFICIAL_TRANSPORTS[row["module"]])
        self.assertEqual(manifest["prior_official"], basis["prior_official"])
        changes = ("basis_pin", "selection_widened", "selection_missing", "selection_reordered",
                   "installed_extra", "installed_duplicate", "history", "receipt_schema",
                   "receipt_status", "receipt_count", "receipt_duplicate", "receipt_compile",
                   "receipt_replay", "receipt_canonical", "receipt_ledger", "source", "object",
                   "cost", "axioms", "transport", "retained_compile", "retained_replay",
                   "record_compile", "record_replay")
        for change in changes:
            bad_manifest, bad_basis, bad_authenticated = copy.deepcopy((manifest, basis, authenticated))
            module = C.SELECTED_OFFICIAL_MODULES[0]
            row = next(r for r in bad_manifest["original_objects"] if r["module"] == module)
            previous = next(r for r in bad_basis["original_objects"] if r["module"] == module)
            record = next(r for r in bad_authenticated["objects"] if r["module"] == module)
            extra = C.SUBJECTS[0][0]
            if change == "basis_pin":
                bad_manifest["official_success_authentication_basis"]["sha256"] = "0"*64
            elif change == "selection_widened":
                bad_manifest["selected_official_modules"].append(extra)
            elif change == "selection_missing":
                bad_manifest["selected_official_modules"].pop()
            elif change == "selection_reordered":
                bad_manifest["selected_official_modules"].reverse()
            elif change == "installed_extra":
                extra_row = copy.deepcopy(row)
                extra_row["module"] = extra
                bad_manifest["original_objects"].append(extra_row)
            elif change == "installed_duplicate":
                bad_manifest["original_objects"].append(copy.deepcopy(row))
            elif change == "history":
                bad_manifest["prior_official"]["fixture_changed_history"] = True
            elif change == "receipt_schema":
                bad_authenticated["schema"] = "invalid"
            elif change == "receipt_status":
                bad_authenticated["status"] = "invalid"
            elif change == "receipt_count":
                bad_authenticated["objects"].pop()
            elif change == "receipt_duplicate":
                bad_authenticated["objects"][-1] = copy.deepcopy(bad_authenticated["objects"][0])
            elif change == "receipt_compile":
                bad_authenticated["new_compile_count"] = 1
            elif change == "receipt_replay":
                bad_authenticated["proof_replay_count"] = 1
            elif change == "receipt_canonical":
                bad_authenticated["canonical_acceptance"] = True
            elif change == "receipt_ledger":
                bad_authenticated["ledger_changed"] = True
            elif change == "source":
                record["source"] = dict(self.source)
            elif change == "object":
                record["object"] = dict(self.object)
            elif change == "cost":
                value = C.ALL_SIX_OFFICIAL_OBJECTS[module]["elapsed_seconds"] + 1
                for changed in (row, previous, record):
                    changed["original_execution"]["elapsed_seconds"] = value
            elif change == "axioms":
                record["printed_axioms"] = []
            elif change == "transport":
                row["transport"]["pin"]["sha256"] = "0"*64
                previous["transport"]["pin"]["sha256"] = "0"*64
            elif change == "retained_compile":
                row["new_compile_requested"] = previous["new_compile_requested"] = True
            elif change == "retained_replay":
                row["proof_replay_requested"] = previous["proof_replay_requested"] = True
            elif change == "record_compile":
                record["recompiled"] = True
            else:
                record["proof_replayed"] = True
            with self.subTest(change=change), self.assertRaises(RuntimeError):
                if change == "installed_extra":
                    C.validate_scope(bad_manifest)
                else:
                    C.select_official_originals(bad_manifest, bad_basis, bad_authenticated)
        with mock.patch.object(C, "SUBJECTS",
                               C.SUBJECTS + ((C.SELECTED_OFFICIAL_MODULES[0], "0"*40),)):
            with self.assertRaises(RuntimeError):
                C.select_official_originals(manifest, basis, authenticated)

    def test_35_retained_text_roundtrip_caps_and_rejections(self):
        def expected_pin(data):
            return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                    "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}
        cases = [
            ("stdout", 2*1024*1024, bytes(range(256))*2049),
            ("stderr", 2*1024*1024, b""),
            ("original_object_envelope", 8*1024*1024,
             (json.dumps({"schema": "synthetic-object-only", "data": "x"*262200}) + "\n").encode()),
        ]
        for number, (kind, limit, payload) in enumerate(cases):
            path = self.root / ("retained-text-" + str(number))
            path.write_bytes(payload)
            with self.subTest(kind=kind), mock.patch("builtins.print") as emitted:
                receipt = C.emit_retained_text(kind, self.module, path, limit)
            lines = []
            for call in emitted.call_args_list:
                self.assertEqual(len(call.args), 1)
                self.assertEqual(call.kwargs, {"flush": True})
                lines.append(call.args[0])
            count = max(1, (len(payload)+262143)//262144)
            self.assertEqual(len(lines), count+2)
            self.assertTrue(lines[0].startswith("P196_Z4579_PHASE27_RETAINED_BEGIN_BASE64="))
            self.assertTrue(lines[-1].startswith("P196_Z4579_PHASE27_RETAINED_END_BASE64="))
            begin = C.strict_json(base64.b64decode(lines[0].split("=", 1)[1], validate=True))
            end = C.strict_json(base64.b64decode(lines[-1].split("=", 1)[1], validate=True))
            header = {"schema": "p196-z4579-phase27-retained-text-parts-v1", "kind": kind, "module": self.module,
                      "whole": expected_pin(payload), "parts": count, "part_byte_limit": 262144}
            self.assertEqual(begin, header)
            pieces, pins = [], []
            for index, line in enumerate(lines[1:-1]):
                self.assertTrue(line.startswith("P196_Z4579_PHASE27_RETAINED_PART_BASE64="))
                value = C.strict_json(base64.b64decode(line.split("=", 1)[1], validate=True))
                self.assertEqual({key: value[key] for key in header}, header)
                chunk = base64.b64decode(value["content_base64"], validate=True)
                self.assertLessEqual(len(chunk), 262144)
                part = {"index": index, **expected_pin(chunk)}
                self.assertEqual(value["part"], part)
                pieces.append(chunk)
                pins.append(part)
            self.assertEqual(b"".join(pieces), payload)
            self.assertEqual(expected_pin(b"".join(pieces)), begin["whole"])
            self.assertEqual(end, {**header, "status": "EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE",
                                   "part_pins": pins, "log_emitted": True})
            self.assertEqual(receipt, end)
            self.assertEqual(path.read_bytes(), payload)
        oversized = self.root / "over-limit"
        with oversized.open("wb") as stream:
            stream.seek(2*1024*1024)
            stream.write(b"x")
        with mock.patch.object(Path, "read_bytes", side_effect=AssertionError("over-limit read")), \
             mock.patch("builtins.print") as emitted:
            fallback = C.emit_retained_text("stdout", self.module, oversized, 2*1024*1024)
        emitted.assert_not_called()
        self.assertEqual(fallback, {"kind": "stdout", "module": self.module,
            "status": "COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY", "bytes": 2*1024*1024+1,
            "log_byte_limit": 2*1024*1024, "log_emitted": False})
        regular = self.root / "valid-retained-text"
        regular.write_bytes(b"synthetic only")
        linked = self.root / "linked-retained-text"
        linked.symlink_to(regular)
        invalid = [
            ("other", self.module, regular, 2*1024*1024),
            ("stdout", "../escape", regular, 2*1024*1024),
            ("stdout", "P196..Invalid", regular, 2*1024*1024),
            ("stdout", self.module, regular, 1),
            ("stdout", self.module, linked, 2*1024*1024),
            ("stdout", self.module, self.root, 2*1024*1024),
            ("stdout", self.module, self.root / "missing", 2*1024*1024),
        ]
        for args in invalid:
            with self.subTest(args=args), mock.patch("builtins.print") as emitted, \
                 self.assertRaises(RuntimeError):
                C.emit_retained_text(*args)
            emitted.assert_not_called()

    def test_36_completed_official_originals_preserve_exact_two_and_prior_four(self):
        manifest, basis, original, auth, custody, publication, historical = self.completed_official_metadata()
        inputs = (manifest, original, auth, custody, publication, historical)
        before = copy.deepcopy(inputs)
        receipt = C.authenticate_completed_official(*inputs)
        self.assertEqual(inputs, before)
        self.assertEqual(receipt["schema"], "p196-z4579-phase27-six-official-originals-reuse-v1")
        self.assertEqual(receipt["status"], "EXACT_SIX_OFFICIAL_ORIGINALS_AUTHENTICATED")
        self.assertEqual(receipt["historical_four"], historical)
        self.assertEqual(receipt["completed_metadata"], C.COMPLETED_OFFICIAL_FIELD)
        self.assertEqual(receipt["custody"], C.COMPLETED_OFFICIAL_CUSTODY)
        self.assertEqual(receipt["reader_conclusion"], "cancelled")
        self.assertIs(receipt["complete_original_zip_retained"], False)
        self.assertEqual((receipt["retained_zip_parts"], receipt["declared_zip_parts"]), (6, 20))
        self.assertEqual({r["module"] for r in receipt["objects"]}, set(C.ALL_SIX_OFFICIAL_OBJECTS))
        self.assertEqual(len(receipt["objects"]), 6)
        self.assertEqual(receipt["objects"][:4], historical["objects"])
        self.assertEqual(receipt["new_compile_count"], 0)
        self.assertEqual(receipt["proof_replay_count"], 0)
        self.assertIs(receipt["canonical_acceptance"], False)
        self.assertIs(receipt["ledger_changed"], False)
        for record in receipt["objects"][4:]:
            module = record["module"]
            row = next(r for r in original["subjects"] if r["module"] == module)
            retained = next(r for r in manifest["original_objects"] if r["module"] == module)
            self.assertEqual(record["source"], C.COMPLETED_OFFICIAL_OBJECTS[module]["source"])
            self.assertEqual(record["object"], C.COMPLETED_OFFICIAL_OBJECTS[module]["object"])
            self.assertEqual(record["original_execution"], row["execution"])
            self.assertEqual(record["printed_axioms"], row["axioms"])
            self.assertEqual(retained["original_execution"], row["execution"])
            self.assertEqual(retained["transport"], C.COMPLETED_OFFICIAL_TRANSPORTS[module])
            self.assertIs(record["recompiled"], False)
            self.assertIs(record["proof_replayed"], False)
        changes = ("field_pin", "field_schema", "field_status", "basis_pin", "field_run",
                   "head", "attempt", "current_count", "success_set", "unknown_history",
                   "old_action", "historical_lineage", "historical_compile", "cost",
                   "returncode", "object", "source", "axiom", "reader_status", "reader_cause",
                   "zip_claim", "zip_repeat", "auth_identity", "auth_native", "selected_duplicate",
                   "custody_count", "custody_object", "publication_commit", "publication_ref",
                   "publication_native", "retained_transport", "retained_compile",
                   "retained_replay", "duplicate_subject", "duplicate_field_row", "bool_zero")
        for change in changes:
            bm, bo, ba, bc, bp, bh = copy.deepcopy(inputs)
            field = bm["completed_official_originals"]
            module = next(iter(C.COMPLETED_OFFICIAL_OBJECTS))
            row = next(r for r in bo["subjects"] if r["module"] == module)
            copies = [row,
                      next(r for r in field["subject_rows"] if r["module"] == module),
                      next(r for r in ba["original_objects"] if r["module"] == module),
                      next(r for r in field["authenticated_original_objects"] if r["module"] == module)]
            retained = next(r for r in bm["original_objects"] if r["module"] == module)
            field_row = next(r for r in field["original_object_rows"] if r["module"] == module)
            if change == "field_pin":
                bm["completed_official_originals_pin"]["sha256"] = "0"*64
            elif change == "field_schema":
                field["schema"] = "invalid"
            elif change == "field_status":
                field["status"] = "invalid"
            elif change == "basis_pin":
                field["previous_authentication_basis"]["sha256"] = "0"*64
            elif change == "field_run":
                field["original_run"] += 1
            elif change == "head":
                bo["activation"]["commit"] = "0"*40
            elif change == "attempt":
                bo["activation"]["run_attempt"] = 2
            elif change == "current_count":
                bo["native_invocations"] = 3
            elif change == "success_set":
                bo["successful_subjects"].append(C.SUBJECTS[0][0])
            elif change == "unknown_history":
                bo["original_labeled_local_outcome"] = "PASS"
            elif change == "old_action":
                bo["old_source_compiles"] = 1
            elif change == "historical_lineage":
                bh["earlier_reuse"]["objects"][0]["original_execution"]["elapsed_seconds"] += 1
            elif change == "historical_compile":
                bh["new_compile_count"] = 1
            elif change in ("cost", "returncode"):
                key = "elapsed_seconds" if change == "cost" else "returncode"
                value = C.COMPLETED_OFFICIAL_OBJECTS[module]["elapsed_seconds"] + 1 if change == "cost" else 1
                for changed in copies:
                    changed["execution"][key] = value
                retained["original_execution"][key] = field_row["original_execution"][key] = value
            elif change == "object":
                row["object"] = dict(self.object)
            elif change == "source":
                row["source"] = dict(self.source)
            elif change == "axiom":
                for changed in copies:
                    changed["axioms"][0]["axioms"].append("sorryAx")
                retained["printed_axioms"][0]["axioms"].append("sorryAx")
                field_row["printed_axioms"][0]["axioms"].append("sorryAx")
            elif change == "reader_status":
                ba["reader"]["conclusion"] = field["original_reader"]["conclusion"] = "success"
            elif change == "reader_cause":
                ba["reader"]["reason"] = field["original_reader"]["reason"] = "MEMORY"
            elif change == "zip_claim":
                ba["zip_retention"]["complete_original_zip_retained"] = True
                field["original_zip_retention"]["complete_original_zip_retained"] = True
            elif change == "zip_repeat":
                ba["zip_retention"]["second_original_acquisition"] = True
                field["original_zip_retention"]["second_original_acquisition"] = True
            elif change == "auth_identity":
                ba["original"]["artifact_id"] += 1
            elif change == "auth_native":
                ba["native_invocations"] = 1
            elif change == "selected_duplicate":
                ba["selected_original_records"].append(copy.deepcopy(ba["selected_original_records"][0]))
                field["selected_original_records"] = copy.deepcopy(ba["selected_original_records"])
            elif change == "custody_count":
                bc["manifest_member_count"] += 1
            elif change == "custody_object":
                path = "raw/p196-cp114-six-source-evidence/subjects/" + module + "/ORIGINAL.olean.bin"
                next(r for r in bc["files"] if r["path"] == path)["sha256"] = "0"*64
            elif change == "publication_commit":
                bp["commit"] = "0"*40
            elif change == "publication_ref":
                bp["exact_final_reference"]["object"]["sha"] = "0"*40
            elif change == "publication_native":
                bp["new_native_invocations"] = 1
            elif change == "retained_transport":
                retained["transport"]["pin"]["sha256"] = "0"*64
                field_row["transport"]["pin"]["sha256"] = "0"*64
            elif change == "retained_compile":
                retained["new_compile_requested"] = field_row["new_compile_requested"] = True
            elif change == "retained_replay":
                retained["proof_replay_requested"] = field_row["proof_replay_requested"] = True
            elif change == "duplicate_subject":
                bo["subjects"].append(copy.deepcopy(row))
                field["subject_rows"] = copy.deepcopy(bo["subjects"])
            elif change == "duplicate_field_row":
                field["original_object_rows"][-1] = copy.deepcopy(field["original_object_rows"][0])
            else:
                field["source_invocations_requested"] = False
            with self.subTest(change=change), self.assertRaises(RuntimeError):
                C.authenticate_completed_official(bm, bo, ba, bc, bp, bh)
        with mock.patch.object(C, "SUBJECTS",
                               C.SUBJECTS + ((next(iter(C.COMPLETED_OFFICIAL_OBJECTS)), "0"*40),)):
            with self.assertRaises(RuntimeError):
                C.authenticate_completed_official(*inputs)

    def test_37_shared_inline_budgets_exact_limits_fallback_and_fresh_counter_reset(self):
        self.assertEqual(C.INLINE_COPY_LIMITS,
                         {"stdio": 4*1024*1024, "original_object_envelope": 2*1024*1024})
        saved = dict(C.INLINE_COPY_BYTES)
        fresh_counts = {"stdio": 0, "original_object_envelope": 0}
        stdout = self.root / "aggregate-stdout"
        stderr = self.root / "aggregate-stderr"
        envelope = self.root / "aggregate-envelope"
        extra = self.root / "aggregate-extra"
        empty = self.root / "aggregate-empty"
        stdout.write_bytes(b"s"*(2*1024*1024))
        stderr.write_bytes(b"e"*(2*1024*1024))
        envelope.write_bytes(b"o"*(2*1024*1024))
        extra.write_bytes(b"x")
        empty.write_bytes(b"")
        with mock.patch.object(C, "INLINE_COPY_BYTES", fresh_counts):
            with mock.patch("builtins.print") as emitted:
                first = C.emit_retained_text("stdout", self.module, stdout, 2*1024*1024)
            self.assertTrue(first["log_emitted"])
            self.assertEqual(emitted.call_count, 10)
            self.assertEqual(C.INLINE_COPY_BYTES, {"stdio": 2*1024*1024, "original_object_envelope": 0})
            with mock.patch("builtins.print") as emitted:
                second = C.emit_retained_text("stderr", "P196.Test.Second", stderr, 2*1024*1024)
            self.assertTrue(second["log_emitted"])
            self.assertEqual(emitted.call_count, 10)
            self.assertEqual(C.INLINE_COPY_BYTES, {"stdio": 4*1024*1024, "original_object_envelope": 0})
            with mock.patch("builtins.print") as emitted:
                third = C.emit_retained_text("original_object_envelope", self.module, envelope, 8*1024*1024)
            self.assertTrue(third["log_emitted"])
            self.assertEqual(emitted.call_count, 10)
            full = {"stdio": 4*1024*1024, "original_object_envelope": 2*1024*1024}
            self.assertEqual(C.INLINE_COPY_BYTES, full)
            for kind, limit, bucket in (("stdout", 2*1024*1024, "stdio"),
                                        ("stderr", 2*1024*1024, "stdio"),
                                        ("original_object_envelope", 8*1024*1024, "original_object_envelope")):
                with self.subTest(kind=kind), mock.patch.object(
                        Path, "read_bytes", side_effect=AssertionError("aggregate excess read")),                         mock.patch("builtins.print") as emitted:
                    receipt = C.emit_retained_text(kind, self.module, extra, limit)
                emitted.assert_not_called()
                self.assertEqual(receipt, {"kind": kind, "module": self.module,
                    "status": "COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY", "bytes": 1,
                    "log_byte_limit": limit, "log_emitted": False,
                    "reason": "AGGREGATE_INLINE_COPY_LIMIT", "aggregate_bucket": bucket,
                    "aggregate_limit_bytes": C.INLINE_COPY_LIMITS[bucket],
                    "aggregate_emitted_bytes": full[bucket]})
                self.assertEqual(C.INLINE_COPY_BYTES, full)
                self.assertEqual(extra.read_bytes(), b"x")
            with mock.patch("builtins.print") as emitted:
                zero = C.emit_retained_text("stderr", self.module, empty, 2*1024*1024)
            self.assertTrue(zero["log_emitted"])
            self.assertEqual(zero["whole"]["bytes"], 0)
            self.assertEqual(emitted.call_count, 3)
            self.assertEqual(C.INLINE_COPY_BYTES, full)
            for invalid in (-1, True, C.INLINE_COPY_LIMITS["stdio"] + 1):
                with self.subTest(counter=invalid), mock.patch.dict(
                        C.INLINE_COPY_BYTES, {"stdio": invalid}), mock.patch("builtins.print") as emitted,                         self.assertRaises(RuntimeError):
                    C.emit_retained_text("stdout", self.module, extra, 2*1024*1024)
                emitted.assert_not_called()
            reset_spec = importlib.util.spec_from_file_location(
                "z4579_phase27_fresh_counter_fixture", HERE / "controller.py")
            reset = importlib.util.module_from_spec(reset_spec)
            reset_spec.loader.exec_module(reset)
            self.assertEqual(reset.INLINE_COPY_LIMITS, C.INLINE_COPY_LIMITS)
            self.assertEqual(reset.INLINE_COPY_BYTES, {"stdio": 0, "original_object_envelope": 0})
            self.assertEqual(C.INLINE_COPY_BYTES, full)
            with mock.patch("builtins.print") as emitted:
                reset_receipt = reset.emit_retained_text("stdout", self.module, extra, 2*1024*1024)
            self.assertTrue(reset_receipt["log_emitted"])
            self.assertEqual(emitted.call_count, 3)
            self.assertEqual(reset.INLINE_COPY_BYTES, {"stdio": 1, "original_object_envelope": 0})
            self.assertEqual(C.INLINE_COPY_BYTES, full)
        self.assertEqual(C.INLINE_COPY_BYTES, saved)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", required=True)
    args = parser.parse_args()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ControllerTests)
    if suite.countTestCases() != EXPECTED_TESTS:
        raise RuntimeError("fixed synthetic test count")
    begin = time.monotonic()
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    value = {"schema": "p196-cp114-synthetic-controller-fixtures-v1",
             "status": "PASS" if result.wasSuccessful() else "FAIL",
             "tests_run": result.testsRun, "required_tests": EXPECTED_TESTS,
             "failures": [{"test": str(test), "traceback": trace} for test, trace in result.failures],
             "errors": [{"test": str(test), "traceback": trace} for test, trace in result.errors],
             "skipped": [{"test": str(test), "reason": reason} for test, reason in result.skipped],
             "elapsed_seconds": time.monotonic()-begin,
             "original_payloads_read": 0, "original_archives_opened": 0,
             "network_requests": 0, "Lean_invocations": 0,
             "controller": C.pin_bytes((HERE/"controller.py").read_bytes()),
             "tests": C.pin_bytes(Path(__file__).read_bytes()),
             "restoration": C.pin_bytes((HERE/"RESTORATION.json").read_bytes())}
    C.atomic_json(Path(args.report), value)
    return 0 if result.wasSuccessful() and result.testsRun == EXPECTED_TESTS and not result.skipped else 1

if __name__ == "__main__":
    raise SystemExit(main())
