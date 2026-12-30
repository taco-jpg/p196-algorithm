#!/usr/bin/env python3
"""Synthetic controller tests. No Lean, network, retained payload, or original archive."""
import argparse
import ast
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
EXPECTED_TESTS = 38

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

        # Authenticate invented qualified Forward metadata only; decoding stays pending.
        forward = "P196.W20ScalarT240.ActualPrefixForward"
        synthetic_payload = b"Z" * 106968
        synthetic_object = C.pin_bytes(synthetic_payload)
        process_template = {
            "schema": "p196-new-actual-forward-proof-qualified-local-diagnostic-v1",
            "subject": C.module_file(forward, ".lean").as_posix(),
            "exit_code": 0, "source_unchanged": True,
            "source": self.source, "object": synthetic_object,
            "official_native_acceptance": False, "object_adoption": False,
            "old_proof_compiles": 0, "old_proof_replays": 0,
            "runtime_provenance": "synthetic reported Lean4.19; distribution not authenticated",
            "bounds": {"seconds": 1200, "address_space_bytes": 6442450944, "threads": 1},
            "elapsed_seconds": 0.125, "measured_user_seconds": 0.03125}
        envelope_template = {
            "schema": "p196-qualified-new-forward-object-original-bytes-v1",
            "module": forward, "encoding": "base64",
            "source": self.source, "object": synthetic_object,
            "status": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
            "official_acceptance": False, "ledger_adoption": False,
            "original_object_recompiled_for_publication": False,
            "content": base64.b64encode(synthetic_payload).decode()}
        def prepared(target=None, field=None, value=None):
            process = copy.deepcopy(process_template)
            if target == "process":
                process[field] = copy.deepcopy(value)
            if target == "object_size":
                process["object"] = dict(synthetic_object, bytes=106967)
            execution_raw = (json.dumps(process, sort_keys=True) + "\n").encode()
            execution_pin = C.pin_bytes(execution_raw)
            envelope = copy.deepcopy(envelope_template)
            envelope["execution"] = execution_pin
            if target == "object_size":
                envelope["object"] = copy.deepcopy(process["object"])
            if target == "envelope":
                envelope[field] = copy.deepcopy(value)
            envelope_raw = (json.dumps(envelope, sort_keys=True) + "\n").encode()
            envelope_pin = C.pin_bytes(envelope_raw)
            row = {"module": forward, "source": copy.deepcopy(self.source),
                   "object": copy.deepcopy(synthetic_object),
                   "qualification": "ORIGINAL_QUALIFIED_PASS",
                   "new_compile_requested": False, "proof_replay_requested": False,
                   "transport": {"kind": "envelope", "pin": envelope_pin,
                       "envelope": {"schema": "p196-qualified-new-forward-object-original-bytes-v1",
                                    "encoding": "base64", "content_field": "content",
                                    "original_field": "object"}}}
            binding = {"module": forward, "envelope": copy.deepcopy(envelope_pin),
                       "execution": execution_pin,
                       "original_status": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
                       "runtime_provenance": process_template["runtime_provenance"],
                       "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
                       "official_acceptance": False, "ledger_adoption": False,
                       "canonical_acceptance": False}
            if target == "object_size":
                row["object"] = copy.deepcopy(process["object"])
            if target == "row":
                row[field] = copy.deepcopy(value)
            if target == "binding":
                binding[field] = copy.deepcopy(value)
            if target == "raw":
                envelope_raw += b" "
            return {"qualified_forward_original": binding}, row, envelope_raw, execution_raw

        def authenticated(values, directory):
            manifest, row, envelope_raw, execution_raw = values
            def metadata_fetch(expected, token):
                self.assertEqual(token, "synthetic-token")
                C.verify_bytes(execution_raw, expected, "synthetic qualified execution")
                return execution_raw
            with (
                mock.patch.object(C, "git_blob", side_effect=metadata_fetch) as fetch,
                mock.patch.object(C, "api_json", side_effect=AssertionError("no network")),
                mock.patch.object(C, "run_process", side_effect=AssertionError("no process")),
                mock.patch.object(C, "decode_object", side_effect=AssertionError("raw decode stays pending")),
                mock.patch.object(C, "copy_original", side_effect=AssertionError("no installation")),
            ):
                receipt = C.authenticate_qualified_forward(
                    manifest, row, envelope_raw, directory, "synthetic-token")
            fetch.assert_called_once_with(manifest["qualified_forward_original"]["execution"],
                                          "synthetic-token")
            return receipt

        values = prepared()
        before = copy.deepcopy(values)
        directory = self.root / "qualified-forward-valid"
        receipt = authenticated(values, directory)
        self.assertEqual(values, before)
        manifest, row, envelope_raw, execution_raw = values
        self.assertEqual(receipt["basis_record"], row)
        self.assertEqual(receipt["module"], forward)
        self.assertEqual(receipt["source"], self.source)
        self.assertEqual(receipt["object"], synthetic_object)
        self.assertEqual(receipt["envelope"], C.pin_bytes(envelope_raw))
        self.assertEqual(receipt["execution"], C.pin_bytes(execution_raw))
        self.assertEqual(receipt["original_process"], C.strict_json(execution_raw))
        self.assertEqual(receipt["original_process"]["elapsed_seconds"], 0.125)
        self.assertEqual(receipt["original_status"], "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY")
        self.assertEqual(receipt["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")
        for flag in ("official_acceptance", "ledger_adoption", "canonical_acceptance"):
            self.assertIs(receipt[flag], False)
        self.assertEqual(receipt["old_source_compiles"], 0)
        self.assertEqual(receipt["old_proof_replays"], 0)
        retained = directory / "reused-originals" / forward
        self.assertEqual((retained / "ORIGINAL_ENVELOPE.json").read_bytes(), envelope_raw)
        self.assertEqual((retained / "ORIGINAL_EXECUTION.json").read_bytes(), execution_raw)
        self.assertEqual(C.strict_json((directory / "FORWARD_ORIGINAL_AUTHENTICATION.json").read_bytes()),
                         receipt)
        self.assertEqual({p.name for p in retained.iterdir()},
                         {"ORIGINAL_ENVELOPE.json", "ORIGINAL_EXECUTION.json"})
        changes = [
            ("row-module", "row", "module", "P196.Synthetic.Other"),
            ("binding-module", "binding", "module", "P196.Synthetic.Other"),
            ("binding-envelope", "binding", "envelope", dict(C.pin_bytes(envelope_raw), sha256="0"*64)),
            ("binding-execution", "binding", "execution", dict(C.pin_bytes(execution_raw), sha256="0"*64)),
            ("binding-status", "binding", "original_status", "OFFICIAL_PASS"),
            ("binding-provenance", "binding", "runtime_provenance", "synthetic canonical"),
            ("raw-pin", "raw", None, None),
            ("coherent-wrong-object-size", "object_size", None, None),
            ("envelope-schema", "envelope", "schema", "invalid"),
            ("envelope-module", "envelope", "module", "P196.Synthetic.Other"),
            ("envelope-encoding", "envelope", "encoding", "gzip+base64"),
            ("envelope-source", "envelope", "source", dict(self.source, sha256="0"*64)),
            ("envelope-object", "envelope", "object", dict(synthetic_object, bytes=1)),
            ("envelope-execution", "envelope", "execution", dict(C.pin_bytes(execution_raw), git_blob="0"*40)),
            ("envelope-status", "envelope", "status", "OFFICIAL_PASS"),
            ("envelope-official", "envelope", "official_acceptance", True),
            ("envelope-ledger", "envelope", "ledger_adoption", True),
            ("envelope-recompile", "envelope", "original_object_recompiled_for_publication", True),
            ("envelope-content-type", "envelope", "content", None),
            ("envelope-content-length", "envelope", "content", "AAAA"),
            ("process-schema", "process", "schema", "invalid"),
            ("process-subject", "process", "subject", "P196/Synthetic/Other.lean"),
            ("process-exit", "process", "exit_code", 1),
            ("process-source-unchanged", "process", "source_unchanged", False),
            ("process-source", "process", "source", dict(self.source, sha256="0"*64)),
            ("process-object", "process", "object", dict(synthetic_object, bytes=1)),
            ("process-official", "process", "official_native_acceptance", True),
            ("process-adoption", "process", "object_adoption", True),
            ("process-compiles", "process", "old_proof_compiles", 1),
            ("process-replays", "process", "old_proof_replays", 1),
            ("process-provenance", "process", "runtime_provenance", "synthetic canonical"),
            ("process-bounds", "process", "bounds",
             {"seconds": 1201, "address_space_bytes": 6442450944, "threads": 1}),
        ]
        for number, (name, target, field, value) in enumerate(changes):
            directory = self.root / ("qualified-forward-rejected-" + str(number))
            with self.subTest(qualified_forward=name), self.assertRaises(RuntimeError):
                authenticated(prepared(target, field, value), directory)
            self.assertFalse((directory / "FORWARD_ORIGINAL_AUTHENTICATION.json").exists())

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
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        modules = [module for module, _ in C.SUBJECTS]
        self.assertEqual(len(modules), 19)
        self.assertEqual(len(C.graph_order(manifest["imports"], modules)), 186)
        passed, blocked = set(), []
        # A failed first source blocks its exact subject cone; five independent step subjects remain.
        for module in modules[1:]:
            prerequisites = set(modules).intersection(manifest["imports"][module])
            if not prerequisites <= passed:
                blocked.append(module)
            else:
                passed.add(module)
        expected_independent = {
            "P196.W20ScalarT240.Terminal22Selected16ResidualThrough27Steps1",
            "P196.W20ScalarT240.Terminal22Selected16ResidualThrough27Steps2",
            "P196.W20ScalarT240.Terminal22Selected16ResidualThrough27Steps3",
            "P196.W20ScalarT240.Terminal22Selected16ResidualThrough27Steps4",
            "P196.W20ScalarT240.Terminal22Selected16ResidualThrough27Steps5",
        }
        self.assertEqual(passed, expected_independent)
        self.assertEqual(blocked, [module for module in modules[1:] if module not in expected_independent])
        self.assertEqual(len(blocked), 13)

    def test_10_frozen_metadata_scope(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        self.assertEqual(len(C.validate_scope(manifest)), 167)
        self.assertEqual(len(manifest["subjects"]), 19)
        self.assertEqual(manifest["required_synthetic_cases"], 38)
        self.assertEqual(len(manifest["foundation_bundle"]["selected"]), 104)
        self.assertEqual(len(manifest["original_objects"]), 63)
        self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 185)
        self.assertEqual(manifest["selected_official_modules"], list(C.SELECTED_OFFICIAL_MODULES))
        self.assertEqual(len(C.SELECTED_OFFICIAL_MODULES), 2)
        self.assertNotIn("prior_native103_unknown", manifest)
        prior = {row["module"]: row["prior_status"] for row in manifest["subjects"]}
        self.assertEqual(prior, C.SUBJECT_PRIOR_STATUS)
        self.assertEqual(sum(status == "OFFICIAL_COMPILE_FAILED" for status in prior.values()), 6)
        self.assertEqual(sum(status == "BLOCKED_BY_FAILED_SUBJECT" for status in prior.values()), 13)
        self.assertEqual(C.QUALIFICATION_GAP_MODULES, [])
        preparations = [row["preparation_kind"] for row in manifest["subjects"]]
        self.assertEqual(preparations.count("OBSERVED_FAILURE_PROOF_ONLY_REPAIR"), 6)
        self.assertEqual(preparations.count("BLOCKED_SOURCE_INFERRED_PROOF_AMENDMENT"), 6)
        self.assertEqual(preparations.count("UNCHANGED_ORIGINALLY_BLOCKED_SOURCE"), 7)
        self.assertTrue(set(C.NATIVE33_SELECTED_MODULES).isdisjoint(prior))
        originals = {row["module"]: row for row in manifest["original_objects"]}
        self.assertEqual(len(originals), 63)
        self.assertIn("P196.W20ScalarT240.ActualPrefixForward", originals)
        self.assertEqual(manifest["qualified_forward_original"]["module"],
                         "P196.W20ScalarT240.ActualPrefixForward")
        self.assertEqual(manifest["qualified_forward_original"]["original_status"],
                         "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY")
        self.assertEqual(manifest["qualified_forward_original"]["raw_decode_and_identity_verification"],
                         "REQUIRED_BEFORE_INSTALL")

    def test_11_scope_changes_refused(self):
        original = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        for field in ("source", "count", "missing_import", "unknown_status", "unknown_history"):
            changed = copy.deepcopy(original)
            if field == "source":
                changed["subjects"][0]["source"]["git_blob"] = "0"*40
            elif field == "count":
                changed["scope"]["old_source_compiles"] = 1
            elif field == "unknown_status":
                changed["subjects"][0]["prior_status"] = "UNKNOWN"
            elif field == "unknown_history":
                changed["prior_native103_unknown"] = {"original_outcome": "UNKNOWN"}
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
        # Execute only the exact main() audit/install block on synthetic objects.
        syntax = ast.parse(Path(C.__file__).read_text())
        main = next(node for node in syntax.body if isinstance(node, ast.FunctionDef) and node.name == "main")
        blocks = [node for node in ast.walk(main) if isinstance(node, ast.Try) and node.body
                  and isinstance(node.body[0], ast.Assign)
                  and isinstance(node.body[0].value, ast.Call)
                  and isinstance(node.body[0].value.func, ast.Name)
                  and node.body[0].value.func.id == "audit_axioms"]
        self.assertEqual(len(blocks), 1)
        isolated = ast.fix_missing_locations(ast.Module(body=[copy.deepcopy(blocks[0])], type_ignores=[]))
        exact_block = compile(isolated, str(Path(C.__file__)) + ":synthetic-audit-block", "exec")
        module = "P196.W20ScalarT240.SyntheticFilename"
        command = "W20ScalarT240.SyntheticShared.theorem"
        directory = self.root / "synthetic-audit-block"
        directory.mkdir()
        (directory / "STDOUT.txt").write_text("'" + command + "' depends on axioms: [propext]\n")
        scenarios = (
            ("success", None), ("audit", RuntimeError("synthetic rejected audit")),
            ("chmod", PermissionError("synthetic chmod refusal")),
            ("keyboard", KeyboardInterrupt()), ("system", SystemExit(9)),
            ("signal", RuntimeError("controller interrupted by signal 15")))
        for name, error in scenarios:
            state = {"status": "STARTED"}
            passed = {module} if name == "audit" else set()
            destination = mock.Mock()
            audit = mock.Mock(wraps=C.audit_axioms)
            events = []
            def protect(mode):
                events.append(("chmod", mode, module in passed))
                if name == "chmod":
                    raise error
            destination.chmod.side_effect = protect
            if name not in ("success", "chmod"):
                audit.side_effect = error
            environment = {
                "audit_axioms": audit, "directory": directory, "module": module,
                "subject": {"axiom_commands": [command]}, "object_path": destination,
                "row": state, "passed": passed}
            with self.subTest(audit_path=name):
                if name in ("keyboard", "system", "signal"):
                    with self.assertRaises(type(error)):
                        exec(exact_block, environment)
                    self.assertEqual(state, {"status": "STARTED"})
                    self.assertNotIn(module, passed)
                    destination.chmod.assert_not_called()
                    destination.unlink.assert_not_called()
                else:
                    exec(exact_block, environment)
                    if name == "success":
                        self.assertEqual(events, [("chmod", 0o444, False)])
                        self.assertIn(module, passed)
                        self.assertEqual(state["status"], "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS")
                        self.assertEqual(state["axioms"], [{"declaration": command, "axioms": ["propext"]}])
                        destination.unlink.assert_not_called()
                    else:
                        self.assertNotIn(module, passed)
                        self.assertEqual(state["status"], "OFFICIAL_AXIOM_OUTPUT_REJECTED")
                        self.assertEqual(state["audit_error"], str(error))
                        destination.unlink.assert_called_once_with()
                        if name == "chmod":
                            self.assertEqual(events, [("chmod", 0o444, False)])
                        else:
                            destination.chmod.assert_not_called()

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
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        total, shared_namespace = 0, 0
        for subject in manifest["subjects"]:
            commands = subject["axiom_commands"]
            self.assertTrue(all(command.startswith("W20ScalarT240.") for command in commands))
            log = "".join("'" + command + "' depends on axioms: [propext, Quot.sound]\n"
                          for command in commands)
            with self.subTest(module=subject["module"]):
                records = C.audit_axioms(log, subject["module"], commands)
                self.assertEqual([record["declaration"] for record in records], commands)
                self.assertTrue(all(record["axioms"] == ["propext", "Quot.sound"] for record in records))
            total += len(commands)
            shared_namespace += sum(not command.startswith(subject["module"].removeprefix("P196.") + ".")
                                    for command in commands)
        self.assertEqual(total, 185)
        self.assertEqual(shared_namespace, 182)
        actual = manifest["subjects"][-1]
        self.assertEqual(actual["module"], "P196.W20ScalarT240.Terminal22Selected16ResidualActualNoCode")
        self.assertEqual(actual["axiom_commands"], [
            "W20ScalarT240.Terminal22Selected16ResidualActualNoCode.caps_packed_code_exists",
            "W20ScalarT240.Terminal22Selected16ResidualActualNoCode.caps_residual_actual_restrictions",
            "W20ScalarT240.Terminal22Selected16ResidualActualNoCode.caps_original_odd_head_impossible"])
        module = "P196.W20ScalarT240.SyntheticFilename"
        command = "W20ScalarT240.SharedActual.theorem"
        private_name = "_private." + module + ".0." + command
        self.assertEqual(C.audit_axioms("'" + private_name + "' does not depend on any axioms\n",
                                      module, [command]),
                         [{"declaration": private_name, "axioms": []}])

    def test_22_axiom_rejections(self):
        cases = ["'Example.first' depends on axioms: [sorryAx]\n",
                 "'Other.first' depends on axioms: [propext]\n",
                 "'Example.first' depends on axioms: [propext]\n'Example.first' depends on axioms: []\n",
                 ""]
        for text in cases:
            with self.subTest(text=text), self.assertRaises(RuntimeError):
                C.audit_axioms(text, "P196.Example", ["first"])
        module = "P196.W20ScalarT240.SyntheticFilename"
        commands = ["W20ScalarT240.SharedActual.first", "W20ScalarT240.SharedActual.second"]
        bad_logs = [
            "'" + commands[1] + "' depends on axioms: []\n'" + commands[0] + "' depends on axioms: []\n",
            "'" + commands[0] + "' depends on axioms: []\n'" + commands[0] + "' depends on axioms: []\n",
            "'W20ScalarT240.Other.first' depends on axioms: []\n'" + commands[1] + "' depends on axioms: []\n",
            "'" + commands[0] + "' depends on axioms: [sorryAx]\n'" + commands[1] + "' depends on axioms: []\n",
            "'" + commands[0] + "' depends on axioms: []\n",
        ]
        for log in bad_logs:
            with self.subTest(qualified_log=log), self.assertRaises(RuntimeError):
                C.audit_axioms(log, module, commands)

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

    def test_32_only_19_new_outputs_in_shared_186_module_root(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        restored, selected = set(C.validate_scope(manifest)), set(dict(C.SUBJECTS))
        self.assertEqual(len(restored), 167)
        self.assertEqual(len(selected), 19)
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
        self.assertEqual(receipt["original_imports"], 167)
        self.assertEqual(receipt["new_subject_destinations"], 19)
        self.assertEqual(len(receipt["links"]), 186)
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

    def test_34_only_selected_official_originals_preserve_complete_metadata(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        basis_raw = (HERE / "OFFICIAL_AUTHENTICATION_BASIS.json").read_bytes()
        C.verify_bytes(basis_raw, C.OFFICIAL_AUTHENTICATION_BASIS, "fixture official authentication basis")
        basis = C.strict_json(basis_raw)
        legacy = copy.deepcopy(basis)
        legacy["prior_official"] = legacy["prior_official"]["previous_prior_official"]
        old_result, old_auth = self.prior_official_metadata(legacy)
        earlier = C.authenticate_reused_official(legacy, old_result, old_auth)
        original, auth = self.current_official_metadata(basis, earlier)
        authenticated = C.authenticate_current_official(basis, original, auth, earlier)
        before = copy.deepcopy((manifest, basis, authenticated))
        receipt = C.select_official_originals(manifest, basis, authenticated)
        self.assertEqual((manifest, basis, authenticated), before)
        self.assertEqual(receipt["schema"], "p196-through36-light-selected-official-originals-v1")
        self.assertEqual(receipt["status"], "EXACT_TWO_SELECTED_OFFICIAL_ORIGINALS_AUTHENTICATED")
        self.assertEqual(receipt["authentication_basis"], C.OFFICIAL_AUTHENTICATION_BASIS)
        self.assertEqual(list(C.SELECTED_OFFICIAL_MODULES), [
            "P196.W20ScalarT240.Terminal45TenNineCut",
            "P196.W20ScalarT240.Terminal45TwelveFourteenCut"])
        self.assertEqual(receipt["selected_modules"], list(C.SELECTED_OFFICIAL_MODULES))
        by_module = {row["module"]: row for row in authenticated["objects"]}
        self.assertEqual(receipt["objects"],
                         [by_module[module] for module in C.SELECTED_OFFICIAL_MODULES])
        previous = {row["module"]: row for row in basis["original_objects"]}
        installed = {row["module"]: row for row in manifest["original_objects"]}
        for module in C.SELECTED_OFFICIAL_MODULES:
            self.assertEqual(installed[module], previous[module])
            self.assertEqual(installed[module]["transport"], C.ALL_REUSED_OFFICIAL_TRANSPORTS[module])
            self.assertNotIn(module, dict(C.SUBJECTS))
        self.assertEqual(receipt["historical_originals_authenticated"], 4)
        self.assertEqual(receipt["new_compile_count"], 0)
        self.assertEqual(receipt["proof_replay_count"], 0)
        self.assertIs(receipt["canonical_acceptance"], False)
        self.assertIs(receipt["ledger_changed"], False)
        self.assertEqual({r["module"] for r in authenticated["objects"]}, set(C.ALL_REUSED_OFFICIAL_OBJECTS))
        self.assertEqual(manifest["prior_official"], basis["prior_official"])
        self.assertEqual(set(C.ALL_REUSED_OFFICIAL_OBJECTS) &
                         {r["module"] for r in manifest["original_objects"]},
                         set(C.SELECTED_OFFICIAL_MODULES))
        # Cases31/33 still authenticate all four historical originals.
        # The current selector installs only the two explicitly selected originals.
        changes = ("basis_pin", "selection_unexpected", "installed_historical",
                   "installed_duplicate", "history", "receipt_schema", "receipt_status",
                   "receipt_count", "receipt_duplicate", "receipt_unknown_module", "receipt_compile", "receipt_replay",
                   "receipt_canonical", "receipt_ledger", "selection_missing", "selection_reordered",
                   "selected_source", "selected_object", "selected_cost", "selected_axioms",
                   "selected_transport", "selected_compile", "selected_replay",
                   "record_source", "record_object", "record_cost", "record_axioms",
                   "record_recompiled", "record_replayed")
        for change in changes:
            bad_manifest, bad_basis, bad_authenticated = copy.deepcopy((manifest, basis, authenticated))
            extra = next(module for module in C.ALL_REUSED_OFFICIAL_OBJECTS
                         if module not in C.SELECTED_OFFICIAL_MODULES)
            chosen = C.SELECTED_OFFICIAL_MODULES[0]
            row = next(r for r in bad_manifest["original_objects"] if r["module"] == chosen)
            record = next(r for r in bad_authenticated["objects"] if r["module"] == chosen)
            if change == "basis_pin":
                bad_manifest["official_success_authentication_basis"]["sha256"] = "0"*64
            elif change == "selection_unexpected":
                bad_manifest["selected_official_modules"].append(extra)
            elif change == "installed_historical":
                bad_manifest["original_objects"].append(copy.deepcopy(
                    next(r for r in bad_basis["original_objects"] if r["module"] == extra)))
            elif change == "installed_duplicate":
                bad_manifest["original_objects"].append(copy.deepcopy(bad_manifest["original_objects"][0]))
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
            elif change == "receipt_unknown_module":
                bad_authenticated["objects"][0]["module"] = "P196.Synthetic.Unexpected"
            elif change == "receipt_compile":
                bad_authenticated["new_compile_count"] = 1
            elif change == "receipt_replay":
                bad_authenticated["proof_replay_count"] = 1
            elif change == "receipt_canonical":
                bad_authenticated["canonical_acceptance"] = True
            elif change == "receipt_ledger":
                bad_authenticated["ledger_changed"] = True
            elif change == "selection_missing":
                bad_manifest["selected_official_modules"].pop()
            elif change == "selection_reordered":
                bad_manifest["selected_official_modules"].reverse()
            elif change in ("selected_source", "selected_object", "selected_transport"):
                key = {"selected_source": "source", "selected_object": "object",
                       "selected_transport": "transport"}[change]
                target = row[key]["pin"] if key == "transport" else row[key]
                target["sha256"] = "0"*64
            elif change == "selected_cost":
                row["original_execution"]["elapsed_seconds"] += 1
            elif change == "selected_axioms":
                row["printed_axioms"][0]["axioms"].append("sorryAx")
            elif change in ("selected_compile", "selected_replay"):
                row["new_compile_requested" if change == "selected_compile"
                    else "proof_replay_requested"] = True
            elif change in ("record_source", "record_object"):
                record["source" if change == "record_source" else "object"]["sha256"] = "0"*64
            elif change == "record_cost":
                record["original_execution"]["elapsed_seconds"] += 1
            elif change == "record_axioms":
                record["printed_axioms"][0]["axioms"].append("sorryAx")
            elif change == "record_recompiled":
                record["recompiled"] = True
            else:
                record["proof_replayed"] = True
            with self.subTest(change=change), self.assertRaises(RuntimeError):
                C.select_official_originals(bad_manifest, bad_basis, bad_authenticated)
        for module in C.SELECTED_OFFICIAL_MODULES:
            with self.subTest(subject_overlap=module), mock.patch.object(
                    C, "SUBJECTS", C.SUBJECTS + ((module, "0"*40),)):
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
            self.assertTrue(lines[0].startswith("P196_THROUGH36_REMAINING19_RETAINED_BEGIN_BASE64="))
            self.assertTrue(lines[-1].startswith("P196_THROUGH36_REMAINING19_RETAINED_END_BASE64="))
            begin = C.strict_json(base64.b64decode(lines[0].split("=", 1)[1], validate=True))
            end = C.strict_json(base64.b64decode(lines[-1].split("=", 1)[1], validate=True))
            header = {"schema": "p196-through36-remaining19-retained-text-parts-v1", "kind": kind, "module": self.module,
                      "whole": expected_pin(payload), "parts": count, "part_byte_limit": 262144}
            self.assertEqual(begin, header)
            pieces, pins = [], []
            for index, line in enumerate(lines[1:-1]):
                self.assertTrue(line.startswith("P196_THROUGH36_REMAINING19_RETAINED_PART_BASE64="))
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

    def test_36_std2_original_metadata_preserves_pending_raw_gate(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        metadata = {}
        for filename, expected in C.STD2_METADATA_PINS.items():
            raw = (HERE / filename).read_bytes()
            C.verify_bytes(raw, expected, "fixture Std2 metadata " + filename)
            metadata[filename] = C.strict_json(raw)
        self.assertEqual(len(metadata), 6)
        api = metadata["STD2_CONSUMER_API.json"]
        chosen = api["appended_original_object"]
        prior = api["prior_std2_verification"]
        self.assertEqual(manifest["selected_official_modules"], list(C.SELECTED_OFFICIAL_MODULES))
        self.assertEqual(manifest["selected_std2_modules"], [C.STD2_MODULE])
        before = copy.deepcopy((manifest, metadata))
        with mock.patch.object(C, "git_blob", side_effect=AssertionError("metadata-only Git access")), \
             mock.patch.object(C, "api_json", side_effect=AssertionError("metadata-only network access")), \
             mock.patch.object(C, "bounded_gzip", side_effect=AssertionError("metadata-only gzip decode")), \
             mock.patch.object(C, "decode_object", side_effect=AssertionError("metadata-only raw decode")), \
             mock.patch.object(C, "copy_original", side_effect=AssertionError("metadata-only installation")), \
             mock.patch.object(C, "run_process", side_effect=AssertionError("metadata-only process")):
            receipt = C.authenticate_std2_original(manifest, metadata)
            self.assertEqual((manifest, metadata), before)
            self.assertEqual(receipt, {
                "schema": "p196-clock-boundary-seven-std2-original-authentication-v1",
                "status": "EXACT_SELECTED_STD2_ORIGINAL_METADATA_AUTHENTICATED_RAW_DECODE_PENDING",
                "original_run_id": prior["run_id"], "original_run_attempt": 1,
                "original_job_id": prior["job_id"], "original_head_sha": prior["head_sha"],
                "selected_modules": [C.STD2_MODULE], "original_source": chosen["source"],
                "original_object": chosen["object"], "original_execution": chosen["original_execution"],
                "original_axioms": chosen["printed_axioms"], "transport": chosen["transport"],
                "custody": prior["custody"], "historical_original_successes_preserved": 2,
                "raw_decode_completed": False, "raw_object_installed": False,
                "new_compile": False, "proof_replay": False, "canonical_acceptance": False})
            self.assertEqual(len(receipt["original_axioms"]), 4)
            self.assertTrue(all(not audit["axioms"] for audit in receipt["original_axioms"]))
            self.assertIs(receipt["raw_decode_completed"], False)
            self.assertIs(receipt["raw_object_installed"], False)
            self.assertEqual(receipt["original_execution"],
                             metadata["STD2_RESULT.json"]["subjects"][1]["execution"])
            changes = (
                "missing_metadata", "extra_metadata", "api_schema", "api_status",
                "manifest_selection_missing", "manifest_selection_widened", "historical_overlap",
                "run", "head", "job", "attempt", "prior_decode_completed", "prior_decode_not_required",
                "prior_compile", "prior_replay", "prior_result_pin", "custody_commit", "custody_tree",
                "source", "object", "cost", "earlier_cost", "axiom", "returncode", "termination",
                "original_limit", "original_process_count", "original_scope", "authentication_status",
                "authentication_failure", "retention_count", "retention_object", "review_failure",
                "review_boundary", "publication_boundary", "publication_reference", "publication_decode",
                "chosen_source", "chosen_object", "chosen_cost", "chosen_axioms", "chosen_transport",
                "chosen_decode_required", "chosen_decoded", "chosen_installed", "chosen_compile",
                "chosen_replay", "duplicate_selected", "unneeded_original", "unneeded_foundation")
            for change in changes:
                bad_manifest, bad = copy.deepcopy((manifest, metadata))
                bad_api = bad["STD2_CONSUMER_API.json"]
                bad_prior = bad_api["prior_std2_verification"]
                bad_chosen = bad_api["appended_original_object"]
                retained = next(r for r in bad_manifest["original_objects"] if r["module"] == C.STD2_MODULE)
                result = bad["STD2_RESULT.json"]
                subject = result["subjects"][1]
                if change == "missing_metadata":
                    bad.pop("STD2_ROOT_REVIEW.json")
                elif change == "extra_metadata":
                    bad["UNEXPECTED.json"] = {}
                elif change == "api_schema":
                    bad_api["schema"] = "invalid"
                elif change == "api_status":
                    bad_api["status"] = "invalid"
                elif change == "manifest_selection_missing":
                    bad_manifest["selected_std2_modules"] = []
                elif change == "manifest_selection_widened":
                    bad_manifest["selected_std2_modules"].append(prior["original_successes"][0]["module"])
                elif change == "historical_overlap":
                    bad_manifest["selected_official_modules"].append(next(iter(C.ALL_REUSED_OFFICIAL_OBJECTS)))
                elif change in ("run", "head", "job", "attempt"):
                    key = {"run": "run_id", "head": "head_sha", "job": "job_id", "attempt": "run_attempt"}[change]
                    value = "0"*40 if key == "head_sha" else bad_prior[key] + 1
                    bad_prior[key] = bad_manifest["prior_std2_verification"][key] = value
                elif change in ("prior_decode_completed", "prior_decode_not_required", "prior_compile", "prior_replay"):
                    key, value = {
                        "prior_decode_completed": ("raw_decode_completed", True),
                        "prior_decode_not_required": ("raw_decode_required_before_reuse", False),
                        "prior_compile": ("new_compile_requested", True),
                        "prior_replay": ("proof_replay_requested", True)}[change]
                    bad_prior[key] = bad_manifest["prior_std2_verification"][key] = value
                elif change == "prior_result_pin":
                    bad_prior["result"]["sha256"] = "0"*64
                    bad_manifest["prior_std2_verification"]["result"]["sha256"] = "0"*64
                elif change in ("custody_commit", "custody_tree"):
                    key = "commit" if change == "custody_commit" else "tree"
                    bad_prior["custody"][key] = "0"*40
                    bad_manifest["prior_std2_verification"]["custody"][key] = "0"*40
                elif change == "source":
                    subject["source"]["sha256"] = "0"*64
                elif change == "object":
                    subject["object"]["sha256"] = "0"*64
                elif change == "cost":
                    subject["execution"]["elapsed_seconds"] += 1
                elif change == "earlier_cost":
                    result["subjects"][0]["execution"]["elapsed_seconds"] += 1
                elif change == "axiom":
                    subject["axioms"][0]["axioms"].append("sorryAx")
                elif change == "returncode":
                    subject["execution"]["returncode"] = 1
                elif change == "termination":
                    subject["execution"]["termination"] = "synthetic"
                elif change == "original_limit":
                    subject["execution"]["address_space_limit_bytes"] += 1
                elif change == "original_process_count":
                    result["native_invocations_count_is_lower_bound"] = True
                elif change == "original_scope":
                    result["old_proof_replays"] = 1
                elif change == "authentication_status":
                    bad["STD2_AUTHENTICATION.json"]["status"] = "invalid"
                elif change == "authentication_failure":
                    bad["STD2_AUTHENTICATION.json"]["failed"] = 1
                elif change == "retention_count":
                    bad["STD2_RETENTION.json"]["counts"]["owned_files_including_this_manifest"] = 35
                elif change == "retention_object":
                    bad["STD2_RETENTION.json"]["objects"][1]["original_object"]["sha256"] = "0"*64
                elif change == "review_failure":
                    bad["STD2_ROOT_REVIEW.json"]["failed"] = 1
                elif change == "review_boundary":
                    bad["STD2_ROOT_REVIEW.json"]["candidate"]["outside_changes"] = 1
                elif change == "publication_boundary":
                    bad["STD2_PUBLICATION.json"]["modified"] = 1
                elif change == "publication_reference":
                    bad["STD2_PUBLICATION.json"]["final_reference_readback"]["object"]["sha"] = "0"*40
                elif change == "publication_decode":
                    bad["STD2_PUBLICATION.json"]["raw_gzip_decodes"] = 1
                elif change in ("chosen_source", "chosen_object", "chosen_transport"):
                    key = {"chosen_source": "source", "chosen_object": "object", "chosen_transport": "transport"}[change]
                    for row in (bad_chosen, retained):
                        target = row[key]["pin"] if key == "transport" else row[key]
                        target["sha256"] = "0"*64
                elif change == "chosen_cost":
                    for row in (bad_chosen, retained):
                        row["original_execution"]["elapsed_seconds"] += 1
                elif change == "chosen_axioms":
                    for row in (bad_chosen, retained):
                        row["printed_axioms"][0]["axioms"].append("sorryAx")
                elif change in ("chosen_decode_required", "chosen_decoded", "chosen_installed",
                                "chosen_compile", "chosen_replay"):
                    key, value = {
                        "chosen_decode_required": ("bounded_gzip_and_raw_verification_required", False),
                        "chosen_decoded": ("raw_bounded_decode", "COMPLETED"),
                        "chosen_installed": ("raw_object_installed", True),
                        "chosen_compile": ("new_compile_requested", True),
                        "chosen_replay": ("proof_replay_requested", True)}[change]
                    for row in (bad_chosen, retained):
                        row[key] = value
                elif change == "duplicate_selected":
                    bad_manifest["original_objects"].append(copy.deepcopy(retained))
                elif change == "unneeded_original":
                    bad_manifest["original_objects"].append({"module": prior["original_successes"][0]["module"]})
                else:
                    bad_manifest["foundation_bundle"]["selected"].append(
                        {"module": prior["original_successes"][0]["module"]})
                with self.subTest(change=change), self.assertRaises(RuntimeError):
                    C.authenticate_std2_original(bad_manifest, bad)
            for module in (C.STD2_MODULE, prior["original_successes"][0]["module"]):
                with self.subTest(subject_overlap=module), mock.patch.object(
                        C, "SUBJECTS", C.SUBJECTS + ((module, "0"*40),)):
                    with self.assertRaises(RuntimeError):
                        C.authenticate_std2_original(manifest, metadata)
        self.assertEqual((manifest, metadata), before)


    def test_37_recent_originals_preserve_full_costs_and_raw_pending_contract(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        api_raw = (HERE / "RECENT_ORIGINALS_API.json").read_bytes()
        C.verify_bytes(api_raw, C.RECENT_API_PIN, "fixture recent original API")
        api = C.strict_json(api_raw)
        metadata = {}
        for filename, expected in api["metadata_bindings"].items():
            raw = (HERE / filename).read_bytes()
            C.verify_bytes(raw, expected, "fixture recent original metadata " + filename)
            metadata[filename] = C.strict_json(raw)
            with self.subTest(staged_metadata_pin=filename), self.assertRaises(RuntimeError):
                C.verify_bytes(raw + b"\n", expected, "synthetic changed staged metadata")
        self.assertEqual(len(metadata), 23)
        self.assertEqual(api["selected_modules"], C.RECENT_SELECTED_MODULES)
        self.assertEqual(manifest["selected_recent_modules"], C.RECENT_SELECTED_MODULES)
        self.assertEqual(len(C.RECENT_SELECTED_MODULES), 24)
        self.assertEqual(C.RECENT_SELECTED_MODULES, sorted(set(C.RECENT_SELECTED_MODULES)))
        self.assertEqual(manifest["selected_official_modules"], list(C.SELECTED_OFFICIAL_MODULES))
        self.assertEqual(manifest["selected_std2_modules"], [C.STD2_MODULE])
        history_raw = (HERE / "SUBJECT_HISTORY.json").read_bytes()
        C.verify_bytes(history_raw, C.SUBJECT_HISTORY_PIN, "fixture complete current subject histories")
        history = C.strict_json(history_raw)
        self.assertEqual(history, manifest["subject_history"])
        self.assertEqual(history["counts"], {
            "current_source_first_invocations": 13,
            "observed_failure_repair_invocations": 6,
            "source_inferred_blocked_amendments": 6, "unchanged_blocked_sources": 7,
            "qualification_gap_reverifications": 0, "accepted_original_recompiles": 0})
        self.assertEqual(C.QUALIFICATION_GAP_MODULES, [])
        self.assertEqual(history["native195_raw_objects_adopted"], 0)
        self.assertEqual(history["successful_native33_originals"], C.NATIVE33_SELECTED_MODULES)
        self.assertTrue(set(C.NATIVE33_SELECTED_MODULES).isdisjoint(dict(C.SUBJECTS)))
        self.assertFalse(set(C.RECENT_SELECTED_MODULES) & set(dict(C.SUBJECTS)))
        before = copy.deepcopy((manifest, api, metadata))
        with mock.patch.object(C, "git_blob", side_effect=AssertionError("metadata-only Git access")), \
             mock.patch.object(C, "api_json", side_effect=AssertionError("metadata-only network access")), \
             mock.patch.object(C, "bounded_gzip", side_effect=AssertionError("metadata-only gzip decode")), \
             mock.patch.object(C, "decode_object", side_effect=AssertionError("metadata-only raw decode")), \
             mock.patch.object(C, "copy_original", side_effect=AssertionError("metadata-only installation")), \
             mock.patch.object(C, "run_process", side_effect=AssertionError("metadata-only process")):
            receipt = C.authenticate_recent_originals(manifest, api, metadata)
            self.assertEqual((manifest, api, metadata), before)
            selected = {row["module"]: row for row in api["original_objects"]}
            records = []
            for batch_name in ("native7", "global96", "forest7", "native33"):
                batch = api["batches"][batch_name]
                result = metadata[batch["result_file"]]
                originals = {row["module"]: row for row in result["subjects"]}
                for module in batch["modules"]:
                    row, original = selected[module], originals[module]
                    self.assertEqual(row["source"], original["source"])
                    self.assertEqual(row["object"], original["object"])
                    self.assertEqual(row["object"], original["retained_original_object"])
                    self.assertEqual(row["original_execution"], original["execution"])
                    self.assertEqual(row["printed_axioms"], original["axioms"])
                    self.assertEqual(row["transport"]["retained_commit"], batch["custody"]["commit"])
                    self.assertTrue(row["transport"]["retained_path"].startswith(batch["custody"]["prefix"] + "/"))
                    self.assertEqual(row["transport"]["kind"], "gzip")
                    self.assertEqual(original["status"], "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS")
                    records.append({
                        "module": module, "source": row["source"], "object": row["object"],
                        "original_execution": row["original_execution"],
                        "printed_axioms": row["printed_axioms"],
                        "original_status": original["status"],
                        "original_source_changed": original.get("source_changed"),
                        "qualification": row["qualification"], "transport": row["transport"],
                        "batch": batch_name, "raw_verification_completed": False,
                        "new_compile": False, "proof_replay": False})
            expected_forest = {
                "schema": "p196-through36-light-forest7-original-authentication-v1",
                "status": "FOUR_SELECTED_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
                "original_run": {"run_id": 52047547982, "job_id": 160930649182, "attempt": 1,
                                 "head_sha": "8a09417faadcf5191fad4bd7f2b6df1cc28b7e13"},
                "selected_modules": C.FOREST7_SELECTED_MODULES, "original_successes_preserved": 7,
                "original_costs_unchanged": True,
                "qualified_forward_preserved": metadata["RECENT_FOREST7_RESULT.json"]["qualified_forward_original"],
                "raw_verification_completed": False, "raw_installations": 0,
                "new_compile_count": 0, "proof_replay_count": 0,
                "canonical_acceptance": False, "ledger_adoption": False}
            expected_native33 = {
                "schema": "p196-native33-original-authentication-v1",
                "status": "SELECTED_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
                "original_run": {"run_id": 52068797408, "run_attempt": 1,
                    "job_id": 160998588408, "head": "5e47c88bb257f674b3becfb95bb35d7cdc84fb28"},
                "selected_modules": C.NATIVE33_SELECTED_MODULES,
                "complete_original_success_count": 14,
                "complete_original_failure_count": 6, "complete_original_blocked_count": 13,
                "raw_verification_completed": False, "raw_installations": 0,
                "new_compile_count": 0, "proof_replay_count": 0,
                "canonical_acceptance": False, "ledger_adoption": False}
            self.assertEqual(receipt, {
                "schema": "p196-through36-remaining19-recent-original-authentication-v1",
                "status": "EXACT_24_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
                "selected_modules": C.RECENT_SELECTED_MODULES, "objects": records,
                "batch_counts": {"native7": 5, "global96": 1, "forest7": 4, "native33": 14},
                "forest7_originals": expected_forest, "native33_originals": expected_native33,
                "original_costs_unchanged": True, "local_qualifications_preserved": True,
                "raw_verification_completed": False, "new_compile_count": 0,
                "proof_replay_count": 0, "canonical_acceptance": False, "ledger_changed": False})
            self.assertEqual(len(receipt["objects"]), 24)
            self.assertTrue(all(r["original_status"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"
                                for r in receipt["objects"]))
            self.assertEqual(len(receipt["forest7_originals"]["selected_modules"]), 4)
            self.assertIs(receipt["forest7_originals"]["raw_verification_completed"], False)
            self.assertEqual(receipt["forest7_originals"]["raw_installations"], 0)
            self.assertTrue(all(r["raw_verification_completed"] is False
                                and r["new_compile"] is False and r["proof_replay"] is False
                                for r in receipt["objects"]))
            changes = (
                "api_schema", "api_status", "api_selection_missing", "api_selection_widened",
                "api_selection_reordered", "manifest_selection_missing", "manifest_selection_widened",
                "missing_metadata", "extra_metadata", "missing_batch", "extra_batch",
                "changed_history", "missing_history", "changed_recent_row", "missing_recent_row",
                "duplicate_api_row", "missing_api_row", "changed_installed_row", "missing_installed_row",
                "batch_modules_missing", "batch_modules_duplicate", "batch_modules_reordered",
                "batch_modules_unknown", "batch_modules_overlap", "batch_result_pin", "batch_result_file",
                "batch_status", "result_canonical", "result_ledger", "result_compile", "result_replay",
                "duplicate_result_subject", "original_status", "original_source", "original_object",
                "retained_object", "original_cost", "original_axioms", "returncode", "termination",
                "wall_limit", "address_space_limit", "new_compile", "proof_replay",
                "empty_qualification", "nonstring_qualification", "forbidden_axiom",
                "empty_declaration", "nonstring_declaration", "custody_commit", "custody_prefix",
                "transport_commit", "transport_path", "transport_traversal", "transport_kind",
                "empty_object", "oversized_object")
            for change in changes:
                bad_manifest, bad_api, bad_metadata = copy.deepcopy((manifest, api, metadata))
                batch_name = "native7"
                batch = bad_api["batches"][batch_name]
                prior_batch = bad_manifest["prior_recent_verifications"][batch_name]
                chosen = batch["modules"][0]
                row = next(r for r in bad_api["original_objects"] if r["module"] == chosen)
                recent_row = next(r for r in bad_manifest["recent_originals"] if r["module"] == chosen)
                installed_row = next(r for r in bad_manifest["original_objects"] if r["module"] == chosen)
                copies = (row, recent_row, installed_row)
                result = bad_metadata[batch["result_file"]]
                original = next(r for r in result["subjects"] if r["module"] == chosen)
                if change == "api_schema":
                    bad_api["schema"] = "invalid"
                elif change == "api_status":
                    bad_api["status"] = "invalid"
                elif change == "api_selection_missing":
                    bad_api["selected_modules"].pop()
                elif change == "api_selection_widened":
                    bad_api["selected_modules"].append("P196.Test.Unexpected")
                elif change == "api_selection_reordered":
                    bad_api["selected_modules"].reverse()
                elif change == "manifest_selection_missing":
                    bad_manifest["selected_recent_modules"].pop()
                elif change == "manifest_selection_widened":
                    bad_manifest["selected_recent_modules"].append("P196.Test.Unexpected")
                elif change == "missing_metadata":
                    bad_metadata.pop(next(iter(bad_metadata)))
                elif change == "extra_metadata":
                    bad_metadata["UNEXPECTED.json"] = {}
                elif change == "missing_batch":
                    bad_api["batches"].pop("global96")
                elif change == "extra_batch":
                    bad_api["batches"]["unexpected"] = {}
                elif change == "changed_history":
                    prior_batch["fixture_changed_history"] = True
                elif change == "missing_history":
                    bad_manifest["prior_recent_verifications"].pop("global96")
                elif change == "changed_recent_row":
                    recent_row["qualification"] = "synthetic changed row"
                elif change == "missing_recent_row":
                    bad_manifest["recent_originals"].pop()
                elif change == "duplicate_api_row":
                    bad_api["original_objects"][-1] = copy.deepcopy(bad_api["original_objects"][0])
                    bad_manifest["recent_originals"] = copy.deepcopy(bad_api["original_objects"])
                elif change == "missing_api_row":
                    bad_api["original_objects"].pop()
                    bad_manifest["recent_originals"] = copy.deepcopy(bad_api["original_objects"])
                elif change == "changed_installed_row":
                    installed_row["qualification"] = "synthetic changed installed row"
                elif change == "missing_installed_row":
                    bad_manifest["original_objects"].remove(installed_row)
                elif change in ("batch_modules_missing", "batch_modules_duplicate",
                                "batch_modules_reordered", "batch_modules_unknown"):
                    modules = copy.deepcopy(batch["modules"])
                    if change == "batch_modules_missing":
                        modules.pop()
                    elif change == "batch_modules_duplicate":
                        modules[-1] = modules[0]
                    elif change == "batch_modules_reordered":
                        modules.reverse()
                    else:
                        modules[-1] = "P196.Test.Unexpected"
                        modules.sort()
                    batch["modules"] = copy.deepcopy(modules)
                    prior_batch["modules"] = copy.deepcopy(modules)
                elif change == "batch_modules_overlap":
                    modules = copy.deepcopy(bad_api["batches"]["forest7"]["modules"])
                    modules[-1] = bad_api["batches"]["native7"]["modules"][0]
                    modules.sort()
                    bad_api["batches"]["forest7"]["modules"] = copy.deepcopy(modules)
                    bad_manifest["prior_recent_verifications"]["forest7"]["modules"] = copy.deepcopy(modules)
                elif change == "batch_result_pin":
                    batch["original_result"]["sha256"] = "0"*64
                    prior_batch["original_result"]["sha256"] = "0"*64
                elif change == "batch_result_file":
                    batch["result_file"] = prior_batch["result_file"] = "MISSING.json"
                elif change == "batch_status":
                    batch["expected_subject_status"] = prior_batch["expected_subject_status"] = "invalid"
                elif change in ("result_canonical", "result_ledger", "result_compile", "result_replay"):
                    key, value = {
                        "result_canonical": ("canonical_acceptance", True),
                        "result_ledger": ("ledger_changed", True),
                        "result_compile": ("old_source_compiles", 1),
                        "result_replay": ("old_proof_replays", 1)}[change]
                    result[key] = value
                elif change == "duplicate_result_subject":
                    result["subjects"].append(copy.deepcopy(result["subjects"][0]))
                elif change == "original_status":
                    original["status"] = "invalid"
                elif change in ("original_source", "original_object", "retained_object"):
                    key = {"original_source": "source", "original_object": "object",
                           "retained_object": "retained_original_object"}[change]
                    original[key]["sha256"] = "0"*64
                elif change == "original_cost":
                    original["execution"]["elapsed_seconds"] += 1
                elif change == "original_axioms":
                    original["axioms"][0]["axioms"].append("sorryAx")
                elif change in ("returncode", "termination", "wall_limit", "address_space_limit"):
                    key, value = {
                        "returncode": ("returncode", 1),
                        "termination": ("termination", "synthetic"),
                        "wall_limit": ("wall_limit_seconds", 1199),
                        "address_space_limit": ("address_space_limit_bytes", 6442450943)}[change]
                    original["execution"][key] = value
                    for item in copies:
                        item["original_execution"][key] = value
                elif change in ("new_compile", "proof_replay"):
                    key = "new_compile_requested" if change == "new_compile" else "proof_replay_requested"
                    for item in copies:
                        item[key] = True
                elif change in ("empty_qualification", "nonstring_qualification"):
                    for item in copies:
                        item["qualification"] = "" if change == "empty_qualification" else 1
                elif change in ("forbidden_axiom", "empty_declaration", "nonstring_declaration"):
                    for audits in (original["axioms"], *(item["printed_axioms"] for item in copies)):
                        if change == "forbidden_axiom":
                            audits[0]["axioms"].append("sorryAx")
                        else:
                            audits[0]["declaration"] = "" if change == "empty_declaration" else 1
                elif change == "custody_commit":
                    batch["custody"]["commit"] = prior_batch["custody"]["commit"] = "invalid"
                elif change == "custody_prefix":
                    batch["custody"]["prefix"] = prior_batch["custody"]["prefix"] = "../escape"
                elif change in ("transport_commit", "transport_path", "transport_traversal", "transport_kind"):
                    key, value = {
                        "transport_commit": ("retained_commit", "0"*40),
                        "transport_path": ("retained_path", "outside/original.gz"),
                        "transport_traversal": ("retained_path", "../escape"),
                        "transport_kind": ("kind", "raw")}[change]
                    for item in copies:
                        item["transport"][key] = value
                elif change in ("empty_object", "oversized_object"):
                    value = 0 if change == "empty_object" else 67108865
                    original["object"]["bytes"] = value
                    original["retained_original_object"]["bytes"] = value
                    for item in copies:
                        item["object"]["bytes"] = value
                with self.subTest(change=change), self.assertRaises(RuntimeError):
                    C.authenticate_recent_originals(bad_manifest, bad_api, bad_metadata)
            for batch_name in ("native7", "global96", "forest7", "native33"):
                module = api["batches"][batch_name]["modules"][0]
                with self.subTest(successful_subject_overlap=batch_name), mock.patch.object(
                        C, "SUBJECTS", C.SUBJECTS + ((module, "0"*40),)):
                    with self.assertRaises(RuntimeError):
                        C.authenticate_recent_originals(manifest, api, metadata)
            # All seven Forest7 histories remain authenticated even though only four are installed.
            forest_changes = (
                "legacy_schema", "legacy_status", "legacy_count", "legacy_batch", "legacy_selected_row",
                "result_schema", "result_status", "result_counts", "result_activation",
                "auth_status", "auth_run", "auth_result_pin", "locator_run", "locator_result",
                "publication_status", "publication_forced", "publication_once", "publication_boundary",
                "publication_reference", "publication_raw", "publication_compile", "publication_recompile",
                "publication_canonical", "publication_ledger", "global_toolchain", "global_foundation",
                "global_imports", "global_forward", "forward_promotion", "historical_missing",
                "historical_duplicate", "history_stdout", "history_cost", "history_axiom",
                "compressed_pin", "envelope_pin", "selected_transport_pin", "selected_transport_path",
                "selected_provenance", "selected_qualification", "selected_canonical", "selected_ledger")
            for change in forest_changes:
                bm, ba, md = copy.deepcopy((manifest, api, metadata))
                legacy = md["HISTORICAL_RECENT65_API.json"]
                result = md["RECENT_FOREST7_RESULT.json"]
                auth = md["RECENT_FOREST7_AUTH.json"]
                locators = md["RECENT_FOREST7_OBJECTS.json"]
                publication = md["RECENT_FOREST7_PUBLICATION.json"]
                unselected = next(row["module"] for row in result["subjects"]
                                  if row["module"] not in C.FOREST7_SELECTED_MODULES)
                u = next(row for row in result["subjects"] if row["module"] == unselected)
                au = next(row for row in auth["successful_originals"] if row["module"] == unselected)
                lu = next(row for row in locators["objects"] if row["module"] == unselected)
                selected_module = C.FOREST7_SELECTED_MODULES[0]
                copies = [next(row for row in rows if row["module"] == selected_module)
                          for rows in (ba["original_objects"], bm["recent_originals"], bm["original_objects"])]
                if change == "legacy_schema":
                    legacy["schema"] = "invalid"
                elif change == "legacy_status":
                    legacy["status"] = "invalid"
                elif change == "legacy_count":
                    legacy["original_objects"].pop()
                elif change == "legacy_batch":
                    legacy["batches"]["native7"]["fixture_changed_history"] = True
                elif change == "legacy_selected_row":
                    next(row for row in legacy["original_objects"]
                         if row["module"] == ba["batches"]["native7"]["modules"][0])["qualification"] = "changed"
                elif change == "result_schema":
                    result["schema"] = "invalid"
                elif change == "result_status":
                    result["status"] = "invalid"
                elif change == "result_counts":
                    result["native_invocations"] = 6
                elif change == "result_activation":
                    result["activation"]["commit"] = "0"*40
                elif change == "auth_status":
                    auth["status"] = "RAW_OBJECTS_ALREADY_INSTALLED"
                elif change == "auth_run":
                    auth["run_id"] += 1
                elif change == "auth_result_pin":
                    auth["original_result"]["sha256"] = "0"*64
                elif change == "locator_run":
                    locators["original_run"]["job_id"] += 1
                elif change == "locator_result":
                    locators["original_result"]["sha256"] = "0"*64
                elif change == "publication_status":
                    publication["status"] = "invalid"
                elif change == "publication_forced":
                    publication["forced"] = True
                elif change == "publication_once":
                    publication["ordinary_create_once"] = False
                elif change == "publication_boundary":
                    publication["commit"] = "0"*40
                elif change == "publication_reference":
                    publication["post_reference"]["object"]["sha"] = "0"*40
                elif change == "publication_raw":
                    publication["raw_objects_installed"] = 1
                elif change == "publication_compile":
                    publication["additional_native_invocations"] = 1
                elif change == "publication_recompile":
                    publication["accepted_source_recompilations"] = 1
                elif change == "publication_canonical":
                    publication["canonical_acceptance"] = True
                elif change == "publication_ledger":
                    publication["ledger_adoption"] = True
                elif change in ("global_toolchain", "global_foundation", "global_imports", "global_forward"):
                    key = {"global_toolchain": "original_toolchain", "global_foundation": "original_foundation",
                           "global_imports": "original_shared_import_root",
                           "global_forward": "qualified_forward_original"}[change]
                    auth[key] = None
                elif change == "forward_promotion":
                    result["qualified_forward_original"]["canonical_acceptance"] = True
                    auth["qualified_forward_original"] = copy.deepcopy(result["qualified_forward_original"])
                elif change == "historical_missing":
                    result["subjects"].remove(u)
                elif change == "historical_duplicate":
                    result["subjects"].append(copy.deepcopy(u))
                elif change == "history_stdout":
                    au["stdout"]["sha256"] = "0"*64
                elif change == "history_cost":
                    u["execution"]["elapsed_seconds"] += 1
                elif change == "history_axiom":
                    u["axioms"].append({"declaration": "W20ScalarT240.Synthetic.changed", "axioms": ["sorryAx"]})
                elif change == "compressed_pin":
                    au["compressed"]["sha256"] = "0"*64
                elif change == "envelope_pin":
                    lu["original_envelope"] = copy.deepcopy(self.object)
                elif change == "selected_transport_pin":
                    for row in copies:
                        row["transport"]["pin"]["sha256"] = "0"*64
                elif change == "selected_transport_path":
                    for row in copies:
                        row["transport"]["retained_path"] += ".changed"
                elif change == "selected_provenance":
                    for row in copies:
                        row["original_toolchain"] = None
                elif change == "selected_qualification":
                    for row in copies:
                        row["qualification"] = "synthetic promoted qualification"
                elif change == "selected_canonical":
                    for row in copies:
                        row["canonical_acceptance"] = True
                else:
                    for row in copies:
                        row["ledger_adoption"] = True
                with self.subTest(forest_history=change), self.assertRaises(RuntimeError):
                    C.authenticate_recent_originals(bm, ba, md)

            history_before = copy.deepcopy(history)
            original33 = metadata["RECENT_NATIVE33_RESULT.json"]
            original33_before = copy.deepcopy(original33)
            history_receipt = C.authenticate_subject_history(manifest, history, original33)
            self.assertEqual(history, history_before)
            self.assertEqual(original33, original33_before)
            self.assertEqual(history_receipt, {
                "schema": "p196-through36-remaining19-subject-history-authentication-v1",
                "status": "EXACT_SIX_FAILED_AND_THIRTEEN_BLOCKED_HISTORIES_PRESERVED",
                "prior_histories": history["subjects"], "original_result": history["original_result"],
                "reused_native33_success_count": 14, "raw_objects_adopted_from_native195": 0,
                "planned_current_source_first_invocations": 13,
                "planned_observed_failure_repair_invocations": 6,
                "planned_qualification_gap_reverifications": 0,
                "accepted_original_recompiles": 0, "canonical_acceptance": False})
            history_changes = (
                "schema", "status", "manifest_history_mismatch", "counts", "canonical", "ledger",
                "native195_raw_adoption", "order", "current_source", "previous_source",
                "prior_status", "verification_kind", "preparation_kind", "saved_old_record",
                "saved_prior_history", "repair_index", "repair_peer", "observed_flag",
                "new_source_invoked", "accepted_recompile", "changed_flag", "original_result_pin",
                "original_schema", "missing_original", "duplicate_original", "changed_success_set",
                "successful_list", "successful_import_missing", "subject_original_overlap",
                "duplicate_prior_history", "failed_returncode", "failed_termination",
                "blocked_execution", "blocked_object", "preventive_no_change",
                "preventive_repair_missing", "unchanged_marked_changed", "unchanged_repair_added",
                "subject_source", "subject_status")
            for change in history_changes:
                bm, bh, bo = copy.deepcopy((manifest, history, original33))
                bm["subject_history"] = bh
                observed = next(row for row in bh["subjects"]
                                if row["preparation_kind"] == "OBSERVED_FAILURE_PROOF_ONLY_REPAIR")
                preventive = next(row for row in bh["subjects"]
                                  if row["preparation_kind"] == "BLOCKED_SOURCE_INFERRED_PROOF_AMENDMENT")
                unchanged = next(row for row in bh["subjects"]
                                 if row["preparation_kind"] == "UNCHANGED_ORIGINALLY_BLOCKED_SOURCE")
                saved = observed
                subject = next(row for row in bm["subjects"] if row["module"] == saved["module"])
                failed = next(row for row in bo["subjects"] if row["module"] == observed["module"])
                blocked_row = next(row for row in bo["subjects"] if row["module"] == preventive["module"])
                if change == "schema":
                    bh["schema"] = "invalid"
                elif change == "status":
                    bh["status"] = "invalid"
                elif change == "manifest_history_mismatch":
                    bm["subject_history"] = copy.deepcopy(bh)
                    bm["subject_history"]["fixture_changed_history"] = True
                elif change == "counts":
                    bh["counts"]["observed_failure_repair_invocations"] = 0
                elif change == "canonical":
                    bh["canonical_acceptance"] = True
                elif change == "ledger":
                    bh["ledger_adoption"] = True
                elif change == "native195_raw_adoption":
                    bh["native195_raw_objects_adopted"] = 1
                elif change == "order":
                    bh["subjects"].reverse()
                elif change == "current_source":
                    saved["current_source"]["sha256"] = "0"*64
                elif change == "previous_source":
                    saved["previous_source"]["git_blob"] = "0"*40
                elif change == "prior_status":
                    saved["prior_status"] = "OFFICIAL_ACCEPTED"
                elif change == "verification_kind":
                    saved["verification_kind"] = "CURRENT_SOURCE_FIRST_INVOCATION"
                elif change == "preparation_kind":
                    saved["preparation_kind"] = "UNCHANGED_ORIGINALLY_BLOCKED_SOURCE"
                elif change == "saved_old_record":
                    saved["original_native33_record"]["execution"]["elapsed_seconds"] += 1
                elif change == "saved_prior_history":
                    saved["original_native33_prior_history"]["fixture_changed_history"] = True
                elif change == "repair_index":
                    saved["repair_source_index"] = None
                elif change == "repair_peer":
                    saved["repair_peer"] = None
                elif change == "observed_flag":
                    preventive["original_invocation_observed"] = True
                elif change == "new_source_invoked":
                    saved["new_source_invoked"] = True
                elif change == "accepted_recompile":
                    saved["successful_original_recompile"] = True
                elif change == "changed_flag":
                    saved["source_changed"] = False
                elif change == "original_result_pin":
                    bh["original_result"]["sha256"] = "0"*64
                elif change == "original_schema":
                    bo["schema"] = "invalid"
                elif change == "missing_original":
                    bo["subjects"].pop()
                elif change == "duplicate_original":
                    bo["subjects"][-1] = copy.deepcopy(bo["subjects"][0])
                elif change == "changed_success_set":
                    next(row for row in bo["subjects"] if row["module"] in C.NATIVE33_SELECTED_MODULES)["status"] = "UNKNOWN"
                elif change == "successful_list":
                    bh["successful_native33_originals"].reverse()
                elif change == "successful_import_missing":
                    bm["original_objects"] = [row for row in bm["original_objects"]
                                              if row["module"] != C.NATIVE33_SELECTED_MODULES[0]]
                elif change == "subject_original_overlap":
                    bm["original_objects"].append({"module": observed["module"]})
                elif change == "duplicate_prior_history":
                    rows = bo["subject_history_authentication"]["prior_histories"]
                    rows[-1] = copy.deepcopy(rows[0])
                elif change in ("failed_returncode", "failed_termination"):
                    key, value = ("returncode", 0) if change == "failed_returncode" else ("termination", "synthetic")
                    failed["execution"][key] = value
                    saved["original_native33_record"] = copy.deepcopy(failed)
                    subject["original_native33_record"] = copy.deepcopy(failed)
                elif change in ("blocked_execution", "blocked_object"):
                    key = "execution" if change == "blocked_execution" else "object"
                    blocked_row[key] = {"synthetic": True}
                    preventive["original_native33_record"] = copy.deepcopy(blocked_row)
                    next(row for row in bm["subjects"] if row["module"] == preventive["module"])["original_native33_record"] = copy.deepcopy(blocked_row)
                elif change == "preventive_no_change":
                    item = next(row for row in bm["subjects"] if row["module"] == preventive["module"])
                    item["source"] = copy.deepcopy(item["previous_source"])
                    preventive["current_source"] = copy.deepcopy(item["source"])
                    preventive["source_changed"] = False
                elif change == "preventive_repair_missing":
                    item = next(row for row in bm["subjects"] if row["module"] == preventive["module"])
                    item["repair_source_index"] = preventive["repair_source_index"] = None
                    item["repair_peer"] = preventive["repair_peer"] = None
                elif change == "unchanged_marked_changed":
                    item = next(row for row in bm["subjects"] if row["module"] == unchanged["module"])
                    item["source"]["git_blob"] = "0"*40
                    unchanged["current_source"] = copy.deepcopy(item["source"])
                    unchanged["source_changed"] = True
                elif change == "unchanged_repair_added":
                    item = next(row for row in bm["subjects"] if row["module"] == unchanged["module"])
                    item["repair_source_index"] = unchanged["repair_source_index"] = copy.deepcopy(observed["repair_source_index"])
                    item["repair_peer"] = unchanged["repair_peer"] = copy.deepcopy(observed["repair_peer"])
                elif change == "subject_source":
                    bm["subjects"][0]["source"]["sha256"] = "0"*64
                else:
                    bm["subjects"][0]["prior_status"] = "OFFICIAL_ACCEPTED"
                with self.subTest(subject_history=change), self.assertRaises(RuntimeError):
                    C.authenticate_subject_history(bm, bh, bo)
            self.assertEqual(history, history_before)
            self.assertEqual(original33, original33_before)

        self.assertEqual((manifest, api, metadata), before)

    def test_38_native33_complete_custody_and_fourteen_originals(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        api_raw = (HERE / "RECENT_ORIGINALS_API.json").read_bytes()
        C.verify_bytes(api_raw, C.RECENT_API_PIN, "fixture current24 original API")
        api = C.strict_json(api_raw)
        metadata = {}
        for filename, expected in api["metadata_bindings"].items():
            raw = (HERE / filename).read_bytes()
            C.verify_bytes(raw, expected, "fixture complete Native33 metadata " + filename)
            metadata[filename] = C.strict_json(raw)
        self.assertEqual(len(metadata), 23)
        original = metadata["RECENT_NATIVE33_RESULT.json"]
        previous = metadata["RECENT_NATIVE33_RESTORATION.json"]
        auth = metadata["RECENT_NATIVE33_AUTH.json"]
        locators = metadata["RECENT_NATIVE33_OBJECTS.json"]
        readbacks = metadata["RECENT_NATIVE33_READBACKS.json"]
        batch = api["batches"]["native33"]
        self.assertEqual(len(original["subjects"]), 33)
        self.assertEqual([r["module"] for r in original["subjects"]],
                         [r["module"] for r in previous["subjects"]])
        self.assertEqual([sum(r["status"] == status for r in original["subjects"])
                          for status in ("OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                                         "OFFICIAL_COMPILE_FAILED", "BLOCKED_BY_FAILED_SUBJECT")],
                         [14, 6, 13])
        self.assertEqual(original["native_invocations"], 20)
        self.assertEqual(original["started_without_final_process_record"], [])
        self.assertEqual(original["subject_history_authentication"]["prior_histories"],
                         previous["subject_history"]["subjects"])
        self.assertEqual(original["subject_history_authentication"]["planned_qualification_gap_reverifications"], 3)
        self.assertEqual(original["subject_history_authentication"]["raw_objects_adopted_from_native195"], 0)
        self.assertEqual(len(C.NATIVE33_SELECTED_MODULES), 14)
        self.assertTrue(set(C.NATIVE33_SELECTED_MODULES).isdisjoint(dict(C.SUBJECTS)))
        old_rows = previous["original_objects"] + previous["foundation_bundle"]["selected"]
        current_rows = {r["module"]: r for r in
                        manifest["original_objects"] + manifest["foundation_bundle"]["selected"]}
        self.assertEqual(len(old_rows), 153)
        self.assertTrue(all(current_rows[r["module"]] == r for r in old_rows))
        self.assertEqual(len(readbacks["compressed_readbacks"]), 14)
        self.assertTrue(all(r["exact_original_base64"] is True and
                            r["raw_gzip_decompression"] is False
                            for r in readbacks["compressed_readbacks"]))
        # Prior installations are historical facts; the current reuse gate remains pending.
        self.assertIs(original["authenticated_recent_originals"]["raw_verification_completed"], True)
        self.assertIs(original["authenticated_std2_original"]["raw_object_installed"], True)
        self.assertEqual(original["qualified_forward_original"]["original_status"],
                         "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY")
        before = copy.deepcopy((manifest, api, metadata))
        with mock.patch.object(C, "git_blob", side_effect=AssertionError("no original Git acquisition")), \
             mock.patch.object(C, "api_json", side_effect=AssertionError("no original network")), \
             mock.patch.object(C, "bounded_gzip", side_effect=AssertionError("raw gzip remains pending")), \
             mock.patch.object(C, "decode_object", side_effect=AssertionError("raw decode remains pending")), \
             mock.patch.object(C, "copy_original", side_effect=AssertionError("no installation")), \
             mock.patch.object(C, "read_foundation_tar", side_effect=AssertionError("no original archive")), \
             mock.patch.object(C, "run_process", side_effect=AssertionError("no process")):
            receipt = C.authenticate_native33_originals(manifest, api, metadata)
            self.assertEqual(receipt, {
                "schema": "p196-native33-original-authentication-v1",
                "status": "SELECTED_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
                "original_run": {"run_id": 52068797408, "run_attempt": 1,
                    "job_id": 160998588408, "head": "5e47c88bb257f674b3becfb95bb35d7cdc84fb28"},
                "selected_modules": C.NATIVE33_SELECTED_MODULES,
                "complete_original_success_count": 14,
                "complete_original_failure_count": 6, "complete_original_blocked_count": 13,
                "raw_verification_completed": False, "raw_installations": 0,
                "new_compile_count": 0, "proof_replay_count": 0,
                "canonical_acceptance": False, "ledger_adoption": False})
            self.assertEqual((manifest, api, metadata), before)
            changes = (
                "legacy_identity", "legacy_binding", "legacy_count", "earlier_batch", "earlier_row",
                "result_identity", "result_partition_status", "invocation_count", "unfinished",
                "lower_bound", "restored_count", "activation", "canonical", "ledger", "old_replay",
                "auth_identity", "auth_run", "auth_result", "auth_summary", "auth_check_missing",
                "auth_check_false", "auth_globals", "auth_raw_claim", "auth_new_native",
                "dependency_receipt", "past_recent_raw_pending", "past_std2_pending", "shared_root",
                "prior_restoration_identity", "prior_source_pin", "prior_status", "old_original_changed",
                "subject_order", "successful_list", "duplicate_success_auth", "duplicate_locator",
                "missing_rejected", "failed_cost", "failed_returncode", "blocked_invocation",
                "blocked_history", "locator_identity", "locator_run", "locator_auth",
                "publication_identity", "publication_run", "publication_forced", "publication_repeat",
                "publication_installed", "publication_recompile", "publication_promoted",
                "publication_commit", "publication_tree", "publication_parent", "publication_prefix",
                "publication_reference", "post_reference_sha", "post_reference_type",
                "manifest_binding", "locator_binding", "boundary_binding", "readback_binding",
                "peer_binding", "peer_status", "peer_candidate", "peer_counts",
                "retained_counts", "boundary_counts", "boundary_modification",
                "readback_missing", "readback_duplicate", "readback_pin", "readback_commit",
                "readback_path", "readback_base64", "readback_raw_decode",
                "forward_status", "forward_promotion", "forward_raw_contract",
                "success_source", "success_object", "success_cost", "success_axioms",
                "success_stdout", "success_stderr", "compressed_identity", "envelope_identity",
                "selected_source_changed", "selected_transport", "selected_path",
                "selected_toolchain", "selected_qualification", "selected_canonical",
                "selected_ledger", "selected_order")
            for change in changes:
                bm, ba, md = copy.deepcopy((manifest, api, metadata))
                legacy = md["HISTORICAL_NATIVE33_RECENT10_API.json"]
                result = md["RECENT_NATIVE33_RESULT.json"]
                authentication = md["RECENT_NATIVE33_AUTH.json"]
                objects = md["RECENT_NATIVE33_OBJECTS.json"]
                old_restoration = md["RECENT_NATIVE33_RESTORATION.json"]
                retained = md["RECENT_NATIVE33_MANIFEST.json"]
                boundary = md["RECENT_NATIVE33_BOUNDARY.json"]
                reads = md["RECENT_NATIVE33_READBACKS.json"]
                publication = md["RECENT_NATIVE33_PUBLICATION.json"]
                peer = md["RECENT_NATIVE33_CUSTODY_PEER.json"]
                module = next(row["module"] for row in result["subjects"]
                              if row["module"] in C.NATIVE33_SELECTED_MODULES and row["axioms"])
                record = next(r for r in result["subjects"] if r["module"] == module)
                authenticated = next(r for r in authentication["successes"] if r["module"] == module)
                located = next(r for r in objects["objects"] if r["module"] == module)
                selected = next(r for r in ba["original_objects"] if r["module"] == module)
                failed = next(r for r in result["subjects"] if r["status"] == "OFFICIAL_COMPILE_FAILED")
                rejected = next(r for r in authentication["rejected"] if r["module"] == failed["module"])
                blocked = next(r for r in result["subjects"] if r["status"] == "BLOCKED_BY_FAILED_SUBJECT")
                rb = next(r for r in reads["compressed_readbacks"]
                          if r["pin"]["git_blob"] == authenticated["compressed"]["git_blob"])
                if change == "legacy_identity":
                    legacy["status"] = "PROMOTED"
                elif change == "legacy_binding":
                    ba["historical_native33_recent10_api"]["sha256"] = "0"*64
                elif change == "legacy_count":
                    legacy["original_objects"].pop()
                elif change == "earlier_batch":
                    ba["batches"]["native7"]["fixture_changed_history"] = True
                elif change == "earlier_row":
                    next(r for r in ba["original_objects"]
                         if r["module"] == ba["batches"]["native7"]["modules"][0])["qualification"] = "changed"
                elif change == "result_identity":
                    result["schema"] = "invalid"
                elif change == "result_partition_status":
                    result["status"] = "ALL_SUBJECTS_PASSED"
                elif change == "invocation_count":
                    result["native_invocations"] = 33
                elif change == "unfinished":
                    result["started_without_final_process_record"] = [module]
                elif change == "lower_bound":
                    result["native_invocations_count_is_lower_bound"] = True
                elif change == "restored_count":
                    result["restored_original_count"] = 152
                elif change == "activation":
                    result["activation"]["commit"] = "0"*40
                elif change == "canonical":
                    result["canonical_acceptance"] = True
                elif change == "ledger":
                    result["ledger_changed"] = True
                elif change == "old_replay":
                    result["old_proof_replays"] = 1
                elif change == "auth_identity":
                    authentication["status"] = "RAW_ALREADY_INSTALLED"
                elif change == "auth_run":
                    authentication["job_id"] += 1
                elif change == "auth_result":
                    authentication["result"]["sha256"] = "0"*64
                elif change == "auth_summary":
                    authentication["summary"]["failed"] = 1
                elif change == "auth_check_missing":
                    authentication["checks"].pop()
                elif change == "auth_check_false":
                    authentication["checks"][0]["pass"] = False
                elif change == "auth_globals":
                    authentication["original_toolchain"] = None
                elif change == "auth_raw_claim":
                    authentication["raw_gzip_decompressions"] = 1
                elif change == "auth_new_native":
                    authentication["new_compiler_invocations_in_this_authentication"] = 1
                elif change == "dependency_receipt":
                    authentication["original_dependency_authentication"]["subject_history"] = {}
                elif change == "past_recent_raw_pending":
                    result["authenticated_recent_originals"]["raw_verification_completed"] = False
                    authentication["original_dependency_authentication"]["recent"] = copy.deepcopy(result["authenticated_recent_originals"])
                elif change == "past_std2_pending":
                    result["authenticated_std2_original"]["raw_object_installed"] = False
                    authentication["original_dependency_authentication"]["std2"] = copy.deepcopy(result["authenticated_std2_original"])
                elif change == "shared_root":
                    result["shared_import_root"]["original_imports"] = 152
                    authentication["original_dependency_authentication"]["shared_import_root"] = copy.deepcopy(result["shared_import_root"])
                elif change == "prior_restoration_identity":
                    old_restoration["schema"] = "invalid"
                elif change == "prior_source_pin":
                    old_restoration["subjects"][0]["source"]["git_blob"] = "0"*40
                elif change == "prior_status":
                    old_restoration["subjects"][0]["prior_status"] = "PROMOTED"
                elif change == "old_original_changed":
                    old_restoration["original_objects"][0]["qualification"] = "changed"
                elif change == "subject_order":
                    result["subjects"].reverse()
                elif change == "successful_list":
                    result["successful_subjects"].reverse()
                elif change == "duplicate_success_auth":
                    authentication["successes"].append(copy.deepcopy(authenticated))
                elif change == "duplicate_locator":
                    objects["objects"].append(copy.deepcopy(located))
                elif change == "missing_rejected":
                    authentication["rejected"].pop()
                elif change == "failed_cost":
                    rejected["execution"]["elapsed_seconds"] += 1
                elif change == "failed_returncode":
                    failed["execution"]["returncode"] = 0
                    rejected["execution"] = copy.deepcopy(failed["execution"])
                elif change == "blocked_invocation":
                    blocked["execution"] = {"synthetic": True}
                elif change == "blocked_history":
                    next(r for r in authentication["blocked"] if r["module"] == blocked["module"])["fixture_changed_history"] = True
                elif change == "locator_identity":
                    objects["schema"] = "invalid"
                elif change == "locator_run":
                    objects["original_run"]["run_attempt"] = 2
                elif change == "locator_auth":
                    objects["authentication"]["sha256"] = "0"*64
                elif change == "publication_identity":
                    publication["status"] = "PROMOTED"
                elif change == "publication_run":
                    publication["original_run"]["job_id"] += 1
                elif change == "publication_forced":
                    publication["forced"] = True
                elif change == "publication_repeat":
                    publication["ordinary_create_once"] = False
                elif change == "publication_installed":
                    publication["raw_objects_installed"] = 1
                elif change == "publication_recompile":
                    publication["accepted_source_recompilations"] = 1
                elif change == "publication_promoted":
                    publication["canonical_acceptance"] = True
                elif change in ("publication_commit", "publication_tree", "publication_parent"):
                    key = {"publication_commit": "commit", "publication_tree": "tree",
                           "publication_parent": "sole_parent"}[change]
                    publication[key] = "0"*40
                elif change == "publication_prefix":
                    publication["owned_prefix"] = "outside"
                elif change == "publication_reference":
                    publication["reference"] = "outside"
                elif change == "post_reference_sha":
                    publication["post_reference"]["object"]["sha"] = "0"*40
                elif change == "post_reference_type":
                    publication["post_reference"]["object"]["type"] = "blob"
                elif change in ("manifest_binding", "locator_binding", "boundary_binding",
                                "readback_binding", "peer_binding"):
                    key = {"manifest_binding": "manifest", "locator_binding": "object_locators",
                           "boundary_binding": "boundary", "readback_binding": "readbacks",
                           "peer_binding": "independent_root_peer"}[change]
                    publication[key]["sha256"] = "0"*64
                elif change == "peer_status":
                    peer["status"] = "RAW_OBJECTS_INSTALLED"
                elif change == "peer_candidate":
                    peer["candidate"] = "0"*40
                elif change == "peer_counts":
                    peer["checks"]["added"] += 1
                elif change == "retained_counts":
                    retained["counts"]["full_compressed_readbacks"] = 13
                elif change == "boundary_counts":
                    boundary["preserved_owned_leaves"] = 0
                elif change == "boundary_modification":
                    boundary["modifications"] = 1
                elif change == "readback_missing":
                    reads["compressed_readbacks"].pop()
                elif change == "readback_duplicate":
                    reads["compressed_readbacks"].append(copy.deepcopy(rb))
                elif change == "readback_pin":
                    rb["pin"]["sha256"] = "0"*64
                elif change == "readback_commit":
                    rb["commit"] = "0"*40
                elif change == "readback_path":
                    rb["path"] += ".changed"
                elif change == "readback_base64":
                    rb["exact_original_base64"] = False
                elif change == "readback_raw_decode":
                    rb["raw_gzip_decompression"] = True
                elif change in ("forward_status", "forward_promotion", "forward_raw_contract"):
                    key, value = {
                        "forward_status": ("original_status", "OFFICIAL_ACCEPTED"),
                        "forward_promotion": ("canonical_acceptance", True),
                        "forward_raw_contract": ("raw_decode_and_identity_verification", "OPTIONAL")
                    }[change]
                    result["qualified_forward_original"][key] = value
                    authentication["original_dependency_authentication"]["qualified_forward"] = copy.deepcopy(result["qualified_forward_original"])
                elif change == "success_source":
                    authenticated["source"]["sha256"] = "0"*64
                elif change == "success_object":
                    authenticated["raw_object"]["sha256"] = "0"*64
                elif change == "success_cost":
                    authenticated["original_execution"]["elapsed_seconds"] += 1
                elif change == "success_axioms":
                    authenticated["printed_axioms"][0]["axioms"].append("sorryAx")
                elif change == "success_stdout":
                    authenticated["stdout"]["sha256"] = "0"*64
                elif change == "success_stderr":
                    authenticated["stderr"]["sha256"] = "0"*64
                elif change == "compressed_identity":
                    authenticated["compressed"]["sha256"] = "0"*64
                elif change == "envelope_identity":
                    authenticated["envelope"]["sha256"] = "0"*64
                elif change == "selected_source_changed":
                    selected["source_changed"] = not record["source_changed"]
                elif change == "selected_transport":
                    selected["transport"]["pin"]["sha256"] = "0"*64
                elif change == "selected_path":
                    selected["transport"]["retained_path"] += ".changed"
                elif change == "selected_toolchain":
                    selected["original_toolchain"] = None
                elif change == "selected_qualification":
                    selected["qualification"] = "PROMOTED"
                elif change == "selected_canonical":
                    selected["canonical_acceptance"] = True
                elif change == "selected_ledger":
                    selected["ledger_adoption"] = True
                else:
                    ba["batches"]["native33"]["modules"].reverse()
                with self.subTest(native33_originals=change), self.assertRaises(RuntimeError):
                    C.authenticate_native33_originals(bm, ba, md)
            with mock.patch.object(C, "SUBJECTS", C.SUBJECTS + ((C.NATIVE33_SELECTED_MODULES[0], "0"*40),)):
                with self.assertRaises(RuntimeError):
                    C.authenticate_native33_originals(manifest, api, metadata)
        self.assertEqual((manifest, api, metadata), before)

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
