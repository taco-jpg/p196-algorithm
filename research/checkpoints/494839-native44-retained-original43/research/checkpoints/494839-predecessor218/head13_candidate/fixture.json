#!/usr/bin/env python3
"""Synthetic controller tests. No Lean, network, retained payload, or original archive."""
import argparse
import ast
import base64
import copy
from contextlib import ExitStack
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

    def test_10_frozen_metadata_scope(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        self.assertEqual(len(C.validate_scope(manifest)), 57)
        self.assertEqual(len(manifest["subjects"]), 2)
        self.assertEqual(len(manifest["foundation_bundle"]["selected"]), 50)
        self.assertEqual(len(manifest["original_objects"]), 7)
        self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 6)
        self.assertEqual(manifest["selected_official_modules"], [])
        self.assertEqual(tuple(C.SELECTED_OFFICIAL_MODULES), ())
        self.assertNotIn("prior_native103_unknown", manifest)
        prior = {row["module"]: row["prior_status"] for row in manifest["subjects"]}
        self.assertEqual(prior, C.SUBJECT_PRIOR_STATUS)
        self.assertEqual(prior, {"P196.W20ScalarT240.Terminal22Selected16FreshForcedTrees24": "OFFICIAL_COMPILE_FAILED",
                                 "P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover": "BLOCKED_BY_FAILED_SUBJECT"})
        originals = {row["module"]: row for row in manifest["original_objects"]}
        self.assertIn("P196.W20ScalarT240.ActualPrefixForward", originals)
        self.assertEqual(manifest["selected_std2_modules"], [])
        self.assertEqual(manifest["selected_recent_modules"], C.NATIVE33_SELECTED_MODULES)
        self.assertEqual(len(C.NATIVE33_SELECTED_MODULES), 2)
        self.assertEqual(manifest["selected_forward_official_modules"],
                         ["P196.W20ScalarT240.ActualPrefixForward"])
        self.assertEqual(manifest["selected_forward_official_modules"],
                         list(C.SELECTED_FORWARD_OFFICIAL_MODULES))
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
        # Exercise the exact restoration total predicate and progress record, using no archive.
        syntax = ast.parse(Path(C.__file__).read_text())
        restore = next(node for node in syntax.body
                       if isinstance(node, ast.FunctionDef) and node.name == "restore_foundation")
        predicates = [node for node in restore.body if isinstance(node, ast.Expr)
                      and isinstance(node.value, ast.Call)
                      and isinstance(node.value.func, ast.Name) and node.value.func.id == "require"
                      and len(node.value.args) == 2
                      and isinstance(node.value.args[1], ast.Constant)
                      and node.value.args[1].value == "foundation restoration totals"]
        updates = [node for node in restore.body if isinstance(node, ast.Expr)
                   and isinstance(node.value, ast.Call)
                   and isinstance(node.value.func, ast.Attribute)
                   and isinstance(node.value.func.value, ast.Name)
                   and node.value.func.value.id == "progress" and node.value.func.attr == "update"
                   and any(keyword.arg == "selected_objects" for keyword in node.value.keywords)]
        self.assertEqual(len(predicates), 1)
        self.assertEqual(len(updates), 1)
        block = ast.fix_missing_locations(ast.Module(
            body=[copy.deepcopy(predicates[0]), copy.deepcopy(updates[0])], type_ignores=[]))
        exact_block = compile(block, str(Path(C.__file__)) + ":synthetic-restoration-totals", "exec")
        for count, total, accepted in ((50, 321, True), (0, 321, False), (1, 321, False),
                                       (49, 321, False), (51, 321, False), (104, 321, False),
                                       (50, 320, False), (50, 322, False)):
            with self.subTest(selected_count=count, declared_bytes=total):
                progress = {}
                context = {"require": C.require, "progress": progress,
                           "bundle": {"selected": [{} for _ in range(50)], "cache_regular_bytes": 321},
                           "inventory": {"selected_object_files": count, "declared_regular_bytes": total}}
                if accepted:
                    exec(exact_block, context)
                    self.assertEqual(progress, {"status": "EXACT_50_ORIGINALS_RESTORED", "selected_objects": 50})
                else:
                    with self.assertRaisesRegex(RuntimeError, "^foundation restoration totals$"):
                        exec(exact_block, context)
                    self.assertEqual(progress, {})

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
        self.assertEqual(total, 6)
        self.assertEqual(shared_namespace, 6)
        self.assertEqual(manifest["subjects"][0]["axiom_commands"], [])
        actual = manifest["subjects"][-1]
        self.assertEqual(actual["module"], "P196.W20ScalarT240.Terminal22Selected16Forced24Code0Head25Cover")
        self.assertEqual(actual["axiom_commands"], [
            "W20ScalarT240.Terminal22Selected16Forced24Code0Head25.head_counts",
            "W20ScalarT240.Terminal22Selected16Forced24Code0Head25.source_projection_check",
            "W20ScalarT240.Terminal22Selected16Forced24Code0Head25.source_prefix_mem",
            "W20ScalarT240.Terminal22Selected16Forced24Code0Head25.head_step24",
            "W20ScalarT240.Terminal22Selected16Forced24Code0Head25.packed_zero_carry24",
            "W20ScalarT240.Terminal22Selected16Forced24Code0Head25.caps_forced24_code0_head25_cover"])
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

    def test_32_only_two_new_outputs_in_shared_59_module_root(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        restored, selected = set(C.validate_scope(manifest)), set(dict(C.SUBJECTS))
        self.assertEqual(len(restored), 57)
        self.assertEqual(len(selected), 2)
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
        self.assertEqual(receipt["original_imports"], 57)
        self.assertEqual(receipt["new_subject_destinations"], 2)
        self.assertEqual(len(receipt["links"]), 59)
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
        self.assertEqual(receipt["selected_modules"], list(C.SELECTED_OFFICIAL_MODULES))
        self.assertEqual(receipt["historical_originals_authenticated"], 4)
        self.assertEqual(receipt["new_compile_count"], 0)
        self.assertEqual(receipt["proof_replay_count"], 0)
        self.assertIs(receipt["canonical_acceptance"], False)
        self.assertIs(receipt["ledger_changed"], False)
        self.assertEqual(list(C.SELECTED_OFFICIAL_MODULES), [])
        self.assertEqual(receipt["objects"], [])
        self.assertEqual(manifest["prior_official"], basis["prior_official"])
        self.assertEqual({row["module"] for row in authenticated["objects"]},
                         set(C.ALL_REUSED_OFFICIAL_OBJECTS))
        self.assertFalse(set(C.ALL_REUSED_OFFICIAL_OBJECTS).intersection(
            row["module"] for row in manifest["original_objects"]))
        # The historical authenticators above validate all four originals.
        # This selector installs none; detailed source/cost/axiom failures stay in cases 31/33.
        changes = ("basis_pin", "selection_widened", "installed_extra", "installed_duplicate",
                   "history", "receipt_schema", "receipt_status", "receipt_count",
                   "receipt_duplicate", "receipt_unknown_module", "receipt_compile",
                   "receipt_replay", "receipt_canonical", "receipt_ledger")
        for change in changes:
            bad_manifest, bad_basis, bad_authenticated = copy.deepcopy((manifest, basis, authenticated))
            extra = next(iter(C.ALL_REUSED_OFFICIAL_OBJECTS))
            if change == "basis_pin":
                bad_manifest["official_success_authentication_basis"]["sha256"] = "0"*64
            elif change == "selection_widened":
                bad_manifest["selected_official_modules"].append(extra)
            elif change == "installed_extra":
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
            else:
                bad_authenticated["ledger_changed"] = True
            with self.subTest(change=change), self.assertRaises(RuntimeError):
                C.select_official_originals(bad_manifest, bad_basis, bad_authenticated)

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
            self.assertTrue(lines[0].startswith("P196_HEAD25_THIRTEEN_COVER_TWO_RETAINED_BEGIN_BASE64="))
            self.assertTrue(lines[-1].startswith("P196_HEAD25_THIRTEEN_COVER_TWO_RETAINED_END_BASE64="))
            begin = C.strict_json(base64.b64decode(lines[0].split("=", 1)[1], validate=True))
            end = C.strict_json(base64.b64decode(lines[-1].split("=", 1)[1], validate=True))
            header = {"schema": "p196-head25-thirteen-cover-two-retained-text-parts-v1", "kind": kind, "module": self.module,
                      "whole": expected_pin(payload), "parts": count, "part_byte_limit": 262144}
            self.assertEqual(begin, header)
            pieces, pins = [], []
            for index, line in enumerate(lines[1:-1]):
                self.assertTrue(line.startswith("P196_HEAD25_THIRTEEN_COVER_TWO_RETAINED_PART_BASE64="))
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

    def test_36_native33_selected_two_complete_history(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        api_raw = (HERE / "RECENT_ORIGINALS_API.json").read_bytes()
        C.verify_bytes(api_raw, C.RECENT_API_PIN, "fixture current2 original API")
        api = C.strict_json(api_raw)
        metadata = {}
        for filename, expected in api["metadata_bindings"].items():
            raw = (HERE / filename).read_bytes()
            C.verify_bytes(raw, expected, "fixture complete Native33 metadata " + filename)
            metadata[filename] = C.strict_json(raw)
        self.assertEqual(len(metadata), 10)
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
        self.assertEqual(len(C.NATIVE33_SELECTED_MODULES), 2)
        self.assertTrue(set(C.NATIVE33_SELECTED_MODULES).isdisjoint(dict(C.SUBJECTS)))
        old_rows = previous["original_objects"] + previous["foundation_bundle"]["selected"]
        current_rows = {r["module"]: r for r in
                        manifest["original_objects"] + manifest["foundation_bundle"]["selected"]}
        old_by_module = {row["module"]: row for row in old_rows}
        selected_prior = {module: row for module, row in current_rows.items()
                          if module not in C.NATIVE33_SELECTED_MODULES}
        self.assertEqual(len(old_rows), 153)
        self.assertEqual(len(current_rows), 57)
        self.assertEqual(len(selected_prior), 55)
        self.assertTrue(all(old_by_module.get(module) ==
                            (C.HISTORICAL_FORWARD_ROW if module ==
                             "P196.W20ScalarT240.ActualPrefixForward" else row)
                            for module, row in selected_prior.items()))
        self.assertEqual(len(readbacks["compressed_readbacks"]), 14)
        self.assertTrue(all(r["exact_original_base64"] is True and
                            r["raw_gzip_decompression"] is False
                            for r in readbacks["compressed_readbacks"]))
        # Prior installations are historical facts; the current reuse gate remains pending.
        self.assertIs(original["authenticated_recent_originals"]["raw_verification_completed"], True)
        self.assertIs(original["authenticated_std2_original"]["raw_object_installed"], True)
        self.assertEqual(original["qualified_forward_original"]["original_status"],
                         "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY")
        history_raw = (HERE / "SUBJECT_HISTORY.json").read_bytes()
        C.verify_bytes(history_raw, C.SUBJECT_HISTORY_PIN, "fixture repaired Data and blocked Cover history")
        history = C.strict_json(history_raw)
        self.assertEqual(manifest["subject_history"], history)
        prior_head13 = {}
        expected_prior_files = {
            "PRIOR_HEAD13_RESULT.json", "PRIOR_HEAD13_AUTHENTICATION.json",
            "PRIOR_HEAD13_DIAGNOSTICS.json", "PRIOR_HEAD13_CUSTODY_HANDOFF.json",
            "PRIOR_HEAD13_PUBLICATION.json"}
        self.assertEqual(set(C.PRIOR_HEAD13_METADATA_PINS), expected_prior_files)
        self.assertEqual(manifest["prior_head13_verification"]["metadata_bindings"],
                         C.PRIOR_HEAD13_METADATA_PINS)
        self.assertEqual(history["prior_head13_metadata_bindings"], C.PRIOR_HEAD13_METADATA_PINS)
        for filename, expected in C.PRIOR_HEAD13_METADATA_PINS.items():
            raw = (HERE / filename).read_bytes()
            C.verify_bytes(raw, expected, "fixture prior Head13 metadata " + filename)
            prior_head13[filename] = C.strict_json(raw)
        before_prior_head13 = copy.deepcopy(prior_head13)
        before_history = copy.deepcopy(history)
        before = copy.deepcopy((manifest, api, metadata))
        with mock.patch.object(C, "git_blob", side_effect=AssertionError("no original Git acquisition")), \
             mock.patch.object(C, "api_json", side_effect=AssertionError("no original network")), \
             mock.patch.object(C, "bounded_gzip", side_effect=AssertionError("raw gzip remains pending")), \
             mock.patch.object(C, "decode_object", side_effect=AssertionError("raw decode remains pending")), \
             mock.patch.object(C, "copy_original", side_effect=AssertionError("no installation")), \
             mock.patch.object(C, "read_foundation_tar", side_effect=AssertionError("no original archive")), \
             mock.patch.object(C, "run_process", side_effect=AssertionError("no process")), \
             mock.patch.object(C, "git_read", side_effect=AssertionError("no Git read")), \
             mock.patch.object(C, "download_toolchain", side_effect=AssertionError("no toolchain")), \
             mock.patch.object(C.urllib.request, "urlopen", side_effect=AssertionError("no network")), \
             mock.patch.object(C.subprocess, "Popen", side_effect=AssertionError("no process launch")):
            receipt = C.authenticate_head13_native33_originals(manifest, api, metadata)["native33_originals"]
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
            recent = C.authenticate_head13_native33_originals(manifest, api, metadata)
            self.assertEqual(recent["schema"], "p196-code1-head-core-recent-original-authentication-v1")
            self.assertEqual(recent["status"], "EXACT_2_ORIGINALS_AUTHENTICATED_RAW_VERIFICATION_PENDING")
            self.assertEqual(recent["selected_modules"], C.NATIVE33_SELECTED_MODULES)
            self.assertEqual(recent["batch_counts"], {"native33": 2})
            self.assertEqual(recent["native33_originals"], receipt)
            self.assertEqual(len(recent["objects"]), 2)
            self.assertEqual([row["module"] for row in recent["objects"]], C.NATIVE33_SELECTED_MODULES)
            self.assertTrue(all(row["batch"] == "native33" and
                                row["raw_verification_completed"] is False and
                                row["new_compile"] is False and row["proof_replay"] is False
                                for row in recent["objects"]))
            self.assertIs(recent["raw_verification_completed"], False)
            self.assertIs(recent["canonical_acceptance"], False)
            self.assertIs(recent["ledger_changed"], False)
            self.assertEqual(recent["new_compile_count"], 0)
            self.assertEqual(recent["proof_replay_count"], 0)
            added_modules = ["P196.W20ScalarT240.ActualPrefixGuardedForward",
                             "P196.W20ScalarT240.PrefixTreeMembership"]
            view = recent["head13_current_import_view"]
            self.assertEqual(view, {
                "schema": "p196-head13-native33-authentication-projection-v1",
                "status": "CURRENT57_BOUND_TO_EXACT_HISTORICAL55_AUTHENTICATION_VIEW",
                "current_original_count": 57, "historical_view_count": 55,
                "added_legacy_modules": added_modules,
                "added_legacy_rows": [r for r in manifest["original_objects"]
                                      if r["module"] in added_modules],
                "historical_forward_row": C.HISTORICAL_FORWARD_ROW,
                "current_official_forward_row": current_rows["P196.W20ScalarT240.ActualPrefixForward"],
                "current_manifest_unchanged": True, "projection_for_authentication_only": True,
                "projected_rows_installed": False,
                "official_forward_authentication": "REQUIRED_SEPARATELY_BEFORE_ANY_RESTORATION",
                "raw_verification_completed": False,
                "canonical_acceptance": False, "ledger_adoption": False})
            self.assertEqual((manifest, api, metadata), before)
            projection_changes = (
                "current_count", "foundation_count", "duplicate_current", "historical_count",
                "duplicate_historical", "missing_added_guarded", "missing_added_membership",
                "added_guarded_row", "added_membership_row", "historical_added_row",
                "official_selection", "official_count", "official_row",
                "official_qualification", "historical_forward", "official_source", "official_raw")
            for change in projection_changes:
                bm, ba, md = copy.deepcopy((manifest, api, metadata))
                forward_module = "P196.W20ScalarT240.ActualPrefixForward"
                current_forward = next(r for r in bm["original_objects"] if r["module"] == forward_module)
                prior_rows = md["RECENT_NATIVE33_RESTORATION.json"]["original_objects"] + \
                             md["RECENT_NATIVE33_RESTORATION.json"]["foundation_bundle"]["selected"]
                if change == "current_count":
                    bm["original_objects"].append({"module": "P196.Synthetic.Extra"})
                elif change == "foundation_count":
                    bm["foundation_bundle"]["selected"].pop()
                elif change == "duplicate_current":
                    bm["original_objects"][-1] = copy.deepcopy(bm["original_objects"][0])
                elif change == "historical_count":
                    md["RECENT_NATIVE33_RESTORATION.json"]["original_objects"].pop()
                elif change == "duplicate_historical":
                    old = md["RECENT_NATIVE33_RESTORATION.json"]["original_objects"]
                    old[-1] = copy.deepcopy(old[0])
                elif change in ("missing_added_guarded", "missing_added_membership"):
                    module = added_modules[0 if change == "missing_added_guarded" else 1]
                    next(r for r in bm["original_objects"] if r["module"] == module)["module"] = \
                        "P196.Synthetic.UnapprovedReplacement"
                elif change in ("added_guarded_row", "added_membership_row"):
                    module = added_modules[0 if change == "added_guarded_row" else 1]
                    next(r for r in bm["original_objects"] if r["module"] == module)["qualification"] = "PROMOTED"
                elif change == "historical_added_row":
                    next(r for r in prior_rows if r["module"] == added_modules[0])["qualification"] = "PROMOTED"
                elif change == "official_selection":
                    bm["selected_forward_official_modules"] = []
                elif change == "official_count":
                    bm["forward_official_originals"].append(copy.deepcopy(bm["forward_official_originals"][0]))
                elif change == "official_row":
                    bm["forward_official_originals"][0]["qualification"] = "PROMOTED"
                elif change == "official_qualification":
                    current_forward["qualification"] = "ORIGINAL_QUALIFIED_PASS"
                    bm["forward_official_originals"] = [copy.deepcopy(current_forward)]
                elif change == "historical_forward":
                    next(r for r in prior_rows if r["module"] == forward_module)["qualification"] = "PROMOTED"
                elif change == "official_source":
                    current_forward["source"]["sha256"] = "0"*64
                    bm["forward_official_originals"] = [copy.deepcopy(current_forward)]
                else:
                    current_forward["object"]["sha256"] = "0"*64
                    bm["forward_official_originals"] = [copy.deepcopy(current_forward)]
                with self.subTest(head13_historical_projection=change), self.assertRaises(RuntimeError):
                    C.authenticate_head13_native33_originals(bm, ba, md)
            wrapper_changes = ("schema", "status", "api_selection", "manifest_selection",
                               "metadata_missing", "metadata_extra", "batch_extra", "manifest_history",
                               "recent_rows", "duplicate_row", "current_row")
            for change in wrapper_changes:
                bm, ba, md = copy.deepcopy((manifest, api, metadata))
                if change == "schema":
                    ba["schema"] = "invalid"
                elif change == "status":
                    ba["status"] = "RAW_ALREADY_INSTALLED"
                elif change == "api_selection":
                    ba["selected_modules"].reverse()
                elif change == "manifest_selection":
                    bm["selected_recent_modules"].reverse()
                elif change == "metadata_missing":
                    md.pop("RECENT_NATIVE33_RESULT.json")
                elif change == "metadata_extra":
                    md["UNEXPECTED.json"] = {}
                elif change == "batch_extra":
                    ba["batches"]["unexpected"] = {}
                elif change == "manifest_history":
                    bm["prior_recent_verifications"]["native33"]["original_result"]["sha256"] = "0"*64
                elif change == "recent_rows":
                    bm["recent_originals"].reverse()
                elif change == "duplicate_row":
                    ba["original_objects"][-1] = copy.deepcopy(ba["original_objects"][0])
                    bm["recent_originals"] = copy.deepcopy(ba["original_objects"])
                else:
                    next(row for row in bm["original_objects"]
                         if row["module"] == C.NATIVE33_SELECTED_MODULES[0])["qualification"] = "changed"
                with self.subTest(current_two_originals=change), self.assertRaises(RuntimeError):
                    C.authenticate_head13_native33_originals(bm, ba, md)
            prior_rows = C.authenticate_prior_head13_attempt(manifest, history, prior_head13)
            self.assertEqual(prior_rows, prior_head13["PRIOR_HEAD13_RESULT.json"]["subjects"])
            self.assertEqual(prior_rows, history["original_head13_subject_records"])
            self.assertEqual([row["status"] for row in prior_rows],
                             ["OFFICIAL_COMPILE_FAILED", "BLOCKED_BY_FAILED_SUBJECT"])
            self.assertEqual(prior_rows[0]["execution"]["returncode"], 1)
            self.assertIsNone(prior_rows[0]["execution"]["termination"])
            self.assertNotIn("object", prior_rows[0])
            self.assertNotIn("execution", prior_rows[1])
            self.assertNotIn("object", prior_rows[1])
            self.assertEqual(prior_head13, before_prior_head13)
            history_receipt = C.authenticate_subject_history(manifest, history, original, prior_head13)
            self.assertEqual(history_receipt, {
                "schema": "p196-head25-thirteen-cover-two-subject-history-authentication-v2",
                "status": "EXACT_ONE_OBSERVED_FAILURE_REPAIR_AND_ONE_BLOCKED_FIRST_INVOCATION",
                "prior_histories": history["subjects"],
                "original_native33_result": history["original_native33_result"],
                "original_head13_metadata": C.PRIOR_HEAD13_METADATA_PINS,
                "original_head13_run": history["original_head13_run"],
                "original_head13_subject_records": prior_rows,
                "planned_current_source_first_invocations": 1,
                "planned_observed_failure_repair_invocations": 1,
                "planned_qualification_gap_reverifications": 0,
                "raw_objects_adopted_from_native195": 0,
                "accepted_original_recompiles": 0, "canonical_acceptance": False})
            history_changes = (
                "schema", "status", "manifest_history", "first_count", "repair_count", "gap_count",
                "recompile_count", "canonical", "ledger", "native195_adopted", "disjoint_required",
                "history_count", "history_module", "original_pin", "original_schema", "original_count",
                "duplicate_prior", "prior_contains_subject", "current_original_contains_subject",
                "current_source", "previous_source", "prior_status", "verification_kind",
                "preparation_kind", "source_changed", "observed", "claimed_failure",
                "new_invoked", "recompile", "source_peer")
            for change in history_changes:
                bm, bh, bo = copy.deepcopy((manifest, history, original))
                saved = bh["subjects"][0]
                if change == "schema":
                    bh["schema"] = "invalid"
                elif change == "status":
                    bh["status"] = "OBSERVED_FAILURE_REPAIR"
                elif change == "manifest_history":
                    bm["subject_history"]["fixture_changed_history"] = True
                elif change in ("first_count", "repair_count", "gap_count", "recompile_count"):
                    key = {"first_count": "current_source_first_invocations",
                           "repair_count": "observed_failure_repair_invocations",
                           "gap_count": "qualification_gap_reverifications",
                           "recompile_count": "accepted_original_recompiles"}[change]
                    bh["counts"][key] += 1
                elif change == "canonical":
                    bh["canonical_acceptance"] = True
                elif change == "ledger":
                    bh["ledger_adoption"] = True
                elif change == "native195_adopted":
                    bh["native195_raw_objects_adopted"] = 1
                elif change == "disjoint_required":
                    bh["prior_subjects_must_be_disjoint"] = False
                elif change == "history_count":
                    bh["subjects"].append(copy.deepcopy(saved))
                elif change == "history_module":
                    saved["module"] = "P196.Synthetic.Unexpected"
                elif change == "original_pin":
                    bh["original_native33_result"]["sha256"] = "0"*64
                elif change == "original_schema":
                    bo["schema"] = "invalid"
                elif change == "original_count":
                    bo["subjects"].pop()
                elif change == "duplicate_prior":
                    bo["subjects"][-1] = copy.deepcopy(bo["subjects"][0])
                elif change == "prior_contains_subject":
                    bo["subjects"][0]["module"] = saved["module"]
                elif change == "current_original_contains_subject":
                    bm["original_objects"].append({"module": saved["module"]})
                elif change == "current_source":
                    saved["current_source"]["sha256"] = "0"*64
                elif change == "previous_source":
                    saved["previous_source"]["sha256"] = "0"*64
                elif change == "prior_status":
                    saved["prior_status"] = "UNKNOWN"
                elif change == "verification_kind":
                    saved["verification_kind"] = "OBSERVED_FAILURE_REPAIR"
                elif change == "preparation_kind":
                    saved["preparation_kind"] = "PROOF_CHANGED"
                elif change in ("source_changed", "observed", "claimed_failure", "new_invoked", "recompile"):
                    key = {"source_changed": "source_changed",
                           "observed": "original_subject_invocation_observed",
                           "claimed_failure": "original_failure_claimed",
                           "new_invoked": "new_source_invoked",
                           "recompile": "successful_original_recompile"}[change]
                    saved[key] = not saved[key]
                else:
                    saved["source_peer"]["sha256"] = "0"*64
                if change != "manifest_history":
                    bm["subject_history"] = copy.deepcopy(bh)
                with self.subTest(repaired_subject_history=change), self.assertRaises(RuntimeError):
                    C.authenticate_subject_history(bm, bh, bo, prior_head13)
            self.assertEqual(history, before_history)
            prior_changes = (
                "manifest_schema", "manifest_status", "manifest_binding", "history_binding",
                "metadata_missing", "metadata_extra", "run_identity", "old_attempt",
                "unfinished_process", "lower_bound", "old_success", "old_replay",
                "old_history_schema", "old_history_count", "old_history_rows", "outcome_rows",
                "auth_schema", "auth_failure", "auth_count", "auth_result", "auth_success",
                "auth_ledger", "failed_returncode", "failed_object", "blocked_execution",
                "blocked_dependency", "diagnostic_schema", "diagnostic_bytes", "diagnostic_cost",
                "diagnostic_acceptance", "custody_schema", "custody_parent", "custody_result",
                "publication_schema", "publication_status", "publication_ref",
                "publication_commit", "publication_tree", "publication_canonical")
            for change in prior_changes:
                bm, bh, pm = copy.deepcopy((manifest, history, prior_head13))
                prior = bm["prior_head13_verification"]
                old = pm["PRIOR_HEAD13_RESULT.json"]
                pa = pm["PRIOR_HEAD13_AUTHENTICATION.json"]
                pd = pm["PRIOR_HEAD13_DIAGNOSTICS.json"]
                pc = pm["PRIOR_HEAD13_CUSTODY_HANDOFF.json"]
                pp = pm["PRIOR_HEAD13_PUBLICATION.json"]
                if change == "manifest_schema":
                    prior["schema"] = "invalid"
                elif change == "manifest_status":
                    prior["status"] = "ORIGINAL_SUCCESS"
                elif change == "manifest_binding":
                    prior["metadata_bindings"]["PRIOR_HEAD13_RESULT.json"]["sha256"] = "0"*64
                elif change == "history_binding":
                    bh["prior_head13_metadata_bindings"]["PRIOR_HEAD13_RESULT.json"]["sha256"] = "0"*64
                elif change == "metadata_missing":
                    pm.pop("PRIOR_HEAD13_DIAGNOSTICS.json")
                elif change == "metadata_extra":
                    pm["UNEXPECTED.json"] = {}
                elif change == "run_identity":
                    prior["original_run"]["job_id"] += 1
                elif change == "old_attempt":
                    old["activation"]["run_attempt"] += 1
                elif change == "unfinished_process":
                    old["started_without_final_process_record"] = ["P196.Synthetic.Unfinished"]
                elif change == "lower_bound":
                    old["native_invocations_count_is_lower_bound"] = True
                elif change == "old_success":
                    old["successful_subjects"] = ["P196.Synthetic.NotAccepted"]
                elif change == "old_replay":
                    old["old_proof_replays"] = 1
                elif change == "old_history_schema":
                    prior["original_subject_history"]["schema"] = "invalid"
                elif change == "old_history_count":
                    prior["original_subject_history"]["counts"]["current_source_first_invocations"] = 1
                elif change == "old_history_rows":
                    old["subject_history_authentication"]["prior_histories"] = []
                elif change == "outcome_rows":
                    bh["original_head13_subject_records"].reverse()
                elif change == "auth_schema":
                    pa["schema"] = "invalid"
                elif change == "auth_failure":
                    pa["failed"] = ["synthetic failure"]
                elif change == "auth_count":
                    pa["counts"]["source_invocations"] = 2
                elif change == "auth_result":
                    pa["inputs"]["original_result"]["sha256"] = "0"*64
                elif change == "auth_success":
                    pa["new_original_objects"] = [{"module": "P196.Synthetic.NotAccepted"}]
                elif change == "auth_ledger":
                    pa["ledger_adoption"] = True
                elif change == "failed_returncode":
                    old["subjects"][0]["execution"]["returncode"] = 0
                elif change == "failed_object":
                    old["subjects"][0]["object"] = C.pin_bytes(b"synthetic rejected object")
                elif change == "blocked_execution":
                    old["subjects"][1]["execution"] = {"returncode": 0}
                elif change == "blocked_dependency":
                    old["subjects"][1]["unmet_dependencies"] = []
                elif change == "diagnostic_schema":
                    pd["schema"] = "invalid"
                elif change == "diagnostic_bytes":
                    pd["diagnostic"] += "synthetic corruption\n"
                elif change == "diagnostic_cost":
                    pd["execution"]["elapsed_seconds"] += 1
                elif change == "diagnostic_acceptance":
                    pd["accepted_new_sources"] = 1
                elif change == "custody_schema":
                    pc["schema"] = "invalid"
                elif change == "custody_parent":
                    pc["sole_parent"] = "0"*40
                elif change == "custody_result":
                    pc["original_result"]["sha256"] = "0"*64
                elif change == "publication_schema":
                    pp["schema"] = "invalid"
                elif change == "publication_status":
                    pp["status"] = "UNOBSERVED"
                elif change == "publication_ref":
                    pp["actual_ref"]["ref"] = "refs/heads/synthetic-wrong"
                elif change == "publication_commit":
                    pp["actual_ref"]["object"]["sha"] = "0"*40
                elif change == "publication_tree":
                    pp["tree"] = "0"*40
                else:
                    pp["canonical_acceptance"] = True
                if change in ("failed_returncode", "failed_object", "blocked_execution", "blocked_dependency"):
                    # Keep shared outcome copies synchronized so the semantic status gate is exercised.
                    rows = old["subjects"]
                    prior["original_subject_records"] = copy.deepcopy(rows)
                    bh["original_head13_subject_records"] = copy.deepcopy(rows)
                    pa["failed_subjects"] = copy.deepcopy(rows[:1])
                    pa["blocked_subjects"] = copy.deepcopy(rows[1:])
                    pd["execution"] = copy.deepcopy(rows[0]["execution"])
                    pd["stdout"] = copy.deepcopy(rows[0]["execution"]["stdout"])
                    pd["stderr"] = copy.deepcopy(rows[0]["execution"]["stderr"])
                    pd["blocked"] = copy.deepcopy(rows[1:])
                bm["subject_history"] = copy.deepcopy(bh)
                with self.subTest(prior_head13=change), self.assertRaises(RuntimeError):
                    C.authenticate_prior_head13_attempt(bm, bh, pm)
                with self.subTest(prior_head13_via_history=change), self.assertRaises(RuntimeError):
                    C.authenticate_subject_history(bm, bh, original, pm)
            self.assertEqual(prior_head13, before_prior_head13)
            changes = (
                "legacy_identity", "legacy_binding", "legacy_count", "extra_current_original", "selected_prior_changed",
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
                elif change == "extra_current_original":
                    bm["original_objects"].append({"module": "P196.Synthetic.Unexpected"})
                elif change == "selected_prior_changed":
                    prior_module = sorted(selected_prior)[0]
                    next(r for r in bm["original_objects"] + bm["foundation_bundle"]["selected"]
                         if r["module"] == prior_module)["fixture_changed_history"] = True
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
                    prior_module = sorted(selected_prior)[0]
                    next(r for r in old_restoration["original_objects"] + old_restoration["foundation_bundle"]["selected"]
                         if r["module"] == prior_module)["fixture_changed_history"] = True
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
                    C.authenticate_head13_native33_originals(bm, ba, md)
            with mock.patch.object(C, "SUBJECTS", C.SUBJECTS + ((C.NATIVE33_SELECTED_MODULES[0], "0"*40),)):
                with self.assertRaises(RuntimeError):
                    C.authenticate_head13_native33_originals(manifest, api, metadata)
                with self.assertRaises(RuntimeError):
                    C.authenticate_head13_native33_originals(manifest, api, metadata)
        self.assertEqual((manifest, api, metadata), before)
        self.assertEqual(history, before_history)
        self.assertEqual(prior_head13, before_prior_head13)

    def test_37_forward_official_same_object_metadata_only(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        pins = {
            "FORWARD_OFFICIAL_ORIGINALS_API.json": C.FORWARD_OFFICIAL_API_PIN,
            "FORWARD_PROVENANCE_BINDING.json": C.FORWARD_PROVENANCE_BINDING,
            "FORWARD_PROVENANCE_REVIEW.json": C.FORWARD_PROVENANCE_REVIEW,
            **C.FORWARD_OFFICIAL_METADATA_BINDINGS,
        }
        self.assertEqual(len(pins), 8)
        self.assertEqual(len(C.FORWARD_OFFICIAL_METADATA_BINDINGS), 5)
        raw_docs, docs = {}, {}
        for filename, pin in pins.items():
            self.assertEqual(Path(filename).name, filename)
            raw = (HERE / filename).read_bytes()
            C.verify_bytes(raw, pin, "fixture exact official Forward metadata " + filename)
            raw_docs[filename] = raw
            docs[filename] = C.strict_json(raw)
        api_name = "FORWARD_OFFICIAL_ORIGINALS_API.json"
        api = docs[api_name]
        batch = api["batches"]["forward_official"]
        result_name = batch["result_file"]
        auth_name = batch["authentication_file"]
        objects_name = batch["object_inventory_file"]
        publication_name = batch["publication_file"]
        forward_module = "P196.W20ScalarT240.ActualPrefixForward"
        self.assertEqual(list(C.SELECTED_FORWARD_OFFICIAL_MODULES), [forward_module])
        self.assertEqual(api["counts"], {
            "batches": 1, "historical_subjects": 1, "selected_subjects": 1,
            "metadata_files": 5, "historical_axiom_reports": 3, "selected_axiom_reports": 3})
        self.assertEqual(api["historical_original_row"], C.HISTORICAL_FORWARD_ROW)
        self.assertEqual(api["historical_qualified_forward_original"],
                         manifest["qualified_forward_original"])
        self.assertEqual(docs[auth_name]["checks"], {"total": 576, "passed": 576, "failed": 0})
        self.assertEqual(docs[result_name]["historical_object_comparison"]["status"], "MATCH")
        self.assertEqual(docs[result_name]["historical_object_comparison"]["historical_raw_object"],
                         docs[result_name]["historical_object_comparison"]["new_official_raw_object"])
        before = copy.deepcopy((manifest, docs))
        original_bytes = dict(raw_docs)
        calls = []

        def invoke(current_manifest, current_docs, label, semantic_only=False, overlap=False,
                   corrupt_file=None):
            # The real pin verifier is used for the positive case and byte-corruption case.
            # Semantic negatives separately mock only that already-checked byte gate.
            gate = self.root / ("forward-gate-" + label)
            output = self.root / ("forward-output-" + label)
            gate.mkdir()
            output.mkdir()
            payloads = {}
            for filename in pins:
                payload = (json.dumps(current_docs[filename], sort_keys=True) + "\n").encode() \
                    if semantic_only else raw_docs[filename]
                if filename == corrupt_file:
                    payload += b" "
                payloads[filename] = payload
                (gate / filename).write_bytes(payload)

            def semantic_pin_gate(data, expected, identity):
                self.assertIsInstance(data, bytes)
                self.assertIn(expected, list(pins.values()))
                self.assertIsInstance(identity, str)
                calls.append((label, identity, expected))
            with ExitStack() as local:
                if semantic_only:
                    local.enter_context(mock.patch.object(C, "verify_bytes", side_effect=semantic_pin_gate))
                if overlap:
                    local.enter_context(mock.patch.object(
                        C, "SUBJECTS", tuple(C.SUBJECTS) + ((forward_module, "0"*40),)))
                value = C.authenticate_forward_official_originals(current_manifest, gate, output)
            self.assertEqual({name: (gate / name).read_bytes() for name in pins}, payloads)
            return value, output, payloads

        with ExitStack() as denied:
            for helper in ("git_blob", "api_json", "bounded_gzip", "decode_object",
                           "copy_original", "read_foundation_tar", "run_process", "download_toolchain"):
                denied.enter_context(mock.patch.object(
                    C, helper, side_effect=AssertionError("metadata fixture forbids " + helper)))
            denied.enter_context(mock.patch.object(
                C.urllib.request, "urlopen", side_effect=AssertionError("no real network")))
            denied.enter_context(mock.patch.object(
                C.subprocess, "Popen", side_effect=AssertionError("no subprocess")))
            receipt, output, payloads = invoke(manifest, docs, "positive")
            selected = api["original_objects"][0]
            expected = {
                "schema": "p196-head25-thirteen-cover-forward-official-authentication-v1",
                "status": "EXACT_ONE_OFFICIAL_FORWARD_METADATA_ROW_AUTHENTICATED_RAW_VERIFICATION_PENDING",
                "api": C.FORWARD_OFFICIAL_API_PIN,
                "metadata_bindings": C.FORWARD_OFFICIAL_METADATA_BINDINGS,
                "objects": [{
                    "module": forward_module, "source": selected["source"], "object": selected["object"],
                    "transport": selected["transport"], "original_execution": selected["original_execution"],
                    "printed_axioms": selected["printed_axioms"], "batch": "forward_official",
                    "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL"}],
                "historical_batch_subjects": 1, "selected_originals": 1,
                "new_compile_count": 0, "old_proof_replays": 0,
                "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
                "canonical_acceptance": False, "ledger_adoption": False}
            self.assertEqual(receipt, expected)
            self.assertEqual(C.strict_json(
                (output / "FORWARD_OFFICIAL_ORIGINAL_AUTHENTICATION.json").read_bytes()), expected)
            retained = output / "forward-official-original-metadata"
            self.assertEqual(sorted(p.name for p in retained.iterdir()), sorted(pins))
            self.assertEqual({name: (retained / name).read_bytes() for name in pins}, payloads)
            self.assertEqual(sorted(p.name for p in output.iterdir()), [
                "FORWARD_OFFICIAL_ORIGINAL_AUTHENTICATION.json", "forward-official-original-metadata"])
            self.assertEqual((manifest, docs), before)
            self.assertEqual(raw_docs, original_bytes)
            # A second baseline checks that the semantic-gate mock alone changes no outcome.
            semantic_receipt, _, _ = invoke(copy.deepcopy(manifest), copy.deepcopy(docs),
                                           "semantic-baseline", semantic_only=True)
            self.assertEqual(semantic_receipt, expected)
            self.assertEqual(len([x for x in calls if x[0] == "semantic-baseline"]), 8)
            with self.assertRaises(RuntimeError):
                invoke(manifest, docs, "raw-pin-corruption", corrupt_file=auth_name)
            with self.assertRaises(RuntimeError):
                invoke(manifest, docs, "subject-overlap", overlap=True)
            variants = (
                "manifest_api", "manifest_bindings", "manifest_selection", "api_schema", "api_status",
                "api_count", "api_raw_claim", "api_compile", "api_replay", "api_payload", "api_canonical",
                "api_ledger", "api_selection", "api_metadata", "api_batch_set", "api_contract",
                "manifest_rows", "manifest_history", "historical_row", "historical_qualification",
                "duplicate_original", "current_row", "binding_historical", "binding_current",
                "binding_identity", "binding_rewrite", "binding_adoption", "review_status",
                "review_candidate", "review_source", "review_raw", "review_compressed",
                "review_failed", "review_rewrite", "batch_modules", "batch_run", "result_schema",
                "result_scope", "result_activation", "result_native", "result_replay",
                "result_acquisition", "toolchain", "auth_identity", "locator_identity", "locator_pin",
                "success_set", "auth_status", "auth_checks", "auth_qualification",
                "auth_historical", "comparison_status", "comparison_object", "comparison_adoption",
                "axiom_count", "duplicate_locator", "process_returncode", "process_limit",
                "process_cost", "process_thread", "process_module", "forbidden_axiom",
                "duplicate_axiom", "authentication_raw", "authentication_stdout",
                "locator_compressed", "locator_promotion", "selected_transport",
                "publication_commit", "publication_reference", "publication_tree", "publication_parent",
                "publication_post_ref", "publication_status")
            self.assertEqual(len(variants), 74)
            for name in variants:
                bm, bd = copy.deepcopy((manifest, docs))
                ba = bd[api_name]
                bb = ba["batches"]["forward_official"]
                br = bd[result_name]
                bh = bd[auth_name]
                bl = bd[objects_name]
                bp = bd[publication_name]
                binding = bd["FORWARD_PROVENANCE_BINDING.json"]
                review = bd["FORWARD_PROVENANCE_REVIEW.json"]
                subject = br["subjects"][0]
                auth_subject = bh["subject"]
                located = bl["objects"][0]
                if name == "manifest_api":
                    bm["forward_official_originals_api"]["sha256"] = "0"*64
                elif name == "manifest_bindings":
                    bm["forward_official_metadata_bindings"].pop(auth_name)
                elif name == "manifest_selection":
                    bm["selected_forward_official_modules"] = []
                elif name == "api_schema":
                    ba["schema"] = "synthetic-invalid"
                elif name == "api_status":
                    ba["status"] = "RAW_ALREADY_INSTALLED"
                elif name == "api_count":
                    ba["counts"]["selected_subjects"] = 2
                elif name == "api_raw_claim":
                    ba["raw_verification_completed"] = True
                elif name in ("api_compile", "api_replay", "api_payload"):
                    key = {"api_compile": "new_source_compiles", "api_replay": "old_proof_replays",
                           "api_payload": "original_payload_actions"}[name]
                    ba[key] = 1
                elif name in ("api_canonical", "api_ledger"):
                    ba["canonical_acceptance" if name == "api_canonical" else "ledger_adoption"] = True
                elif name == "api_selection":
                    ba["selected_modules"] = []
                elif name == "api_metadata":
                    ba["metadata_bindings"].pop(auth_name)
                elif name == "api_batch_set":
                    ba["batches"]["unexpected"] = copy.deepcopy(bb)
                elif name == "api_contract":
                    ba["batch_contracts"]["forward_official"]["subject_count"] = 2
                elif name == "manifest_rows":
                    bm["forward_official_originals"] = []
                elif name == "manifest_history":
                    bm["prior_forward_official_verifications"] = {}
                elif name == "historical_row":
                    ba["historical_original_row"]["qualification"] = "PROMOTED"
                elif name == "historical_qualification":
                    ba["historical_qualified_forward_original"]["original_status"] = "PROMOTED"
                elif name == "duplicate_original":
                    ba["original_objects"].append(copy.deepcopy(ba["original_objects"][0]))
                    bm["forward_official_originals"] = copy.deepcopy(ba["original_objects"])
                elif name == "current_row":
                    next(r for r in bm["original_objects"] if r["module"] == forward_module)["qualification"] = "PROMOTED"
                elif name == "binding_historical":
                    binding["historical_original_row"]["qualification"] = "PROMOTED"
                elif name == "binding_current":
                    binding["current_official_original_row"]["qualification"] = "PROMOTED"
                elif name == "binding_identity":
                    binding["evidence"]["source_and_raw_identity_equal"] = False
                elif name == "binding_rewrite":
                    binding["binding_rules"]["historical_records_rewritten"] = True
                elif name == "binding_adoption":
                    binding["binding_rules"]["automatic_global_adoption"] = True
                elif name == "review_status":
                    review["status"] = "UNREVIEWED"
                elif name == "review_candidate":
                    review["candidate"] = "0"*40
                elif name in ("review_source", "review_raw", "review_compressed"):
                    key = {"review_source": "exact_source", "review_raw": "exact_raw",
                           "review_compressed": "exact_compressed"}[name]
                    review[key]["sha256"] = "0"*64
                elif name == "review_failed":
                    review["failed"] = 1
                elif name == "review_rewrite":
                    review["historical_records_rewritten"] = True
                elif name == "batch_modules":
                    bb["modules"] = []
                    bm["prior_forward_official_verifications"] = copy.deepcopy(ba["batches"])
                elif name == "batch_run":
                    bb["original_run"]["run_id"] += 1
                    bm["prior_forward_official_verifications"] = copy.deepcopy(ba["batches"])
                elif name == "result_schema":
                    br["schema"] = "invalid"
                elif name == "result_scope":
                    br["restored_original_count"] += 1
                elif name == "result_activation":
                    br["activation"]["ready_only_inverse"] = False
                elif name == "result_native":
                    br["native_invocations"] = 2
                elif name == "result_replay":
                    br["old_proof_replays"] = 1
                elif name == "result_acquisition":
                    br["original_actions_artifact_downloads"] = 1
                elif name == "toolchain":
                    br["toolchain"]["asset_id"] += 1
                    bb["original_toolchain"] = copy.deepcopy(br["toolchain"])
                    bm["prior_forward_official_verifications"] = copy.deepcopy(ba["batches"])
                elif name == "auth_identity":
                    bh["identity"]["job_id"] += 1
                elif name == "locator_identity":
                    bl["original_run"]["run_id"] += 1
                elif name == "locator_pin":
                    bl["source_result"]["sha256"] = "0"*64
                elif name == "success_set":
                    br["successful_subjects"] = []
                elif name == "auth_status":
                    bh["status"] = "RAW_INSTALLED"
                elif name == "auth_checks":
                    bh["checks"]["failed"] = 1
                elif name == "auth_qualification":
                    bh["qualification"]["automatic_downstream_adoption"] = True
                elif name == "auth_historical":
                    bh["historical_diagnostic"]["history"]["original_row"]["qualification"] = "PROMOTED"
                elif name == "comparison_status":
                    br["historical_object_comparison"]["status"] = "DIFFERENT"
                    bh["historical_object_comparison"] = copy.deepcopy(br["historical_object_comparison"])
                elif name == "comparison_object":
                    br["historical_object_comparison"]["new_official_raw_object"]["sha256"] = "0"*64
                    bh["historical_object_comparison"] = copy.deepcopy(br["historical_object_comparison"])
                elif name == "comparison_adoption":
                    br["historical_object_comparison"]["automatic_downstream_adoption"] = True
                    bh["historical_object_comparison"] = copy.deepcopy(br["historical_object_comparison"])
                elif name == "axiom_count":
                    subject["axioms"].pop()
                    bb["original_subjects"] = copy.deepcopy(br["subjects"])
                    bm["prior_forward_official_verifications"] = copy.deepcopy(ba["batches"])
                elif name == "duplicate_locator":
                    bl["objects"].append(copy.deepcopy(located))
                elif name in ("process_returncode", "process_limit", "process_cost",
                              "process_thread", "process_module"):
                    process = subject["execution"]
                    if name == "process_returncode":
                        process["returncode"] = 1
                    elif name == "process_limit":
                        process["address_space_limit_bytes"] += 1
                    elif name == "process_cost":
                        process["elapsed_seconds"] = 1201
                    elif name == "process_thread":
                        process["command"][1] = "-j2"
                    else:
                        process["command"][-1] = "P196/Wrong.lean"
                    bb["original_subjects"] = copy.deepcopy(br["subjects"])
                    bm["prior_forward_official_verifications"] = copy.deepcopy(ba["batches"])
                elif name == "forbidden_axiom":
                    subject["axioms"][0]["axioms"] = ["sorryAx"]
                    bb["original_subjects"] = copy.deepcopy(br["subjects"])
                    bm["prior_forward_official_verifications"] = copy.deepcopy(ba["batches"])
                elif name == "duplicate_axiom":
                    subject["axioms"][1]["declaration"] = subject["axioms"][0]["declaration"]
                    bb["original_subjects"] = copy.deepcopy(br["subjects"])
                    bm["prior_forward_official_verifications"] = copy.deepcopy(ba["batches"])
                elif name == "authentication_raw":
                    auth_subject["raw_object_declared"]["sha256"] = "0"*64
                elif name == "authentication_stdout":
                    auth_subject["stdout"]["sha256"] = "0"*64
                elif name == "locator_compressed":
                    located["compressed"]["sha256"] = "0"*64
                elif name == "locator_promotion":
                    located["canonical_acceptance"] = True
                elif name == "selected_transport":
                    ba["original_objects"][0]["transport"]["pin"]["sha256"] = "0"*64
                    bm["forward_official_originals"] = copy.deepcopy(ba["original_objects"])
                    bm["original_objects"] = [copy.deepcopy(ba["original_objects"][0])
                        if r["module"] == forward_module else r for r in bm["original_objects"]]
                    binding["current_official_original_row"] = copy.deepcopy(ba["original_objects"][0])
                    review["exact_compressed"] = copy.deepcopy(ba["original_objects"][0]["transport"]["pin"])
                elif name == "publication_commit":
                    bp["commit"] = "0"*40
                elif name == "publication_reference":
                    bp["reference"] = "refs/heads/synthetic-unapproved"
                elif name == "publication_tree":
                    bp["tree"] = "0"*40
                elif name == "publication_parent":
                    bp["sole_parent"] = "0"*40
                elif name == "publication_post_ref":
                    bp["post_reference"]["object"]["sha"] = "0"*40
                else:
                    bp["status"] = "UNPUBLISHED"
                with self.subTest(official_forward=name), self.assertRaises(RuntimeError):
                    invoke(bm, bd, "semantic-" + name, semantic_only=True)
            self.assertEqual((manifest, docs), before)
            self.assertEqual(raw_docs, original_bytes)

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
