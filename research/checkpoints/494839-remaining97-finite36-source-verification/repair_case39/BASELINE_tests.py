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
EXPECTED_TESTS = 39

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

        # Execute only the exact main dependency gate with synthetic outcomes.
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        syntax = ast.parse(Path(C.__file__).read_text())
        main = next(node for node in syntax.body if isinstance(node, ast.FunctionDef) and node.name == "main")
        loops = [node for node in ast.walk(main) if isinstance(node, ast.For)
                 and isinstance(node.target, ast.Tuple)
                 and [item.id for item in node.target.elts if isinstance(item, ast.Name)] == ["index", "subject"]]
        self.assertEqual(len(loops), 1)
        selected = copy.deepcopy(loops[0])
        self.assertIsInstance(selected.body[3], ast.If)
        self.assertIn("BLOCKED_BY_FAILED_SUBJECT", ast.unparse(selected.body[3]))
        self.assertTrue(any(isinstance(node, ast.Continue) for node in ast.walk(selected.body[3])))
        selected.body = selected.body[:4] + ast.parse("synthetic_process(module, row)").body
        isolated = ast.fix_missing_locations(ast.Module(body=[selected], type_ignores=[]))
        exact_gate = compile(isolated, str(Path(C.__file__)) + ":synthetic-finite36-dependency-gate", "exec")
        source = "P196.W20ScalarT240.Terminal22Selected16Remaining97LateSource"
        support = "P196.W20ScalarT240.Terminal22Selected16Remaining97LateFiniteSupport"
        literals = ["P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0001","P196.W20ScalarT240.Terminal22Selected16Remaining97LateLiterals0002"]
        data = "P196.W20ScalarT240.Terminal22Selected16Remaining97LateData"
        steps = ["P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep57Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep57","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep58Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep58","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep59Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep59","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep60Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep60","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep61Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep61","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep62Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep62","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep63Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep63","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep64Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep64","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep65Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep65","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep66Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep66","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep67Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep67","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep68Parts0000","P196.W20ScalarT240.Terminal22Selected16Remaining97LateStep68"]
        scenarios = [
            (set(), set(dict(C.SUBJECTS)), 36),
            ({source}, set(literals + [support]), 5),
            ({support}, set(literals + [source, data] + steps), 30),
            ({source, support}, set(literals), 5),
        ]
        for failed, expected_passed, expected_attempts in scenarios:
            attempted, passed, writes = [], set(), []
            result = {"subjects": [{} for _ in manifest["subjects"]]}
            def synthetic_process(module, row):
                attempted.append(module)
                row["status"] = "SYNTHETIC_FAILURE" if module in failed else "SYNTHETIC_PASS"
                if module not in failed:
                    passed.add(module)
            environment = {"manifest": manifest, "subject_names": set(dict(C.SUBJECTS)),
                           "passed": passed, "result": result, "output": self.root,
                           "atomic_json": lambda *args: writes.append(args),
                           "synthetic_process": synthetic_process}
            with self.subTest(failed=sorted(failed)), mock.patch.object(
                    C, "run_process", side_effect=AssertionError("no fixture compiler")) as process:
                exec(exact_gate, environment)
                process.assert_not_called()
                self.assertEqual(passed, expected_passed)
                self.assertEqual(len(attempted), expected_attempts)
                self.assertEqual(len(writes), 36 - expected_attempts)
                for subject, row in zip(manifest["subjects"], result["subjects"]):
                    if subject["module"] not in attempted:
                        self.assertEqual(row["status"], "BLOCKED_BY_FAILED_SUBJECT")
                        self.assertTrue(row["unmet_dependencies"])
                        self.assertLessEqual(set(row["unmet_dependencies"]), set(dict(C.SUBJECTS)) - passed)

    def test_10_frozen_metadata_scope(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        self.assertEqual(len(C.validate_scope(manifest)), 48)
        self.assertEqual(len(manifest["subjects"]), 36)
        self.assertEqual(len(manifest["foundation_bundle"]["selected"]), 37)
        self.assertEqual(len(manifest["original_objects"]), 11)
        self.assertEqual([len(x["axiom_commands"]) for x in manifest["subjects"]],
                         [2,0,0,0,0,3,32,13,4,3,9,3,12,3,10,3,20,3,7,3,3,3,3,3,6,3,1,3,2,3,1,3,1,3,3,5])
        self.assertEqual(sum(len(x["axiom_commands"]) for x in manifest["subjects"]), 176)
        self.assertEqual(manifest["selected_official_modules"], [])
        self.assertEqual(tuple(C.SELECTED_OFFICIAL_MODULES), ())
        self.assertNotIn("prior_native103_unknown", manifest)
        prior = {row["module"]: row["prior_status"] for row in manifest["subjects"]}
        self.assertEqual(prior, C.SUBJECT_PRIOR_STATUS)
        self.assertEqual(prior, {module: "NOT_INVOKED" for module, _ in C.SUBJECTS})
        self.assertEqual([row["module"] for row in manifest["subjects"]], list(dict(C.SUBJECTS)))
        self.assertEqual(manifest["subjects"][-1]["module"],
                         "P196.W20ScalarT240.Terminal22Selected16Remaining97LateActual")
        self.assertEqual(manifest["imports"][manifest["subjects"][-1]["module"]],
                         ["P196.W20ScalarT240.Terminal22Selected16Remaining97LateFinite"])
        self.assertEqual(manifest["finite97_current_originals_api"], C.FINITE97_CURRENT_ORIGINALS_API)
        self.assertEqual(manifest["finite97_current_metadata_bindings"], C.FINITE97_CURRENT_METADATA_BINDINGS)
        self.assertEqual(manifest["finite97_current_originals"], C.FINITE97_CURRENT_ROWS)
        self.assertEqual(manifest["original_objects"], C.FINITE97_EXPECTED_ORIGINAL_ROWS)
        self.assertEqual(len(manifest["selected_finite97_current_modules"]), 3)
        self.assertEqual([row["module"] for row in manifest["original_objects"]
                          if row["module"] == "P196.W20ScalarT240.ActualPrefixForward"],
                         ["P196.W20ScalarT240.ActualPrefixForward"])
        self.assertEqual(manifest["qualified_forward_original"]["module"],
                         "P196.W20ScalarT240.ActualPrefixForward")
        self.assertEqual(manifest["qualified_forward_original"]["original_status"],
                         "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY")
        self.assertEqual(manifest["qualified_forward_original"]["raw_decode_and_identity_verification"],
                         "REQUIRED_BEFORE_INSTALL")
        self.assertEqual(manifest["required_synthetic_cases"], 39)
        self.assertEqual(manifest["selected_late_modules"], [C.LATE_MODULE])
        self.assertEqual(manifest["late_metadata_bindings"], C.LATE_METADATA_BINDINGS)
        self.assertEqual(manifest["prior_late_verification"], C.LATE_ORIGINAL_VERIFICATION)
        self.assertEqual([r for r in manifest["original_objects"] if r["module"] == C.LATE_MODULE],
                         [C.LATE_ORIGINAL_ROW])
        self.assertEqual(manifest["additional_originals_api"], C.CORE97_ADDITIONAL_ORIGINALS_API)
        self.assertEqual(manifest["additional_metadata_bindings"], C.CORE97_ADDITIONAL_METADATA_BINDINGS)
        self.assertEqual(manifest["selected_additional_modules"], list(C.CORE97_ADDITIONAL_MODULES))
        self.assertEqual(manifest["current_recent_selection"], C.CORE97_CURRENT_RECENT_SELECTION)
        self.assertEqual(len(manifest["current_recent_selection"]["current_modules"]), 5)
        self.assertEqual(len(manifest["current_recent_selection"]["metadata_only_modules"]), 2)
        self.assertTrue(manifest["current_recent_selection"]["metadata_only_rows_never_restored"])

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
        for count, total, accepted in ((37, 321, True), (0, 321, False), (1, 321, False),
                                       (36, 321, False), (38, 321, False), (50, 321, False),
                                       (104, 321, False), (37, 320, False), (37, 322, False)):
            with self.subTest(selected_count=count, declared_bytes=total):
                progress = {}
                context = {"require": C.require, "progress": progress,
                           "bundle": {"selected": [{} for _ in range(37)], "cache_regular_bytes": 321},
                           "inventory": {"selected_object_files": count, "declared_regular_bytes": total}}
                if accepted:
                    exec(exact_block, context)
                    self.assertEqual(progress, {"status": "EXACT_37_ORIGINALS_RESTORED", "selected_objects": 37})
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
        self.assertEqual(total, 176)
        self.assertEqual(shared_namespace, 173)
        actual = manifest["subjects"][-1]
        self.assertEqual(actual["module"], "P196.W20ScalarT240.Terminal22Selected16Remaining97LateActual")
        self.assertEqual(actual["axiom_commands"], ["W20ScalarT240.Terminal22Selected16Remaining97LateConcrete.caps_full_endpoint69","W20ScalarT240.Terminal22Selected16Remaining97LateConcrete.caps_dead53_excluded","W20ScalarT240.Terminal22Selected16Remaining97LateConcrete.caps_surviving53_cover","W20ScalarT240.Terminal22Selected16Remaining97LateConcrete.caps_retained_endpoint69","W20ScalarT240.Terminal22Selected16Remaining97LateConcrete.caps_retained_surviving53_cover"])
        self.assertEqual(manifest["subjects"][0]["axiom_commands"], ["W20ScalarT240.Terminal22Selected16Remaining97LateConcrete.srcs53_eq_retained53","W20ScalarT240.Terminal22Selected16Remaining97LateConcrete.source_partition_checked"])
        self.assertEqual(sum(not subject["axiom_commands"] for subject in manifest["subjects"]), 4)
        for subject in manifest["subjects"]:
            if not subject["axiom_commands"]:
                self.assertEqual(C.audit_axioms("", subject["module"], []), [])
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

    def test_32_thirtysix_new_outputs_in_shared_84_module_root(self):
        manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        restored, selected = set(C.validate_scope(manifest)), set(dict(C.SUBJECTS))
        self.assertEqual(len(restored), 48)
        self.assertEqual(len(selected), 36)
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
        self.assertEqual(receipt["original_imports"], 48)
        self.assertEqual(receipt["new_subject_destinations"], 36)
        self.assertEqual(len(receipt["links"]), 84)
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
        self.assertEqual(receipt["schema"], "p196-fresh18-eleven-empty-selected-official-originals-v1")
        self.assertEqual(receipt["status"], "EMPTY_SELECTED_OFFICIAL_ORIGINAL_SET_AUTHENTICATED")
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
            self.assertTrue(lines[0].startswith("P196_REMAINING97_FINITE36_RETAINED_BEGIN_BASE64="))
            self.assertTrue(lines[-1].startswith("P196_REMAINING97_FINITE36_RETAINED_END_BASE64="))
            begin = C.strict_json(base64.b64decode(lines[0].split("=", 1)[1], validate=True))
            end = C.strict_json(base64.b64decode(lines[-1].split("=", 1)[1], validate=True))
            header = {"schema": "p196-remaining97-finite36-retained-text-parts-v1", "kind": kind, "module": self.module,
                      "whole": expected_pin(payload), "parts": count, "part_byte_limit": 262144}
            self.assertEqual(begin, header)
            pieces, pins = [], []
            for index, line in enumerate(lines[1:-1]):
                self.assertTrue(line.startswith("P196_REMAINING97_FINITE36_RETAINED_PART_BASE64="))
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

    def test_36_exact_late_original_metadata_authentication(self):
        names = (
            "LATE_RESULT.json", "LATE_AUTHENTICATION.json",
            "LATE_OBJECT_LOCATORS.json", "LATE_RETENTION.json",
            "LATE_CUSTODY_HANDOFF.json", "LATE_SOURCE_RESTORATION.json",
            "LATE_ROOT_REVIEW.json", "LATE_PUBLICATION.json")
        self.assertEqual(tuple(C.LATE_METADATA_BINDINGS), names)
        self.assertEqual(C.LATE_MODULE, "P196.W20ScalarT240.LatePrefixTransport")
        actual_manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        self.assertEqual(actual_manifest["late_metadata_bindings"], C.LATE_METADATA_BINDINGS)
        self.assertEqual(actual_manifest["prior_late_verification"], C.LATE_ORIGINAL_VERIFICATION)
        self.assertEqual(actual_manifest["selected_late_modules"], [C.LATE_MODULE])
        self.assertEqual([r for r in actual_manifest["original_objects"]
                          if r["module"] == C.LATE_MODULE], [C.LATE_ORIGINAL_ROW])

        process_changes = {
            "process-returncode": ("returncode", 1),
            "process-termination": ("termination", "synthetic timeout"),
            "process-wall-limit": ("wall_limit_seconds", 1201),
            "process-memory-limit": ("address_space_limit_bytes", 6442450945),
            "process-elapsed": ("elapsed_seconds", -1),
            "process-rss": ("peak_rss_kib", 0),
            "process-threads": ("command", ["synthetic-lean", "-j2", "wrong.lean"]),
            "process-subject-path": ("command", ["synthetic-lean", "-j1", "wrong.lean"]),
        }

        def prepared(change=None):
            module = C.LATE_MODULE
            source = C.pin_bytes(b"synthetic Late source; not a proof\n")
            original_object = C.pin_bytes(b"synthetic Late object; never decoded or installed\n")
            compressed = C.pin_bytes(b"synthetic compressed descriptor; not an archive\n")
            forward_module = "P196.W20ScalarT240.ActualPrefixForward"
            forward_row = {
                "module": forward_module, "source": copy.deepcopy(self.source),
                "object": copy.deepcopy(self.object),
                "qualification": "ORIGINAL_QUALIFIED_PASS",
                "transport": {"kind": "envelope", "pin": C.pin_bytes(b"synthetic envelope metadata")}}
            identity = {"run_id": 101, "job_id": 202, "run_attempt": 1,
                        "head_sha": "a"*40, "branch": "ci/synthetic-late",
                        "workflow_id": 303}
            custody = {"commit": "b"*40, "tree": "c"*40, "sole_parent": "a"*40,
                       "prefix": "research/synthetic-late-custody",
                       "reference": "research/synthetic-late-custody"}
            process = {
                "command": ["synthetic-lean", "-j1", "-o", "synthetic.olean",
                            C.module_file(module, ".lean").as_posix()],
                "returncode": 0, "termination": None,
                "wall_limit_seconds": 1200, "address_space_limit_bytes": 6442450944,
                "elapsed_seconds": 0.125, "peak_rss_kib": 1024,
                "stdout": C.pin_bytes(b"synthetic three axiom reports\n"),
                "stderr": C.pin_bytes(b"")}
            if change in process_changes:
                field, value = process_changes[change]
                process[field] = copy.deepcopy(value)
            commands = [
                "W20ScalarT240.LatePrefixTransport.caps_late_partial_edge",
                "W20ScalarT240.LatePrefixTransport.caps_late_guarded_forward_mem",
                "W20ScalarT240.LatePrefixTransport.caps_late_head_guard"]
            axioms = [{"declaration": command, "axioms": ["propext", "Quot.sound"]}
                      for command in commands]
            if change == "axiom-disallowed":
                axioms[0]["axioms"].append("sorryAx")
            if change == "axiom-count":
                axioms.pop()
            toolchain = {"asset_id": 250981932,
                         "version_process": {"returncode": 0, "synthetic": True},
                         "decompression": {"returncode": 0, "synthetic": True}}
            if change == "toolchain-asset":
                toolchain["asset_id"] = 250981933
            if change == "toolchain-version":
                toolchain["version_process"]["returncode"] = 1
            if change == "toolchain-decompression":
                toolchain["decompression"]["returncode"] = 1
            transport = {"kind": "gzip", "pin": compressed,
                         "retained_commit": custody["commit"],
                         "retained_path": custody["prefix"] + "/Late.olean.gz"}
            row = {"module": module, "source": source, "object": original_object,
                   "transport": transport, "original_execution": process,
                   "printed_axioms": axioms, "qualification": "ORIGINAL_OFFICIAL_PASS"}
            original = {
                "module": module, "status": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                "prior_status": "NOT_INVOKED", "source_changed": False,
                "source": source, "source_git_blob": source["git_blob"],
                "object": original_object, "retained_original_object": original_object,
                "axioms": axioms, "execution": process}
            forward = {"basis_record": forward_row,
                       "original_status": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
                       "official_acceptance": False, "canonical_acceptance": False,
                       "ledger_adoption": False,
                       "raw_decode_and_identity_verification": "EXACT_BEFORE_INSTALL"}
            old = {
                "schema": "p196-late-prefix-transport-original-import-restoration-v1",
                "foundation_bundle": {"selected": [
                    {"module": "P196.Synthetic.Foundation%02d" % i} for i in range(23)]},
                "original_objects": [forward_row],
                "qualified_forward_original": {
                    "module": forward_module,
                    "original_status": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
                    "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL"},
                "prior_official": {"synthetic_full_history": ["prior", "current"]},
                "official_success_authentication_basis": C.pin_bytes(b"synthetic complete basis"),
                "limits": {"per_subject_wall_seconds": 1200,
                           "per_subject_address_space_bytes": 6442450944},
                "imports": {forward_module: ["Std"], module: [forward_module]},
                "subjects": [{"module": module, "source": source, "axiom_commands": commands}]}
            result = {
                "schema": "p196-late-prefix-transport-source-verification-result-v1",
                "status": "LATE_PREFIX_TRANSPORT_OFFICIAL_VERIFICATION_PASS",
                "subjects": [copy.deepcopy(original)],
                "successful_subjects": [module], "verified_original_cohort": [module],
                "native_invocations": 1, "official_subjects": 1, "restored_original_count": 24,
                "toolchain": copy.deepcopy(toolchain),
                "qualified_forward_original": copy.deepcopy(forward),
                "old_source_compiles": 0, "old_proof_replays": 0,
                "old_kernel_object_keys_recomputed": 0, "canonical_acceptance": False,
                "ledger_changed": False, "original_actions_artifact_downloads": 0}
            auth = {
                "schema": "p196-late-prefix-original-authentication-v1",
                "status": "OFFICIAL_PROCESS_AND_THREE_AXIOM_PRINTS_AUTHENTICATED_RAW_OBJECT_PENDING",
                "identity": copy.deepcopy(identity), "subject": module,
                "original_status": original["status"], "source": copy.deepcopy(source),
                "raw_object_declared": copy.deepcopy(original_object),
                "original_execution": copy.deepcopy(process), "printed_axioms": copy.deepcopy(axioms),
                "stdout": copy.deepcopy(process["stdout"]), "stderr": copy.deepcopy(process["stderr"]),
                "compressed": copy.deepcopy(compressed), "failures": 0, "checks": 495,
                "original_native_invocations": 1, "authentication_subject_invocations": 0,
                "source_changed": False, "prior_status": "NOT_INVOKED", "installed": False,
                "raw_decode_and_identity_verification": "PENDING_BOUNDED_GZIP_DECODE_BEFORE_REUSE",
                "acquisitions": {"original_job_log_requests": 1, "artifact_requests": 0,
                                 "retries": 0, "new_raw_decodes": 0},
                "toolchain": copy.deepcopy(toolchain),
                "dependency_qualification": {"original_forward": copy.deepcopy(forward)}}
            locators = {"original_run": copy.deepcopy(identity), "objects": [{
                "module": module, "source": copy.deepcopy(source),
                "raw_object": copy.deepcopy(original_object), "compressed": copy.deepcopy(compressed),
                "original_execution": copy.deepcopy(process), "printed_axioms": copy.deepcopy(axioms),
                "retained_path": transport["retained_path"],
                "raw_decode_and_identity_verification": "PENDING_REQUIRED_BEFORE_INSTALL",
                "canonical_acceptance": False, "ledger_adoption": False}]}
            retention = {"owned_prefix": custody["prefix"], "reserved_reference": custody["reference"],
                         "sole_parent": custody["sole_parent"]}
            handoff = {"commit": custody["commit"], "tree": custody["tree"],
                       "sole_parent": custody["sole_parent"], "owned_prefix": custody["prefix"],
                       "reserved_reference": custody["reference"],
                       "compressed_object": copy.deepcopy(compressed),
                       "compressed_original_full_byte_check": "PASS"}
            review = {"status": "RELEASED_EXACT_RESERVED_REFERENCE_PUBLICATION_ONLY",
                      "candidate": custody["commit"], "tree": custody["tree"],
                      "sole_parent": custody["sole_parent"],
                      "reserved_reference": custody["reference"], "failures": 0}
            publication = {"status": "PUBLISHED_EXACT_REFERENCE", "commit": custody["commit"],
                           "reference": custody["reference"],
                           "post_reference": {"object": {"sha": custody["commit"]}}}
            documents = dict(zip(names, (result, auth, locators, retention, handoff,
                                         copy.deepcopy(old), review, publication)))
            document_changes = {
                "result-schema": ("LATE_RESULT.json", ("schema",), "invalid"),
                "result-status": ("LATE_RESULT.json", ("status",), "invalid"),
                "result-count": ("LATE_RESULT.json", ("restored_original_count",), 25),
                "result-invocations": ("LATE_RESULT.json", ("native_invocations",), 2),
                "original-source": ("LATE_RESULT.json", ("subjects", 0, "source", "sha256"), "0"*64),
                "original-object": ("LATE_RESULT.json", ("subjects", 0, "object", "bytes"), 1),
                "original-status": ("LATE_RESULT.json", ("subjects", 0, "status"), "UNKNOWN"),
                "original-prior": ("LATE_RESULT.json", ("subjects", 0, "prior_status"), "UNKNOWN"),
                "original-changed": ("LATE_RESULT.json", ("subjects", 0, "source_changed"), True),
                "auth-schema": ("LATE_AUTHENTICATION.json", ("schema",), "invalid"),
                "auth-run": ("LATE_AUTHENTICATION.json", ("identity", "run_id"), 404),
                "auth-check-count": ("LATE_AUTHENTICATION.json", ("checks",), 494),
                "auth-invocations": ("LATE_AUTHENTICATION.json", ("authentication_subject_invocations",), 1),
                "auth-cost": ("LATE_AUTHENTICATION.json", ("original_execution", "elapsed_seconds"), 0.5),
                "auth-axiom": ("LATE_AUTHENTICATION.json", ("printed_axioms", 0, "declaration"), "Other.theorem"),
                "auth-installed": ("LATE_AUTHENTICATION.json", ("installed",), True),
                "auth-raw-premature": ("LATE_AUTHENTICATION.json", ("raw_decode_and_identity_verification",), "COMPLETE"),
                "auth-retry": ("LATE_AUTHENTICATION.json", ("acquisitions", "retries"), 1),
                "auth-log-replay": ("LATE_AUTHENTICATION.json", ("acquisitions", "original_job_log_requests"), 2),
                "auth-artifact": ("LATE_AUTHENTICATION.json", ("acquisitions", "artifact_requests"), 1),
                "auth-raw-decode": ("LATE_AUTHENTICATION.json", ("acquisitions", "new_raw_decodes"), 1),
                "old-schema": ("LATE_SOURCE_RESTORATION.json", ("schema",), "invalid"),
                "old-object-history": ("LATE_SOURCE_RESTORATION.json", ("original_objects", 0, "object", "bytes"), 1),
                "old-foundation": ("LATE_SOURCE_RESTORATION.json", ("foundation_bundle", "selected"), []),
                "old-imports": ("LATE_SOURCE_RESTORATION.json", ("imports", forward_module), []),
                "old-history": ("LATE_SOURCE_RESTORATION.json", ("prior_official", "synthetic_full_history"), []),
                "old-limits": ("LATE_SOURCE_RESTORATION.json", ("limits", "per_subject_wall_seconds"), 1201),
                "old-command": ("LATE_SOURCE_RESTORATION.json", ("subjects", 0, "axiom_commands", 0), "Other.theorem"),
                "forward-promotion": ("LATE_RESULT.json", ("qualified_forward_original", "official_acceptance"), True),
                "forward-raw-status": ("LATE_AUTHENTICATION.json",
                    ("dependency_qualification", "original_forward", "raw_decode_and_identity_verification"), "PENDING"),
                "old-source-replay": ("LATE_RESULT.json", ("old_source_compiles",), 1),
                "old-proof-replay": ("LATE_RESULT.json", ("old_proof_replays",), 1),
                "old-key-recomputation": ("LATE_RESULT.json", ("old_kernel_object_keys_recomputed",), 1),
                "canonical-promotion": ("LATE_RESULT.json", ("canonical_acceptance",), True),
                "ledger-promotion": ("LATE_RESULT.json", ("ledger_changed",), True),
                "result-artifact": ("LATE_RESULT.json", ("original_actions_artifact_downloads",), 1),
                "locator-identity": ("LATE_OBJECT_LOCATORS.json", ("original_run", "head_sha"), "d"*40),
                "locator-count": ("LATE_OBJECT_LOCATORS.json", ("objects",), []),
                "locator-source": ("LATE_OBJECT_LOCATORS.json", ("objects", 0, "source", "bytes"), 1),
                "locator-compressed": ("LATE_OBJECT_LOCATORS.json", ("objects", 0, "compressed", "sha256"), "0"*64),
                "locator-raw-premature": ("LATE_OBJECT_LOCATORS.json", ("objects", 0, "raw_decode_and_identity_verification"), "COMPLETE"),
                "custody-commit": ("LATE_CUSTODY_HANDOFF.json", ("commit",), "d"*40),
                "custody-tree": ("LATE_CUSTODY_HANDOFF.json", ("tree",), "d"*40),
                "custody-parent": ("LATE_CUSTODY_HANDOFF.json", ("sole_parent",), "d"*40),
                "custody-prefix": ("LATE_CUSTODY_HANDOFF.json", ("owned_prefix",), "research/other"),
                "custody-compressed-check": ("LATE_CUSTODY_HANDOFF.json", ("compressed_original_full_byte_check",), "PENDING"),
                "retention-reference": ("LATE_RETENTION.json", ("reserved_reference",), "research/other"),
                "release-status": ("LATE_ROOT_REVIEW.json", ("status",), "PENDING"),
                "release-failure": ("LATE_ROOT_REVIEW.json", ("failures",), 1),
                "publication-status": ("LATE_PUBLICATION.json", ("status",), "PENDING"),
                "publication-target": ("LATE_PUBLICATION.json", ("post_reference", "object", "sha"), "d"*40),
            }
            if change in document_changes:
                name, path, value = document_changes[change]
                target = documents[name]
                for part in path[:-1]:
                    target = target[part]
                target[path[-1]] = copy.deepcopy(value)
            if change == "transport-kind":
                row["transport"]["kind"] = "raw"
            if change == "transport-commit":
                row["transport"]["retained_commit"] = "d"*40
            if change == "transport-path":
                row["transport"]["retained_path"] = "research/other/Late.olean.gz"

            raw, pins = {}, {}
            def seal(name):
                value = (json.dumps(documents[name], sort_keys=True, indent=2) + "\n").encode()
                if change == "metadata-duplicate-json" and name == "LATE_RESULT.json":
                    value = value[:-2] + b', "schema": "duplicate"}\n'
                raw[name] = value
                pins[name] = C.pin_bytes(value)
            seal("LATE_SOURCE_RESTORATION.json")
            seal("LATE_RESULT.json")
            auth["result"] = copy.deepcopy(pins["LATE_RESULT.json"])
            auth["restoration"] = copy.deepcopy(pins["LATE_SOURCE_RESTORATION.json"])
            seal("LATE_AUTHENTICATION.json")
            locators["source_result"] = copy.deepcopy(pins["LATE_RESULT.json"])
            locators["source_authentication"] = copy.deepcopy(pins["LATE_AUTHENTICATION.json"])
            seal("LATE_OBJECT_LOCATORS.json")
            seal("LATE_RETENTION.json")
            seal("LATE_ROOT_REVIEW.json")
            publication["root_release"] = copy.deepcopy(pins["LATE_ROOT_REVIEW.json"])
            seal("LATE_PUBLICATION.json")
            handoff["object_locators"] = copy.deepcopy(pins["LATE_OBJECT_LOCATORS.json"])
            handoff["result"] = copy.deepcopy(pins["LATE_RESULT.json"])
            handoff["authentication"] = copy.deepcopy(pins["LATE_AUTHENTICATION.json"])
            seal("LATE_CUSTODY_HANDOFF.json")
            bindings = {name: pins[name] for name in names}
            prior = {
                "schema": "p196-live118-reused-late-prefix-original-v1", "module": module,
                "original_run": copy.deepcopy(identity),
                "original_subject": copy.deepcopy(result["subjects"][0]),
                "toolchain": copy.deepcopy(toolchain), "custody": copy.deepcopy(custody),
                "result": pins["LATE_RESULT.json"], "authentication": pins["LATE_AUTHENTICATION.json"],
                "locators": pins["LATE_OBJECT_LOCATORS.json"], "retention": pins["LATE_RETENTION.json"],
                "source_restoration": pins["LATE_SOURCE_RESTORATION.json"],
                "raw_decode_and_identity_verification": "MANDATORY_PENDING_BEFORE_REUSE",
                "inherited_forward_qualification": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
                "canonical_acceptance": False, "ledger_adoption": False, "old_proof_replays": 0}
            prior["custody"].update({
                "handoff": pins["LATE_CUSTODY_HANDOFF.json"],
                "root_review": pins["LATE_ROOT_REVIEW.json"],
                "publication": pins["LATE_PUBLICATION.json"]})
            manifest = {
                "prior_late_verification": copy.deepcopy(prior),
                "late_metadata_bindings": copy.deepcopy(bindings),
                "selected_late_modules": [module],
                "original_objects": [copy.deepcopy(forward_row), copy.deepcopy(row)],
                "foundation_bundle": copy.deepcopy(old["foundation_bundle"]),
                "qualified_forward_original": copy.deepcopy(old["qualified_forward_original"]),
                "prior_official": copy.deepcopy(old["prior_official"]),
                "official_success_authentication_basis": copy.deepcopy(old["official_success_authentication_basis"]),
                "limits": copy.deepcopy(old["limits"]), "imports": copy.deepcopy(old["imports"])}
            manifest["foundation_bundle"]["selected"].extend(
                {"module": "P196.Synthetic.Foundation%02d" % i} for i in range(23, 37))
            if change == "manifest-prior":
                manifest["prior_late_verification"]["original_run"]["run_id"] = 404
            if change == "manifest-pin":
                manifest["late_metadata_bindings"]["LATE_RESULT.json"]["sha256"] = "0"*64
            if change == "manifest-selection":
                manifest["selected_late_modules"] = []
            if change == "manifest-duplicate":
                manifest["original_objects"].append(copy.deepcopy(row))
            if change == "manifest-source":
                manifest["original_objects"][-1]["source"]["sha256"] = "0"*64
            if change == "metadata-pin-corruption":
                raw["LATE_RESULT.json"] += b" "
            subjects = C.SUBJECTS
            if change == "subject-overlap":
                subjects = (*C.SUBJECTS, (module, source["git_blob"]))
            changes = tuple(process_changes) + (
                "axiom-disallowed", "axiom-count", "toolchain-asset", "toolchain-version",
                "toolchain-decompression") + tuple(document_changes) + (
                "transport-kind", "transport-commit", "transport-path", "manifest-prior",
                "manifest-pin", "manifest-selection", "manifest-duplicate", "manifest-source",
                "metadata-pin-corruption", "metadata-duplicate-json", "subject-overlap")
            return manifest, row, prior, bindings, raw, subjects, changes

        def invoke(values, label, error=None, omit=None, historical_forward=None):
            manifest, row, prior, bindings, raw, subjects, _ = values
            gate, output = self.root / ("late-gate-" + label), self.root / ("late-output-" + label)
            gate.mkdir(parents=True)
            for name in names:
                if name != omit:
                    (gate / name).write_bytes(raw[name])
            before = copy.deepcopy((manifest, row, prior, bindings, subjects, historical_forward))
            denied = AssertionError("synthetic Late metadata must not acquire, decode, install, or execute")
            with (
                mock.patch.multiple(C, LATE_METADATA_BINDINGS=bindings,
                                    LATE_ORIGINAL_VERIFICATION=prior,
                                    LATE_ORIGINAL_ROW=row, SUBJECTS=subjects,
                                    HISTORICAL_FORWARD_ROW=(manifest["original_objects"][0]
                                        if historical_forward is None else historical_forward)),
                mock.patch.object(C, "git_blob", side_effect=denied) as fetch_blob,
                mock.patch.object(C, "api_json", side_effect=denied) as fetch_api,
                mock.patch.object(C.urllib.request, "urlopen", side_effect=denied) as urlopen,
                mock.patch.object(C, "run_process", side_effect=denied) as process,
                mock.patch.object(C.subprocess, "Popen", side_effect=denied) as popen,
                mock.patch.object(C.subprocess, "run", side_effect=denied) as subprocess_run,
                mock.patch.object(C, "download_toolchain", side_effect=denied) as toolchain,
                mock.patch.object(C, "decode_object", side_effect=denied) as decode,
                mock.patch.object(C, "bounded_gzip", side_effect=denied) as bounded_gzip,
                mock.patch.object(C.gzip, "decompress", side_effect=denied) as decompress,
                mock.patch.object(C.tarfile, "open", side_effect=denied) as tar_open,
                mock.patch.object(C.zipfile, "ZipFile", side_effect=denied) as zip_open,
                mock.patch.object(C, "copy_original", side_effect=denied) as install,
                mock.patch.object(C, "restore_foundation", side_effect=denied) as restore,
            ):
                if error is None:
                    receipt = C.authenticate_late_original(manifest, gate, output)
                else:
                    with self.assertRaises(error):
                        C.authenticate_late_original(manifest, gate, output)
                    receipt = None
                for operation in (fetch_blob, fetch_api, urlopen, process, popen, subprocess_run,
                                  toolchain, decode, bounded_gzip, decompress, tar_open, zip_open,
                                  install, restore):
                    operation.assert_not_called()
            self.assertEqual((manifest, row, prior, bindings, subjects, historical_forward), before)
            receipt_path = output / "LATE_ORIGINAL_AUTHENTICATION.json"
            if error is None:
                self.assertEqual(C.strict_json(receipt_path.read_bytes()), receipt)
                retained = output / "late-original-metadata"
                self.assertEqual({path.name for path in retained.iterdir()}, set(names))
                for name in names:
                    self.assertEqual((retained / name).read_bytes(), raw[name])
            else:
                self.assertFalse(receipt_path.exists())
            self.assertEqual(list(output.rglob("*.olean")), [])
            self.assertEqual(list(output.rglob("*.gz")), [])
            return receipt

        valid = prepared()
        receipt = invoke(valid, "valid")
        manifest, row, prior, bindings, _, _, changes = valid
        self.assertEqual(receipt["module"], C.LATE_MODULE)
        self.assertEqual(receipt["source"], row["source"])
        self.assertEqual(receipt["object"], row["object"])
        self.assertEqual(receipt["transport"], row["transport"])
        self.assertEqual(receipt["original_execution"], row["original_execution"])
        self.assertEqual(receipt["original_execution"]["elapsed_seconds"], 0.125)
        self.assertEqual(receipt["printed_axioms"], row["printed_axioms"])
        self.assertEqual(receipt["original_run"], prior["original_run"])
        self.assertEqual(receipt["custody"], prior["custody"])
        self.assertEqual(receipt["metadata_bindings"], bindings)
        self.assertEqual(receipt["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")
        self.assertEqual(receipt["inherited_forward_qualification"], "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY")
        self.assertEqual(receipt["old_source_compiles"], 0)
        self.assertEqual(receipt["old_proof_replays"], 0)
        self.assertIs(receipt["canonical_acceptance"], False)
        self.assertIs(receipt["ledger_adoption"], False)
        self.assertEqual(len(changes), len(set(changes)))
        for number, change in enumerate(changes):
            with self.subTest(late_metadata_rejection=change):
                invoke(prepared(change), "rejected-" + str(number), RuntimeError)
        for number, name in enumerate(names):
            bad = prepared()
            bad[4][name] += b" "
            with self.subTest(late_exact_file_pin=name):
                invoke(bad, "file-pin-" + str(number), RuntimeError)
            with self.subTest(late_required_file=name):
                invoke(prepared(), "file-missing-" + str(number), FileNotFoundError, name)

        # Exercise the actual staged old23 -> current37 boundary with all external
        # acquisition, process, decode and installation entry points denied by invoke.
        staged_raw = {}
        for name in names:
            data = (HERE / name).read_bytes()
            C.verify_bytes(data, C.LATE_METADATA_BINDINGS[name], "fixture exact staged Late " + name)
            staged_raw[name] = data
        staged_old = C.strict_json(staged_raw["LATE_SOURCE_RESTORATION.json"])
        old_foundations = staged_old["foundation_bundle"]["selected"]
        current_foundations = actual_manifest["foundation_bundle"]["selected"]
        self.assertEqual(len(old_foundations), 23)
        self.assertEqual(len({item["module"] for item in old_foundations}), 23)
        self.assertEqual(len(current_foundations), 37)
        self.assertEqual(len({item["module"] for item in current_foundations}), 37)
        self.assertEqual(
            {key: value for key, value in staged_old["foundation_bundle"].items() if key != "selected"},
            {key: value for key, value in actual_manifest["foundation_bundle"].items() if key != "selected"})
        for item in old_foundations:
            self.assertIn(item, current_foundations)
        self.assertEqual(staged_old["original_objects"], [C.HISTORICAL_FORWARD_ROW])

        def staged_values():
            return (copy.deepcopy(actual_manifest), copy.deepcopy(C.LATE_ORIGINAL_ROW),
                    copy.deepcopy(C.LATE_ORIGINAL_VERIFICATION),
                    copy.deepcopy(C.LATE_METADATA_BINDINGS), dict(staged_raw), C.SUBJECTS, ())

        staged_receipt = invoke(staged_values(), "actual-valid",
                                historical_forward=C.HISTORICAL_FORWARD_ROW)
        self.assertEqual(staged_receipt["source"], C.LATE_ORIGINAL_ROW["source"])
        self.assertEqual(staged_receipt["object"], C.LATE_ORIGINAL_ROW["object"])
        self.assertEqual(staged_receipt["transport"], C.LATE_ORIGINAL_ROW["transport"])
        self.assertEqual(staged_receipt["original_execution"], C.LATE_ORIGINAL_ROW["original_execution"])
        self.assertEqual(staged_receipt["printed_axioms"], C.LATE_ORIGINAL_ROW["printed_axioms"])
        self.assertEqual(staged_receipt["metadata_bindings"], C.LATE_METADATA_BINDINGS)
        self.assertEqual(staged_receipt["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")
        self.assertEqual(staged_receipt["inherited_forward_qualification"], "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY")
        self.assertEqual(staged_receipt["old_source_compiles"], 0)
        self.assertEqual(staged_receipt["old_proof_replays"], 0)
        self.assertIs(staged_receipt["canonical_acceptance"], False)
        self.assertIs(staged_receipt["ledger_adoption"], False)

        foundation_changes = (
            "missing-historical-row", "duplicate-historical-row",
            "changed-historical-source", "changed-historical-object",
            "changed-historical-path", "changed-historical-qualification",
            "current-count-short", "current-count-long", "changed-bundle-metadata")
        for number, change in enumerate(foundation_changes):
            bad = staged_values()
            selected = bad[0]["foundation_bundle"]["selected"]
            position = next(i for i, item in enumerate(selected)
                            if item["module"] == old_foundations[0]["module"])
            if change == "missing-historical-row":
                selected[position]["module"] = "P196.Synthetic.MissingHistoricalReplacement"
            elif change == "duplicate-historical-row":
                selected[position] = copy.deepcopy(old_foundations[1])
            elif change == "changed-historical-source":
                selected[position]["source_sha256"] = "0"*64
            elif change == "changed-historical-object":
                selected[position]["object"]["bytes"] += 1
            elif change == "changed-historical-path":
                selected[position]["inner_path"] += ".changed"
            elif change == "changed-historical-qualification":
                selected[position]["qualification"] = "SYNTHETIC_CHANGED_QUALIFICATION"
            elif change == "current-count-short":
                selected.pop()
            elif change == "current-count-long":
                extra = copy.deepcopy(selected[-1])
                extra["module"] = "P196.Synthetic.ExtraFoundation"
                selected.append(extra)
            else:
                bad[0]["foundation_bundle"]["synthetic_changed_metadata"] = True
            with self.subTest(late_historical_foundation_rejection=change):
                invoke(bad, "actual-rejected-" + str(number), RuntimeError,
                       historical_forward=C.HISTORICAL_FORWARD_ROW)

    def test_37_exact_five_recent_originals_and_forward_provenance(self):
        actual_manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        api_raw = (HERE / "RECENT_ORIGINALS_API.json").read_bytes()
        C.verify_bytes(api_raw, C.RECENT_ORIGINALS_API, "fixture current recent API")
        actual_api = C.strict_json(api_raw)
        self.assertEqual(actual_manifest["recent_originals_api"], C.RECENT_ORIGINALS_API)
        self.assertEqual(actual_manifest["recent_metadata_bindings"], C.RECENT_METADATA_BINDINGS)
        self.assertEqual(actual_manifest["selected_recent_modules"], list(C.SELECTED_RECENT_MODULES))
        self.assertEqual(actual_api["metadata_bindings"], C.RECENT_METADATA_BINDINGS)
        self.assertEqual(len(C.RECENT_METADATA_BINDINGS), 15)
        self.assertEqual(len(C.SELECTED_RECENT_MODULES), 5)
        keys = ("forest7", "local2", "forward_official")
        self.assertEqual(set(C.RECENT_BATCH_CONTRACT), set(keys))
        self.assertEqual([C.RECENT_BATCH_CONTRACT[k]["subject_count"] for k in keys], [7, 2, 1])
        self.assertEqual([len(C.RECENT_BATCH_CONTRACT[k]["modules"]) for k in keys], [2, 2, 1])
        self.assertFalse(set(C.SELECTED_RECENT_MODULES).intersection(dict(C.SUBJECTS)))
        process_changes = {
            "coherent-process-return": ("returncode", 1),
            "coherent-process-termination": ("termination", "synthetic timeout"),
            "coherent-process-wall": ("wall_limit_seconds", 1201),
            "coherent-process-memory": ("address_space_limit_bytes", 6442450945),
            "coherent-process-negative-cost": ("elapsed_seconds", -1),
            "coherent-process-excess-cost": ("elapsed_seconds", 1200.125),
            "coherent-process-rss": ("peak_rss_kib", 0),
            "coherent-process-threads": ("command", ["synthetic-lean", "-j2", "wrong.lean"]),
            "coherent-process-path": ("command", ["synthetic-lean", "-j1", "wrong.lean"]),
        }

        def prepared(change=None):
            selected_modules = list(C.SELECTED_RECENT_MODULES)
            contracts = copy.deepcopy(C.RECENT_BATCH_CONTRACT)
            toolchain = {
                "asset_id": 250981932, "bytes": 343842845,
                "observed_archive_sha256": "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
                "version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n",
                "version_process": {"returncode": 0, "synthetic": True},
                "decompression": {"returncode": 0, "synthetic": True}}
            tool_changes = {
                "coherent-toolchain-asset": ("asset_id", 250981933),
                "coherent-toolchain-size": ("bytes", 343842846),
                "coherent-toolchain-digest": ("observed_archive_sha256", "0"*64),
                "coherent-toolchain-version": ("version", "synthetic wrong version\n"),
                "coherent-toolchain-process": ("version_process", {"returncode": 1}),
                "coherent-toolchain-decompression": ("decompression", {"returncode": 1})}
            if change in tool_changes:
                field, value = tool_changes[change]
                toolchain[field] = copy.deepcopy(value)
            batches, documents, selected_rows, sets = {}, {}, {}, {}
            for ordinal, key in enumerate(keys):
                contract = contracts[key]
                selected, count = list(contract["modules"]), (7, 2, 1)[ordinal]
                modules = selected + ["P196.Synthetic.ForestSibling" + str(i)
                                      for i in range(count-len(selected))]
                identity = {"run_id": 100+ordinal, "job_id": 200+ordinal, "run_attempt": 1,
                            "head_sha": chr(97+ordinal)*40, "head_branch": "ci/synthetic-" + key}
                activation = {"commit": identity["head_sha"], "run_attempt": 1,
                              "ready_only_inverse": True, "workflow_hash_only_inverse": True}
                custody = {"commit": chr(100+ordinal)*40, "tree": chr(97+ordinal)*40,
                           "sole_parent": identity["head_sha"], "reference": "research/synthetic-" + key,
                           "prefix": "research/synthetic-" + key}
                contract.update(modules=selected, original_run=copy.deepcopy(identity),
                                run_id=identity["run_id"], job_id=identity["job_id"],
                                original_activation=copy.deepcopy(activation), subject_count=count,
                                restored_original_count=(26, 25, 23)[ordinal],
                                printed_axioms=(23, 6, 3)[ordinal])
                filenames = {field: actual_api["batches"][key][field] for field in
                             ("result_file", "authentication_file", "object_inventory_file", "publication_file")}
                subjects, authentication_rows, locator_rows = [], [], []
                for position, module in enumerate(modules):
                    source_pin = C.pin_bytes(("synthetic source only: " + module + "\n").encode())
                    object_pin = C.pin_bytes(("synthetic raw descriptor only: " + module + "\n").encode())
                    compressed = C.pin_bytes(("synthetic compressed descriptor, never decoded: " + module).encode())
                    process = {
                        "command": ["synthetic-lean", "-j1", "-o", "synthetic.olean",
                                    C.module_file(module, ".lean").as_posix()],
                        "returncode": 0, "termination": None, "wall_limit_seconds": 1200,
                        "address_space_limit_bytes": 6442450944, "elapsed_seconds": 0.125+position/1000,
                        "peak_rss_kib": 1024+position,
                        "stdout": C.pin_bytes(("synthetic permitted prints: " + module).encode()),
                        "stderr": C.pin_bytes(b"")}
                    if key == "forest7" and position == 0 and change in process_changes:
                        field, value = process_changes[change]
                        process[field] = copy.deepcopy(value)
                    print_count = (3, 4, 4, 3, 3, 3, 3)[position] if key == "forest7" else 3
                    axioms = [{"declaration": module.replace("P196.", "", 1) + ".synthetic_" + str(i),
                               "axioms": ["propext", "Quot.sound"]} for i in range(print_count)]
                    if key == "forest7" and position == 0:
                        if change == "coherent-disallowed-axiom":
                            axioms[0]["axioms"].append("sorryAx")
                        if change == "coherent-duplicate-declaration":
                            axioms[1]["declaration"] = axioms[0]["declaration"]
                        if change == "coherent-print-count":
                            axioms.pop()
                    subject = {"module": module, "source": source_pin, "source_git_blob": source_pin["git_blob"],
                               "source_changed": False, "status": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                               "prior_status": "NOT_INVOKED", "object": object_pin,
                               "retained_original_object": copy.deepcopy(object_pin),
                               "execution": process, "axioms": axioms}
                    if key == "forest7" and position == 0:
                        if change == "coherent-changed-source":
                            subject["source_changed"] = True
                        if change == "coherent-status":
                            subject["status"] = "UNKNOWN"
                    subjects.append(copy.deepcopy(subject))
                    authenticated = {
                        "module": module, "source": copy.deepcopy(source_pin),
                        "prior_status": subject["prior_status"], "stdout": copy.deepcopy(process["stdout"]),
                        "stderr": copy.deepcopy(process["stderr"]), "compressed": copy.deepcopy(compressed)}
                    if key == "forward_official":
                        authenticated.update(current_status=subject["status"],
                            original_execution=copy.deepcopy(process), printed_axioms=copy.deepcopy(axioms),
                            raw_object_declared=copy.deepcopy(object_pin))
                    else:
                        authenticated.update(original_status=subject["status"],
                            execution=copy.deepcopy(process), axioms=copy.deepcopy(axioms),
                            raw_object=copy.deepcopy(object_pin))
                    authentication_rows.append(authenticated)
                    retained_path = custody["prefix"] + "/objects/" + C.module_file(module, ".olean.gz").as_posix()
                    locator_rows.append({
                        "module": module, "source": copy.deepcopy(source_pin),
                        "raw_object": copy.deepcopy(object_pin), "compressed": copy.deepcopy(compressed),
                        "original_execution": copy.deepcopy(process), "printed_axioms": copy.deepcopy(axioms),
                        "retained_path": retained_path, "canonical_acceptance": False, "ledger_adoption": False})
                    if module in selected:
                        selected_rows[module] = {
                            "module": module, "source": copy.deepcopy(source_pin), "object": copy.deepcopy(object_pin),
                            "original_execution": copy.deepcopy(process), "printed_axioms": copy.deepcopy(axioms),
                            "qualification": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",
                            "transport": {"kind": "gzip", "pin": copy.deepcopy(compressed),
                                          "retained_commit": custody["commit"], "retained_path": retained_path}}
                result = {
                    "schema": contract["result_schema"], "status": contract["result_status"],
                    "subjects": subjects, "toolchain": copy.deepcopy(toolchain),
                    "activation": copy.deepcopy(activation), "official_subjects": count, "native_invocations": count,
                    "restored_original_count": contract["restored_original_count"],
                    "successful_subjects": list(modules), "verified_original_cohort": list(modules),
                    "old_source_compiles": 0, "old_proof_replays": 0, "old_kernel_object_keys_recomputed": 0,
                    "canonical_acceptance": False, "ledger_changed": False, "original_actions_artifact_downloads": 0}
                auth = {"schema": contract["authentication_schema"], "status": contract["authentication_status"],
                        "toolchain": copy.deepcopy(toolchain)}
                if key == "forest7":
                    auth.update(copy.deepcopy(identity))
                    auth.update(
                        original_toolchain=copy.deepcopy(toolchain), successful_originals=authentication_rows,
                        counts={"passed": 7, "invocations": 7, "failed": 0, "blocked": 0, "printed_axioms": 23},
                        new_native_invocations=0, old_proof_replays=0, raw_installations=0,
                        canonical_acceptance=False, ledger_adoption=False,
                        checks_total=113, checks=[{"pass": True, "synthetic": i} for i in range(113)])
                elif key == "local2":
                    auth.update(
                        identity=copy.deepcopy(identity), subjects=authentication_rows, checks=915, failures=0,
                        original_native_invocations=2, authentication_subject_invocations=0,
                        authentication_fixture_invocations=0, authentication_parser_reinvocations=0,
                        qualification={"new_raw_objects_installed": False,
                                       "canonical_acceptance": False, "ledger_adoption": False})
                else:
                    auth.update(
                        identity=copy.deepcopy(identity), subject=authentication_rows[0],
                        checks={"total": 576, "passed": 576, "failed": 0},
                        qualification={"unchanged_source_official_producer": "AUTHENTICATED",
                                       "old_historical_object_installed_in_this_job": False,
                                       "automatic_downstream_adoption": False, "accepted_dependency_recompiles": 0,
                                       "canonical_acceptance": False, "ledger_changed": False})
                locators = {"original_run": copy.deepcopy(identity), "objects": locator_rows}
                publication = {
                    "status": contract["publication_status"], "commit": custody["commit"],
                    "reference": custody["reference"], "tree": custody["tree"], "sole_parent": custody["sole_parent"],
                    "post_reference": {"object": {"sha": custody["commit"]}}}
                batch = {
                    "modules": selected, "original_run": copy.deepcopy(identity),
                    "original_subjects": copy.deepcopy(subjects), "original_toolchain": copy.deepcopy(toolchain),
                    **filenames, "custody": copy.deepcopy(custody)}
                batches[key] = batch
                documents[filenames["result_file"]] = result
                documents[filenames["authentication_file"]] = auth
                documents[filenames["object_inventory_file"]] = locators
                documents[filenames["publication_file"]] = publication
                sets[key] = {"result": result, "auth": auth, "locators": locators,
                             "publication": publication, "batch": batch, "contract": contract}
            forward_module = "P196.W20ScalarT240.ActualPrefixForward"
            forward_row = selected_rows[forward_module]
            historical = {
                "module": forward_module, "source": copy.deepcopy(forward_row["source"]),
                "object": copy.deepcopy(forward_row["object"]), "qualification": "ORIGINAL_QUALIFIED_PASS",
                "transport": {"kind": "envelope", "pin": C.pin_bytes(b"synthetic historical Forward envelope")}}
            qualified = {
                "module": forward_module, "source": copy.deepcopy(historical["source"]),
                "object": copy.deepcopy(historical["object"]), "original_status": "QUALIFIED_LOCAL_DIAGNOSTIC_ONLY",
                "runtime_provenance": "synthetic historical qualification, preserved",
                "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL",
                "official_acceptance": False, "canonical_acceptance": False, "ledger_adoption": False}
            comparison = {
                "status": "MATCH", "historical_raw_object": copy.deepcopy(historical["object"]),
                "new_official_raw_object": copy.deepcopy(forward_row["object"]),
                "source": copy.deepcopy(forward_row["source"]), "official_producer_authenticated": True,
                "producer_gap_resolved_for_identical_bytes": True, "automatic_downstream_adoption": False}
            sets["forward_official"]["result"]["historical_object_comparison"] = copy.deepcopy(comparison)
            sets["forward_official"]["auth"]["historical_object_comparison"] = copy.deepcopy(comparison)
            sets["forward_official"]["auth"]["historical_diagnostic"] = {
                "history": {"original_row": copy.deepcopy(historical),
                            "qualified_forward_original": copy.deepcopy(qualified)}}
            binding = {
                "historical_original_row": copy.deepcopy(historical),
                "current_official_original_row": copy.deepcopy(forward_row),
                "evidence": {"source_and_raw_identity_equal": True},
                "binding_rules": {"historical_records_rewritten": False, "automatic_global_adoption": False}}
            review = {
                "schema": "p196-forward-official-root-custody-and-binding-release-v1",
                "status": "RELEASED_EXACT_CUSTODY_PUBLICATION_AND_IDENTICAL_OBJECT_PROVENANCE",
                "candidate": forward_row["transport"]["retained_commit"],
                "exact_source": copy.deepcopy(forward_row["source"]), "exact_raw": copy.deepcopy(forward_row["object"]),
                "exact_compressed": copy.deepcopy(forward_row["transport"]["pin"]),
                "failed": 0, "historical_records_rewritten": False, "canonical_acceptance": False, "ledger_adoption": False}
            row_list = [copy.deepcopy(selected_rows[module]) for module in selected_modules]
            api = {
                "schema": "p196-fresh18-eleven-five-recent-originals-api-v1",
                "status": "EXACT_FIVE_PUBLISHED_ORIGINAL_METADATA_ROWS_RAW_VERIFICATION_PENDING",
                "counts": {"batches": 3, "complete_historical_subjects": 10, "selected_originals": 5,
                           "complete_historical_axiom_reports": 32, "selected_axiom_reports": 16, "metadata_files": 15},
                "raw_verification_completed": False, "new_source_compiles": 0, "old_proof_replays": 0,
                "original_payload_actions": 0, "canonical_acceptance": False, "ledger_adoption": False,
                "selected_modules": list(selected_modules), "batches": batches,
                "original_objects": copy.deepcopy(row_list)}
            manifest = {"selected_recent_modules": list(selected_modules),
                        "original_objects": copy.deepcopy(row_list), "qualified_forward_original": copy.deepcopy(qualified)}
            targets = {
                "forest_result": sets["forest7"]["result"], "forest_auth": sets["forest7"]["auth"],
                "forest_locators": sets["forest7"]["locators"], "forest_publication": sets["forest7"]["publication"],
                "local_auth": sets["local2"]["auth"], "forward_auth": sets["forward_official"]["auth"],
                "forward_result": sets["forward_official"]["result"],
                "binding": binding, "review": review, "api": api, "manifest": manifest}
            changes = {
                "manifest-selection": ("manifest", ("selected_recent_modules",), []),
                "manifest-originals": ("manifest", ("original_objects",), []),
                "manifest-original-source": ("manifest", ("original_objects", 0, "source", "bytes"), 1),
                "api-schema": ("api", ("schema",), "invalid"),
                "api-status": ("api", ("status",), "COMPLETE"),
                "api-counts": ("api", ("counts", "metadata_files"), 14),
                "api-raw-premature": ("api", ("raw_verification_completed",), True),
                "api-recompile": ("api", ("new_source_compiles",), 1),
                "api-replay": ("api", ("old_proof_replays",), 1),
                "api-payload": ("api", ("original_payload_actions",), 1),
                "api-canonical": ("api", ("canonical_acceptance",), True),
                "api-ledger": ("api", ("ledger_adoption",), True),
                "api-selection": ("api", ("selected_modules",), []),
                "api-batch-run": ("api", ("batches", "local2", "original_run", "job_id"), 999),
                "api-selected-modules": ("api", ("batches", "local2", "modules"), []),
                "binding-old-object": ("binding", ("historical_original_row", "object", "sha256"), "0"*64),
                "binding-new-object": ("binding", ("current_official_original_row", "object", "bytes"), 1),
                "binding-identity": ("binding", ("evidence", "source_and_raw_identity_equal"), False),
                "binding-rewrite": ("binding", ("binding_rules", "historical_records_rewritten"), True),
                "binding-global": ("binding", ("binding_rules", "automatic_global_adoption"), True),
                "review-schema": ("review", ("schema",), "invalid"),
                "review-release": ("review", ("status",), "PENDING"),
                "review-candidate": ("review", ("candidate",), "0"*40),
                "review-source": ("review", ("exact_source", "sha256"), "0"*64),
                "review-object": ("review", ("exact_raw", "bytes"), 1),
                "review-compressed": ("review", ("exact_compressed", "sha256"), "0"*64),
                "review-failure": ("review", ("failed",), 1),
                "review-history": ("review", ("historical_records_rewritten",), True),
                "review-canonical": ("review", ("canonical_acceptance",), True),
                "review-ledger": ("review", ("ledger_adoption",), True),
                "result-schema": ("forest_result", ("schema",), "invalid"),
                "result-status": ("forest_result", ("status",), "UNKNOWN"),
                "result-invocations": ("forest_result", ("native_invocations",), 8),
                "result-restored": ("forest_result", ("restored_original_count",), 27),
                "result-attempt": ("forest_result", ("activation", "run_attempt"), 2),
                "result-inverse": ("forest_result", ("activation", "ready_only_inverse"), False),
                "result-success": ("forest_result", ("successful_subjects",), []),
                "result-verified": ("forest_result", ("verified_original_cohort",), []),
                "result-recompile": ("forest_result", ("old_source_compiles",), 1),
                "result-replay": ("forest_result", ("old_proof_replays",), 1),
                "result-recompute": ("forest_result", ("old_kernel_object_keys_recomputed",), 1),
                "result-canonical": ("forest_result", ("canonical_acceptance",), True),
                "result-ledger": ("forest_result", ("ledger_changed",), True),
                "result-acquisition": ("forest_result", ("original_actions_artifact_downloads",), 1),
                "auth-schema": ("forest_auth", ("schema",), "invalid"),
                "auth-status": ("forest_auth", ("status",), "UNKNOWN"),
                "auth-run": ("forest_auth", ("run_id",), 999),
                "auth-check-count": ("forest_auth", ("checks_total",), 112),
                "auth-check-failed": ("forest_auth", ("checks", 0, "pass"), False),
                "auth-invocations": ("forest_auth", ("new_native_invocations",), 1),
                "auth-raw-install": ("forest_auth", ("raw_installations",), 1),
                "auth-original-cost": ("forest_auth", ("successful_originals", 0, "execution", "elapsed_seconds"), 0.9),
                "auth-original-output": ("forest_auth", ("successful_originals", 0, "stdout", "bytes"), 1),
                "auth-original-prior": ("forest_auth", ("successful_originals", 0, "prior_status"), "UNKNOWN"),
                "locator-run": ("forest_locators", ("original_run", "job_id"), 999),
                "locator-rows": ("forest_locators", ("objects",), []),
                "locator-source": ("forest_locators", ("objects", 0, "source", "sha256"), "0"*64),
                "locator-object": ("forest_locators", ("objects", 0, "raw_object", "bytes"), 1),
                "locator-compressed": ("forest_locators", ("objects", 0, "compressed", "sha256"), "0"*64),
                "locator-path": ("forest_locators", ("objects", 0, "retained_path"), "research/wrong"),
                "locator-canonical": ("forest_locators", ("objects", 0, "canonical_acceptance"), True),
                "publication-status": ("forest_publication", ("status",), "PENDING"),
                "publication-target": ("forest_publication", ("post_reference", "object", "sha"), "0"*40),
                "publication-tree": ("forest_publication", ("tree",), "0"*40),
                "publication-parent": ("forest_publication", ("sole_parent",), "0"*40),
                "local-check-count": ("local_auth", ("checks",), 914),
                "local-failure": ("local_auth", ("failures",), 1),
                "local-reparse": ("local_auth", ("authentication_parser_reinvocations",), 1),
                "local-installed": ("local_auth", ("qualification", "new_raw_objects_installed"), True),
                "local-canonical": ("local_auth", ("qualification", "canonical_acceptance"), True),
                "forward-check-count": ("forward_auth", ("checks", "passed"), 575),
                "forward-producer": ("forward_auth", ("qualification", "unchanged_source_official_producer"), "PENDING"),
                "forward-old-installed": ("forward_auth", ("qualification", "old_historical_object_installed_in_this_job"), True),
                "forward-recompile": ("forward_auth", ("qualification", "accepted_dependency_recompiles"), 1),
                "forward-auto-adoption": ("forward_auth", ("qualification", "automatic_downstream_adoption"), True),
                "forward-history": ("forward_auth", ("historical_diagnostic", "history", "original_row", "qualification"), "PROMOTED"),
                "forward-qualified-history": ("forward_auth", ("historical_diagnostic", "history", "qualified_forward_original", "official_acceptance"), True),
                "forward-comparison": ("forward_result", ("historical_object_comparison", "status"), "DIFFERENT"),
                "forward-mismatched-raw": ("forward_result", ("historical_object_comparison", "new_official_raw_object", "sha256"), "0"*64),
                "forward-source": ("forward_result", ("historical_object_comparison", "source", "sha256"), "0"*64),
            }
            if change in changes:
                target_name, path, replacement = changes[change]
                target = targets[target_name]
                for part in path[:-1]:
                    target = target[part]
                target[path[-1]] = copy.deepcopy(replacement)
            if change == "api-duplicate-row":
                api["original_objects"].append(copy.deepcopy(api["original_objects"][0]))
            if change == "auth-duplicate-row":
                sets["forest7"]["auth"]["successful_originals"].append(
                    copy.deepcopy(sets["forest7"]["auth"]["successful_originals"][0]))
            if change == "locator-duplicate-row":
                sets["forest7"]["locators"]["objects"].append(copy.deepcopy(sets["forest7"]["locators"]["objects"][0]))
            raw, pins = {}, {}
            first_result_file = batches["forest7"]["result_file"]
            def seal(name, document):
                data = (json.dumps(document, sort_keys=True, indent=2) + "\n").encode()
                if change == "duplicate-json" and name == first_result_file:
                    data = data[:-2] + b', "schema": "duplicate"}\n'
                raw[name], pins[name] = data, C.pin_bytes(data)
            for key in keys:
                bundle, batch = sets[key], batches[key]
                seal(batch["result_file"], bundle["result"])
                result_pin = pins[batch["result_file"]]
                result_field = "original_result" if key == "forest7" else "result"
                bundle["auth"][result_field] = copy.deepcopy(result_pin)
                seal(batch["authentication_file"], bundle["auth"])
                result_field = "original_result" if key == "forest7" else "source_result"
                auth_field = "metadata_authentication" if key == "forest7" else "source_authentication"
                bundle["locators"][result_field] = copy.deepcopy(result_pin)
                bundle["locators"][auth_field] = copy.deepcopy(pins[batch["authentication_file"]])
                seal(batch["object_inventory_file"], bundle["locators"])
                seal(batch["publication_file"], bundle["publication"])
            for name in C.RECENT_METADATA_BINDINGS:
                if name not in raw:
                    seal(name, {"synthetic_only": True, "metadata_name": name,
                                "qualification": "invented retained metadata; no payload"})
            self.assertEqual(set(raw), set(C.RECENT_METADATA_BINDINGS))
            metadata_bindings = {name: copy.deepcopy(pins[name]) for name in C.RECENT_METADATA_BINDINGS}
            if change == "unsafe-metadata-name":
                metadata_bindings["../escape.json"] = copy.deepcopy(pins[first_result_file])
            api["metadata_bindings"] = copy.deepcopy(metadata_bindings)
            seal("RECENT_ORIGINALS_API.json", api)
            seal("FORWARD_PROVENANCE_BINDING.json", binding)
            review["binding_proposal"] = copy.deepcopy(pins["FORWARD_PROVENANCE_BINDING.json"])
            seal("FORWARD_PROVENANCE_REVIEW.json", review)
            manifest["recent_originals_api"] = copy.deepcopy(pins["RECENT_ORIGINALS_API.json"])
            manifest["recent_metadata_bindings"] = copy.deepcopy(metadata_bindings)
            if change == "manifest-api-pin":
                manifest["recent_originals_api"]["sha256"] = "0"*64
            if change == "manifest-metadata-pin":
                manifest["recent_metadata_bindings"][first_result_file]["sha256"] = "0"*64
            if change == "raw-pin-corruption":
                raw[first_result_file] += b" "
            subjects = C.SUBJECTS
            if change == "subject-overlap":
                subjects = (*C.SUBJECTS, (selected_modules[0], row_list[0]["source"]["git_blob"]))
            all_changes = tuple(process_changes) + tuple(tool_changes) + (
                "coherent-disallowed-axiom", "coherent-duplicate-declaration", "coherent-print-count",
                "coherent-changed-source", "coherent-status") + tuple(changes) + (
                "api-duplicate-row", "auth-duplicate-row", "locator-duplicate-row",
                "unsafe-metadata-name", "duplicate-json", "manifest-api-pin",
                "manifest-metadata-pin", "raw-pin-corruption", "subject-overlap")
            constants = {
                "RECENT_ORIGINALS_API": pins["RECENT_ORIGINALS_API.json"],
                "RECENT_METADATA_BINDINGS": metadata_bindings,
                "SELECTED_RECENT_MODULES": tuple(selected_modules), "RECENT_BATCH_CONTRACT": contracts,
                "FORWARD_PROVENANCE_BINDING": pins["FORWARD_PROVENANCE_BINDING.json"],
                "FORWARD_PROVENANCE_REVIEW": pins["FORWARD_PROVENANCE_REVIEW.json"],
                "HISTORICAL_FORWARD_ROW": historical, "SUBJECTS": subjects}
            return {"manifest": manifest, "raw": raw, "constants": constants,
                    "rows": row_list, "changes": all_changes}

        def invoke(values, label, error=None, omit=None):
            gate, output = self.root / ("recent-gate-" + label), self.root / ("recent-output-" + label)
            gate.mkdir(parents=True)
            for name, data in values["raw"].items():
                self.assertEqual(Path(name).name, name)
                if name != omit:
                    (gate / name).write_bytes(data)
            before = copy.deepcopy(values)
            denied = AssertionError("synthetic recent metadata must not acquire, decode, install, or execute")
            with (
                mock.patch.multiple(C, **values["constants"]),
                mock.patch.object(C, "git_blob", side_effect=denied) as fetch_blob,
                mock.patch.object(C, "api_json", side_effect=denied) as fetch_api,
                mock.patch.object(C.urllib.request, "urlopen", side_effect=denied) as urlopen,
                mock.patch.object(C, "run_process", side_effect=denied) as process,
                mock.patch.object(C.subprocess, "Popen", side_effect=denied) as popen,
                mock.patch.object(C.subprocess, "run", side_effect=denied) as subprocess_run,
                mock.patch.object(C, "download_toolchain", side_effect=denied) as toolchain,
                mock.patch.object(C, "decode_object", side_effect=denied) as decode,
                mock.patch.object(C, "bounded_gzip", side_effect=denied) as bounded_gzip,
                mock.patch.object(C.gzip, "decompress", side_effect=denied) as decompress,
                mock.patch.object(C.tarfile, "open", side_effect=denied) as tar_open,
                mock.patch.object(C.zipfile, "ZipFile", side_effect=denied) as zip_open,
                mock.patch.object(C, "copy_original", side_effect=denied) as install,
                mock.patch.object(C, "restore_foundation", side_effect=denied) as restore,
            ):
                if error is None:
                    receipt = C.authenticate_recent_originals(values["manifest"], gate, output)
                else:
                    with self.assertRaises(error):
                        C.authenticate_recent_originals(values["manifest"], gate, output)
                    receipt = None
                for operation in (fetch_blob, fetch_api, urlopen, process, popen, subprocess_run,
                                  toolchain, decode, bounded_gzip, decompress, tar_open, zip_open,
                                  install, restore):
                    operation.assert_not_called()
            self.assertEqual(values, before)
            receipt_path = output / "RECENT_ORIGINAL_AUTHENTICATION.json"
            if error is None:
                self.assertEqual(C.strict_json(receipt_path.read_bytes()), receipt)
                retained = output / "recent-original-metadata"
                self.assertEqual({path.name for path in retained.iterdir()}, set(values["raw"]))
                for name, data in values["raw"].items():
                    self.assertEqual((retained / name).read_bytes(), data)
            else:
                self.assertFalse(receipt_path.exists())
            self.assertEqual(list(output.rglob("*.olean")), [])
            self.assertEqual(list(output.rglob("*.gz")), [])
            return receipt

        valid = prepared()
        receipt = invoke(valid, "valid")
        self.assertEqual(receipt["status"], "EXACT_FIVE_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING")
        self.assertEqual(receipt["selected_originals"], 5)
        self.assertEqual(receipt["historical_batch_subjects"], 10)
        self.assertEqual(receipt["new_compile_count"], 0)
        self.assertEqual(receipt["old_proof_replays"], 0)
        self.assertEqual(receipt["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")
        self.assertIs(receipt["canonical_acceptance"], False)
        self.assertIs(receipt["ledger_adoption"], False)
        self.assertEqual(receipt["api"], valid["constants"]["RECENT_ORIGINALS_API"])
        self.assertEqual(receipt["metadata_bindings"], valid["constants"]["RECENT_METADATA_BINDINGS"])
        self.assertEqual([row["module"] for row in receipt["objects"]], list(C.SELECTED_RECENT_MODULES))
        expected = {row["module"]: row for row in valid["rows"]}
        for row in receipt["objects"]:
            original = expected[row["module"]]
            for field in ("source", "object", "transport", "original_execution", "printed_axioms"):
                self.assertEqual(row[field], original[field])
            self.assertEqual(row["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")
        self.assertEqual(len(valid["changes"]), len(set(valid["changes"])))
        for number, change in enumerate(valid["changes"]):
            with self.subTest(recent_metadata_rejection=change):
                invoke(prepared(change), "rejected-" + str(number), RuntimeError)
        for number, name in enumerate(valid["raw"]):
            corrupted = prepared()
            corrupted["raw"][name] += b" "
            with self.subTest(recent_exact_file_pin=name):
                invoke(corrupted, "file-pin-" + str(number), RuntimeError)
            with self.subTest(recent_required_file=name):
                invoke(prepared(), "file-missing-" + str(number), FileNotFoundError, name)

    def test_38_core97_additions_and_current_original_projection(self):
        # Read only the exact staged JSON metadata; never open an original payload.
        frozen_manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        self.assertEqual(frozen_manifest["original_objects"], C.FINITE97_EXPECTED_ORIGINAL_ROWS)
        # The unchanged Core97 helper authenticates its complete historical eight-row projection.
        frozen_manifest["original_objects"] = copy.deepcopy(C.EXPECTED_ORIGINAL_ROWS)
        api_name = "CORE97_ADDITIONAL_ORIGINALS_API.json"
        api_raw = (HERE / api_name).read_bytes()
        C.verify_bytes(api_raw, C.CORE97_ADDITIONAL_ORIGINALS_API, "fixture additions API")
        frozen_api = C.strict_json(api_raw)
        frozen_raw, frozen_docs = {}, {}
        names = tuple(C.CORE97_ADDITIONAL_METADATA_BINDINGS)
        self.assertEqual(len(names), 12)
        for name in names:
            self.assertEqual(Path(name).name, name)
            data = (HERE / name).read_bytes()
            C.verify_bytes(data, C.CORE97_ADDITIONAL_METADATA_BINDINGS[name], "fixture metadata " + name)
            frozen_raw[name] = data
            frozen_docs[name] = C.strict_json(data)
        self.assertEqual(frozen_api["metadata_bindings"], C.CORE97_ADDITIONAL_METADATA_BINDINGS)
        self.assertEqual(frozen_manifest["additional_originals_api"], C.CORE97_ADDITIONAL_ORIGINALS_API)
        self.assertEqual(frozen_manifest["additional_originals"], C.CORE97_ADDITIONAL_ROWS)
        self.assertEqual(frozen_api["selected_modules"], list(C.CORE97_ADDITIONAL_MODULES))
        self.assertEqual(frozen_api["counts"], {
            "batches": 2, "complete_historical_subjects": 15,
            "complete_historical_invocations": 8, "successful_originals": 6,
            "failed_originals": 2, "blocked_originals": 7, "selected_originals": 2,
            "selected_printed_axioms": 10, "metadata_files": 12})
        self.assertEqual(frozen_manifest["current_recent_selection"], C.CORE97_CURRENT_RECENT_SELECTION)
        self.assertEqual(len(C.CORE97_ADDITIONAL_MODULES), 2)
        self.assertFalse(set(C.CORE97_ADDITIONAL_MODULES).intersection(dict(C.SUBJECTS)))
        keys = ("guard4", "small11")
        self.assertEqual(set(C.CORE97_ADDITIONAL_BATCHES), set(keys))
        self.assertEqual([C.CORE97_ADDITIONAL_BATCHES[k]["counts"]["subjects"] for k in keys], [4, 11])
        self.assertEqual([C.CORE97_ADDITIONAL_BATCHES[k]["counts"]["blocked"] for k in keys], [0, 7])

        process_changes = {
            "process-return": ("returncode", 1),
            "process-termination": ("termination", "synthetic timeout"),
            "process-wall": ("wall_limit_seconds", 1201),
            "process-memory": ("address_space_limit_bytes", 6442450945),
            "process-negative-cost": ("elapsed_seconds", -1),
            "process-excess-cost": ("elapsed_seconds", 1200.125),
            "process-rss": ("peak_rss_kib", 0),
            "process-threads": ("command", ["synthetic-lean", "-j2", "-o", "synthetic.olean", "wrong.lean"]),
            "process-path": ("command", ["synthetic-lean", "-j1", "-o", "synthetic.olean", "wrong.lean"])
        }

        def replace_exact(value, old, new):
            if value == old:
                return copy.deepcopy(new)
            if isinstance(value, dict):
                return {key: replace_exact(item, old, new) for key, item in value.items()}
            if isinstance(value, list):
                return [replace_exact(item, old, new) for item in value]
            return value

        def prepared(change=None):
            state = {"manifest": copy.deepcopy(frozen_manifest),
                     "api": copy.deepcopy(frozen_api), "docs": copy.deepcopy(frozen_docs),
                     "contracts": copy.deepcopy(C.CORE97_ADDITIONAL_BATCHES),
                     "expected_originals": copy.deepcopy(C.EXPECTED_ORIGINAL_ROWS)}
            batch = state["api"]["batches"]["guard4"]
            selected = batch["selected_modules"][0]
            subject = next(row for row in batch["original_subjects"] if row["module"] == selected)
            if change in process_changes:
                process = copy.deepcopy(subject["execution"])
                field, value = process_changes[change]
                process[field] = copy.deepcopy(value)
                state = replace_exact(state, subject["execution"], process)
            elif change in ("toolchain-version", "toolchain-asset", "toolchain-return", "toolchain-decompression"):
                before = batch["original_toolchain"]
                toolchain = copy.deepcopy(before)
                if change == "toolchain-version":
                    toolchain["version"] = "synthetic wrong version"
                elif change == "toolchain-asset":
                    toolchain["asset_id"] += 1
                elif change == "toolchain-return":
                    toolchain["version_process"]["returncode"] = 1
                else:
                    toolchain["decompression"]["termination"] = "synthetic interrupted decompression"
                state = replace_exact(state, before, toolchain)
            elif change in ("disallowed-axiom", "duplicate-print", "missing-print"):
                audit = copy.deepcopy(subject["axioms"])
                if change == "disallowed-axiom":
                    audit[0]["axioms"].append("sorryAx")
                elif change == "duplicate-print":
                    audit[1]["declaration"] = audit[0]["declaration"]
                else:
                    audit.pop()
                state = replace_exact(state, subject["axioms"], audit)
            elif change == "changed-source":
                altered = copy.deepcopy(subject)
                altered["source_changed"] = True
                state = replace_exact(state, subject, altered)
            elif change == "failed-record-success":
                failed = next(row for row in batch["original_subjects"]
                              if row["status"] == "OFFICIAL_COMPILE_FAILED")
                altered = copy.deepcopy(failed)
                altered["execution"]["returncode"] = 0
                altered["execution"]["termination"] = None
                state = replace_exact(state, failed, altered)
            elif change == "blocked-record-invoked":
                blocked = next(row for row in state["api"]["batches"]["small11"]["original_subjects"]
                               if row["status"] == "BLOCKED_BY_FAILED_SUBJECT")
                altered = copy.deepcopy(blocked)
                altered["execution"] = copy.deepcopy(subject["execution"])
                state = replace_exact(state, blocked, altered)
            manifest, api, docs = state["manifest"], state["api"], state["docs"]
            changes = {
                "guard-auth-schema": ("CORE97_GUARD4_AUTHENTICATION.json", ("schema",), "invalid"),
                "guard-auth-check": ("CORE97_GUARD4_AUTHENTICATION.json", ("checks", 0, "pass"), False),
                "guard-auth-count": ("CORE97_GUARD4_AUTHENTICATION.json", ("checks_total",), 233),
                "guard-auth-failure": ("CORE97_GUARD4_AUTHENTICATION.json", ("failures",), ["synthetic"]),
                "guard-auth-raw": ("CORE97_GUARD4_AUTHENTICATION.json", ("raw_identity_verified",), True),
                "guard-auth-decode": ("CORE97_GUARD4_AUTHENTICATION.json", ("raw_gzip_decodes",), 1),
                "guard-auth-install": ("CORE97_GUARD4_AUTHENTICATION.json", ("object_installations",), 1),
                "guard-auth-canonical": ("CORE97_GUARD4_AUTHENTICATION.json", ("canonical_acceptance",), True),
                "guard-auth-ledger": ("CORE97_GUARD4_AUTHENTICATION.json", ("ledger_adoption",), True),
                "guard-auth-prior-counter": ("CORE97_GUARD4_AUTHENTICATION.json", ("original_identity", "original_log_requests"), 1),
                "guard-auth-intake": ("CORE97_GUARD4_AUTHENTICATION.json", ("original_job_log_requests",), 2),
                "guard-auth-parser": ("CORE97_GUARD4_AUTHENTICATION.json", ("parser_factory_invocations",), 2),
                "guard-auth-inventory": ("CORE97_GUARD4_AUTHENTICATION.json", ("successful_subjects",), []),
                "guard-handoff-parent": ("CORE97_GUARD4_CUSTODY_HANDOFF.json", ("sole_parent",), "0"*40),
                "guard-handoff-count": ("CORE97_GUARD4_CUSTODY_HANDOFF.json", ("source_outcomes", "pass"), 4),
                "guard-handoff-raw": ("CORE97_GUARD4_CUSTODY_HANDOFF.json", ("raw_before_install_mandatory",), False),
                "guard-readback-status": ("CORE97_GUARD4_COMMITTED_READBACK.json", ("status",), "PENDING"),
                "guard-readback-tree": ("CORE97_GUARD4_COMMITTED_READBACK.json", ("commit", "tree", "sha"), "0"*40),
                "guard-readback-check": ("CORE97_GUARD4_COMMITTED_READBACK.json", ("readbacks", 0, "status"), "PENDING"),
                "guard-readback-install": ("CORE97_GUARD4_COMMITTED_READBACK.json", ("object_installations",), 1),
                "guard-review-status": ("CORE97_GUARD4_ROOT_RELEASE.json", ("status",), "PENDING"),
                "guard-review-check": ("CORE97_GUARD4_ROOT_RELEASE.json", ("checks", 0, "pass"), False),
                "guard-publication-status": ("CORE97_GUARD4_PUBLICATION.json", ("status",), "PENDING"),
                "guard-publication-target": ("CORE97_GUARD4_PUBLICATION.json", ("postread", "object", "sha"), "0"*40),
                "guard-publication-raw": ("CORE97_GUARD4_PUBLICATION.json", ("raw_identity_verified",), True),
                "guard-publication-counter": ("CORE97_GUARD4_PUBLICATION.json", ("identity_snapshot_clarification", "actual_completed_counters", "original_job_log_requests"), 2),
                "guard-locator-raw": ("CORE97_GUARD4_OBJECT_LOCATORS.json", ("objects", 0, "raw_identity_verified"), True),
                "guard-locator-install": ("CORE97_GUARD4_OBJECT_LOCATORS.json", ("objects", 0, "installed"), True),
                "guard-locator-source": ("CORE97_GUARD4_OBJECT_LOCATORS.json", ("objects", 0, "source", "bytes"), 1),
                "guard-locator-path": ("CORE97_GUARD4_OBJECT_LOCATORS.json", ("objects", 0, "compressed_path"), "research/other.gz"),
                "guard-record-raw-gate": ("CORE97_GUARD4_AUTHENTICATION.json", ("successful_subjects", 0, "raw_decode_identity_before_install_required"), False),
                "small-auth-schema": ("CORE97_SMALL11_AUTHENTICATION.json", ("schema",), "invalid"),
                "small-auth-count": ("CORE97_SMALL11_AUTHENTICATION.json", ("passed",), 279),
                "small-auth-check": ("CORE97_SMALL11_AUTHENTICATION.json", ("checks", 0, "pass"), False),
                "small-auth-failed": ("CORE97_SMALL11_AUTHENTICATION.json", ("failed",), ["synthetic"]),
                "small-auth-forward": ("CORE97_SMALL11_AUTHENTICATION.json", ("qualification", "current_forward_official_same_object_binding_preserved"), False),
                "small-auth-producer": ("CORE97_SMALL11_AUTHENTICATION.json", ("qualification", "official_lean_producer_authenticated"), False),
                "small-auth-payload": ("CORE97_SMALL11_AUTHENTICATION.json", ("payload_decode_performed",), True),
                "small-auth-raw": ("CORE97_SMALL11_AUTHENTICATION.json", ("raw_object_decode_performed",), True),
                "small-auth-replay": ("CORE97_SMALL11_AUTHENTICATION.json", ("old_proof_replays",), 1),
                "small-auth-blocked-loss": ("CORE97_SMALL11_AUTHENTICATION.json", ("blocked_subjects",), []),
                "small-auth-failed-loss": ("CORE97_SMALL11_AUTHENTICATION.json", ("failed_subjects",), []),
                "small-review-status": ("CORE97_SMALL11_ROOT_RELEASE.json", ("status",), "PENDING"),
                "small-review-native": ("CORE97_SMALL11_ROOT_RELEASE.json", ("native_invocations_authorized_here",), 1),
                "small-publication-status": ("CORE97_SMALL11_REFERENCE.json", ("status",), "PENDING"),
                "small-publication-target": ("CORE97_SMALL11_REFERENCE.json", ("observed_ref", "object", "sha"), "0"*40),
                "small-publication-request": ("CORE97_SMALL11_REFERENCE.json", ("original_endpoint_requests",), 1),
                "small-publication-native": ("CORE97_SMALL11_REFERENCE.json", ("source_or_native_invocations",), 1),
                "small-locator-custody": ("CORE97_SMALL11_OBJECT_LOCATORS.json", ("commit",), "0"*40),
                "small-locator-base64": ("CORE97_SMALL11_OBJECT_LOCATORS.json", ("objects", 0, "compressed_git_readback"), "PENDING"),
                "small-locator-raw-gate": ("CORE97_SMALL11_OBJECT_LOCATORS.json", ("objects", 0, "raw_decode_and_identity_verification"), "COMPLETE"),
                "small-locator-canonical": ("CORE97_SMALL11_OBJECT_LOCATORS.json", ("objects", 0, "canonical_acceptance"), True)
            }
            if change in changes:
                name, path, value = changes[change]
                target = docs[name]
                for key in path[:-1]:
                    target = target[key]
                target[path[-1]] = copy.deepcopy(value)
            api_changes = {
                "api-schema": ("schema", "invalid"),
                "api-status": ("status", "PENDING"),
                "api-raw": ("raw_verification_completed", True),
                "api-mandatory": ("raw_before_install_mandatory", False),
                "api-request": ("new_original_requests", 1),
                "api-payload": ("payload_actions", 1),
                "api-compile": ("old_source_compiles", 1),
                "api-replay": ("old_proof_replays", 1),
                "api-canonical": ("canonical_acceptance", True),
                "api-ledger": ("ledger_adoption", True)
            }
            if change in api_changes:
                field, value = api_changes[change]
                api[field] = value
            if change == "api-historical-count":
                api["counts"]["complete_historical_subjects"] = 14
            if change == "api-history-outcome-count":
                api["counts"]["blocked_originals"] = 6
            if change == "api-selected-count":
                api["counts"]["selected_originals"] = 3
            if change == "api-selected-modules":
                api["selected_modules"] = []
            if change == "current-duplicate":
                manifest["original_objects"].append(copy.deepcopy(manifest["original_objects"][0]))
            if change == "current-addition-source":
                row = next(row for row in manifest["original_objects"]
                           if row["module"] == C.CORE97_ADDITIONAL_MODULES[0])
                row["source"]["sha256"] = "0"*64

            # Repin metadata in dependency order. This creates only synthetic JSON;
            # no compressed member or raw object is fetched, decoded or installed.
            raw, pins = {}, {}
            order = (
                "CORE97_GUARD4_RESULT.json", "CORE97_GUARD4_AUTHENTICATION.json",
                "CORE97_GUARD4_OBJECT_LOCATORS.json", "CORE97_GUARD4_COMMITTED_READBACK.json",
                "CORE97_GUARD4_CUSTODY_HANDOFF.json", "CORE97_GUARD4_ROOT_RELEASE.json",
                "CORE97_GUARD4_PUBLICATION.json", "CORE97_SMALL11_RESULT.json",
                "CORE97_SMALL11_AUTHENTICATION.json", "CORE97_SMALL11_OBJECT_LOCATORS.json",
                "CORE97_SMALL11_ROOT_RELEASE.json", "CORE97_SMALL11_REFERENCE.json")
            for name in order:
                data = (json.dumps(state["docs"][name], sort_keys=True, indent=2) + "\n").encode()
                pin = C.pin_bytes(data)
                state = replace_exact(state, C.CORE97_ADDITIONAL_METADATA_BINDINGS[name], pin)
                raw[name], pins[name] = data, pin
            manifest, api = state["manifest"], state["api"]
            api["metadata_bindings"] = copy.deepcopy(pins)
            manifest["additional_metadata_bindings"] = copy.deepcopy(pins)
            api_data = (json.dumps(api, sort_keys=True, indent=2) + "\n").encode()
            api_pin = C.pin_bytes(api_data)
            manifest["additional_originals_api"] = api_pin
            raw[api_name] = api_data
            if change == "manifest-api-pin":
                manifest["additional_originals_api"] = dict(api_pin, sha256="0"*64)
            if change == "manifest-binding":
                manifest["additional_metadata_bindings"][names[0]] = dict(pins[names[0]], sha256="0"*64)
            if change == "manifest-selection":
                manifest["selected_additional_modules"] = []
            if change == "api-file-corruption":
                raw[api_name] += b" "
            if change == "duplicate-json":
                raw[api_name] = api_data[:-2] + b', "schema": "duplicate"}\n'
                api_pin = C.pin_bytes(raw[api_name])
                manifest["additional_originals_api"] = api_pin
            subjects = C.SUBJECTS
            if change == "subject-overlap":
                subjects = (*C.SUBJECTS, (C.CORE97_ADDITIONAL_MODULES[0], "0"*40))
            selection = copy.deepcopy(manifest["current_recent_selection"])
            inherited_map = {row["module"]: row for row in manifest["original_objects"] +
                             selection["metadata_only_rows"]}
            inherited = {"objects": [
                {"module": module, "source": copy.deepcopy(inherited_map[module]["source"]),
                 "object": copy.deepcopy(inherited_map[module]["object"]),
                 "transport": copy.deepcopy(inherited_map[module]["transport"]),
                 "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL"}
                for module in C.SELECTED_RECENT_MODULES]}
            if change == "wrapper-inherited-order":
                inherited["objects"][:2] = inherited["objects"][1::-1]
            if change == "wrapper-inherited-source":
                inherited["objects"][0]["source"]["sha256"] = "0"*64
            if change == "wrapper-inherited-raw":
                inherited["objects"][0]["raw_decode_and_identity_verification"] = "COMPLETE"
            if change == "wrapper-historical-selection":
                selection["historical_api_modules"] = []
            if change == "wrapper-history-restoration":
                selection["metadata_only_rows_never_restored"] = False
            if change == "wrapper-current-order":
                selection["current_modules"] = list(reversed(selection["current_modules"]))
            manifest["current_recent_selection"] = copy.deepcopy(selection)
            rejects = tuple(process_changes) + (
                "toolchain-version", "toolchain-asset", "toolchain-return", "toolchain-decompression",
                "disallowed-axiom", "duplicate-print", "missing-print", "changed-source",
                "failed-record-success", "blocked-record-invoked") + tuple(changes) + tuple(api_changes) + (
                "api-historical-count", "api-history-outcome-count", "api-selected-count", "api-selected-modules",
                "current-duplicate", "current-addition-source", "manifest-api-pin", "manifest-binding",
                "manifest-selection", "api-file-corruption", "duplicate-json", "subject-overlap")
            return {"manifest": manifest, "api_pin": api_pin, "bindings": pins, "raw": raw,
                    "rows": api["original_objects"], "contracts": state["contracts"],
                    "expected_originals": state["expected_originals"], "subjects": subjects,
                    "selection": selection, "inherited": inherited, "rejects": rejects}

        def invoke(values, label, error=None, omit=None, wrapper=False):
            gate, output = self.root / ("core97-gate-" + label), self.root / ("core97-output-" + label)
            gate.mkdir(parents=True)
            for name, data in values["raw"].items():
                if name != omit:
                    self.assertEqual(Path(name).name, name)
                    (gate / name).write_bytes(data)
            before = copy.deepcopy(values)
            denied = AssertionError("Core97 metadata fixtures must not acquire, decode, install, or execute")
            def inherited_only(manifest, actual_gate, actual_output):
                self.assertTrue(wrapper)
                self.assertEqual(actual_gate, gate)
                self.assertEqual(actual_output, output)
                expected = dict(values["manifest"])
                expected["original_objects"] = list(values["manifest"]["original_objects"]) + \
                    values["selection"]["metadata_only_rows"]
                self.assertEqual(manifest, expected)
                return copy.deepcopy(values["inherited"])
            with (
                mock.patch.multiple(C,
                    CORE97_ADDITIONAL_ORIGINALS_API=values["api_pin"],
                    CORE97_ADDITIONAL_METADATA_BINDINGS=values["bindings"],
                    CORE97_ADDITIONAL_ROWS=values["rows"],
                    CORE97_ADDITIONAL_BATCHES=values["contracts"],
                    CORE97_CURRENT_RECENT_SELECTION=values["selection"],
                    EXPECTED_ORIGINAL_ROWS=values["expected_originals"],
                    SUBJECTS=values["subjects"]),
                mock.patch.object(C, "authenticate_recent_originals", side_effect=inherited_only) as inherited_auth,
                mock.patch.object(C, "git_blob", side_effect=denied) as fetch_blob,
                mock.patch.object(C, "api_json", side_effect=denied) as fetch_api,
                mock.patch.object(C.urllib.request, "urlopen", side_effect=denied) as urlopen,
                mock.patch.object(C, "run_process", side_effect=denied) as process,
                mock.patch.object(C.subprocess, "Popen", side_effect=denied) as popen,
                mock.patch.object(C.subprocess, "run", side_effect=denied) as subprocess_run,
                mock.patch.object(C, "download_toolchain", side_effect=denied) as toolchain,
                mock.patch.object(C, "decode_object", side_effect=denied) as decode,
                mock.patch.object(C, "bounded_gzip", side_effect=denied) as bounded_gzip,
                mock.patch.object(C.gzip, "decompress", side_effect=denied) as decompress,
                mock.patch.object(C.tarfile, "open", side_effect=denied) as tar_open,
                mock.patch.object(C.zipfile, "ZipFile", side_effect=denied) as zip_open,
                mock.patch.object(C, "copy_original", side_effect=denied) as install,
                mock.patch.object(C, "restore_foundation", side_effect=denied) as restore,
            ):
                action = C.authenticate_core97_originals if wrapper else C.authenticate_core97_additions
                if error is None:
                    receipt = action(values["manifest"], gate, output)
                else:
                    with self.assertRaises(error):
                        action(values["manifest"], gate, output)
                    receipt = None
                for operation in (fetch_blob, fetch_api, urlopen, process, popen, subprocess_run,
                                  toolchain, decode, bounded_gzip, decompress, tar_open, zip_open,
                                  install, restore):
                    operation.assert_not_called()
                if wrapper and error is None:
                    inherited_auth.assert_called_once()
                elif not wrapper:
                    inherited_auth.assert_not_called()
            self.assertEqual(values, before)
            final_name = "RECENT_ORIGINAL_AUTHENTICATION.json" if wrapper else \
                "CORE97_ADDITIONAL_ORIGINAL_AUTHENTICATION.json"
            receipt_path = output / final_name
            if error is None:
                self.assertEqual(C.strict_json(receipt_path.read_bytes()), receipt)
                retained = output / "core97-additional-original-metadata"
                self.assertEqual({path.name for path in retained.iterdir()}, set(names) | {api_name})
                for name, data in values["raw"].items():
                    self.assertEqual((retained / name).read_bytes(), data)
                if wrapper:
                    historical_path = output / "HISTORICAL_RECENT_METADATA_AUTHENTICATION.json"
                    self.assertEqual(C.strict_json(historical_path.read_bytes()), values["inherited"])
            else:
                self.assertFalse(receipt_path.exists())
            self.assertEqual(list(output.rglob("*.olean")), [])
            self.assertEqual(list(output.rglob("*.gz")), [])
            return receipt

        valid = prepared()
        receipt = invoke(valid, "valid")
        self.assertEqual(receipt["status"], "TWO_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING")
        self.assertEqual(receipt["complete_historical_subjects"], 15)
        self.assertEqual(receipt["selected_originals"], 2)
        self.assertEqual(receipt["historical_outcomes"], {"pass": 6, "failed": 2, "blocked": 7})
        self.assertEqual(receipt["api"], valid["api_pin"])
        self.assertEqual(receipt["metadata_bindings"], valid["bindings"])
        self.assertEqual([row["module"] for row in receipt["objects"]], list(C.CORE97_ADDITIONAL_MODULES))
        self.assertEqual(sum(len(row["printed_axioms"]) for row in receipt["objects"]), 10)
        for result_row, source_row in zip(receipt["objects"], valid["rows"]):
            for field in ("source", "object", "transport", "original_execution", "printed_axioms"):
                self.assertEqual(result_row[field], source_row[field])
            self.assertEqual(result_row["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")
        self.assertEqual(receipt["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")
        self.assertEqual(receipt["source_or_native_invocations"], 0)
        self.assertIs(receipt["canonical_acceptance"], False)
        self.assertIs(receipt["ledger_adoption"], False)
        self.assertEqual(len(valid["rejects"]), len(set(valid["rejects"])))
        for index, change in enumerate(valid["rejects"]):
            with self.subTest(core97_metadata_rejection=change):
                invoke(prepared(change), "rejected-" + str(index), RuntimeError)
        for index, name in enumerate((api_name, *names)):
            corrupt = prepared()
            corrupt["raw"][name] += b" "
            with self.subTest(core97_exact_file_pin=name):
                invoke(corrupt, "pin-" + str(index), RuntimeError)
            with self.subTest(core97_required_file=name):
                invoke(prepared(), "missing-" + str(index), FileNotFoundError, name)

        current = invoke(prepared(), "wrapper-valid", wrapper=True)
        self.assertEqual(current["status"], "FIVE_CURRENT_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING")
        self.assertEqual(current["selected_originals"], 5)
        self.assertEqual([row["module"] for row in current["objects"]],
                         C.CORE97_CURRENT_RECENT_SELECTION["current_modules"])
        self.assertEqual(current["historical_only_modules"],
                         C.CORE97_CURRENT_RECENT_SELECTION["metadata_only_modules"])
        self.assertFalse(set(current["historical_only_modules"]) &
                         {row["module"] for row in current["objects"]})
        self.assertIs(current["historical_only_payloads_restored"], False)
        self.assertEqual(current["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")
        self.assertEqual(current["source_or_native_invocations"], 0)
        self.assertIs(current["canonical_acceptance"], False)
        self.assertIs(current["ledger_adoption"], False)
        self.assertEqual(current["historical_recent_metadata_authentication"], prepared()["inherited"])
        self.assertEqual(current["additional_pre_install_metadata_authentication"], receipt)
        wrapper_changes = ("wrapper-inherited-order", "wrapper-inherited-source", "wrapper-inherited-raw",
                           "wrapper-historical-selection", "wrapper-history-restoration", "wrapper-current-order")
        for index, change in enumerate(wrapper_changes):
            with self.subTest(core97_wrapper_rejection=change):
                invoke(prepared(change), "wrapper-reject-" + str(index), RuntimeError, wrapper=True)


    def test_39_finite97_three_current_originals_and_full_projection(self):
        # All files below are pinned JSON metadata. No payload or original endpoint is accessed.
        frozen_manifest = C.strict_json((HERE / "RESTORATION.json").read_bytes())
        api_name = "FINITE97_CURRENT_ORIGINALS_API.json"
        api_raw = (HERE / api_name).read_bytes()
        C.verify_bytes(api_raw, C.FINITE97_CURRENT_ORIGINALS_API, "fixture finite97 API")
        frozen_api = C.strict_json(api_raw)
        names = tuple(C.FINITE97_CURRENT_METADATA_BINDINGS)
        guard_names = ("CORE97_GUARD4_RESULT.json", "CORE97_GUARD4_AUTHENTICATION.json",
                       "CORE97_GUARD4_OBJECT_LOCATORS.json")
        frozen_raw, frozen_docs = {api_name: api_raw}, {}
        for name in names + guard_names:
            expected = (C.FINITE97_CURRENT_METADATA_BINDINGS[name] if name in names
                        else C.CORE97_ADDITIONAL_METADATA_BINDINGS[name])
            self.assertEqual(Path(name).name, name)
            data = (HERE / name).read_bytes()
            C.verify_bytes(data, expected, "fixture finite97 staged " + name)
            frozen_raw[name] = data
            frozen_docs[name] = C.strict_json(data)
        self.assertEqual(len(names), 9)
        self.assertEqual(len(frozen_raw), 13)
        self.assertEqual(frozen_manifest["original_objects"], C.FINITE97_EXPECTED_ORIGINAL_ROWS)
        self.assertEqual(frozen_api["original_objects"], C.FINITE97_CURRENT_ROWS)
        self.assertEqual(frozen_api["batches"], frozen_manifest["prior_finite97_current_verifications"])
        self.assertEqual(frozen_api["counts"], C.FINITE97_CURRENT_COUNTS)
        self.assertEqual(len(C.EXPECTED_ORIGINAL_ROWS), 8)
        self.assertEqual(len(C.FINITE97_EXPECTED_ORIGINAL_ROWS), 11)
        self.assertEqual(len(C.FINITE97_CURRENT_MODULES), 3)
        self.assertEqual(frozen_api["counts"]["complete_historical_subjects"], 6)
        self.assertEqual(frozen_api["counts"]["historical_pass"], 5)
        self.assertEqual(frozen_api["counts"]["historical_failed"], 1)
        self.assertEqual(frozen_api["counts"]["historical_blocked"], 0)
        self.assertEqual(sum(len(row["printed_axioms"]) for row in C.FINITE97_CURRENT_ROWS), 4)
        self.assertFalse(set(C.FINITE97_CURRENT_MODULES).intersection(dict(C.SUBJECTS)))

        def replace_exact(value, old, new):
            if value == old:
                return copy.deepcopy(new)
            if isinstance(value, dict):
                return {key: replace_exact(item, old, new) for key, item in value.items()}
            if isinstance(value, list):
                return [replace_exact(item, old, new) for item in value]
            if isinstance(value, tuple):
                return tuple(replace_exact(item, old, new) for item in value)
            return value

        constant_names = ("FINITE97_CURRENT_ORIGINALS_API", "FINITE97_CURRENT_METADATA_BINDINGS",
                          "FINITE97_CURRENT_MODULES", "FINITE97_CURRENT_ROWS",
                          "FINITE97_EXPECTED_ORIGINAL_ROWS", "EXPECTED_ORIGINAL_ROWS",
                          "FINITE97_CURRENT_COUNTS", "FINITE97_CORE97_SUBJECTS",
                          "FINITE97_CORE97_ACTIVATION", "FINITE97_CORE97_TOOLCHAIN",
                          "FINITE97_CORE97_IDENTITY", "FINITE97_CORE97_CUSTODY",
                          "CORE97_ADDITIONAL_METADATA_BINDINGS", "SUBJECTS")
        mutations = {
            "result-status": ("FINITE97_CORE97_RESULT.json", ("status",), "PENDING"),
            "result-count": ("FINITE97_CORE97_RESULT.json", ("native_invocations",), 1),
            "result-replay": ("FINITE97_CORE97_RESULT.json", ("old_proof_replays",), 1),
            "result-canonical": ("FINITE97_CORE97_RESULT.json", ("canonical_acceptance",), True),
            "auth-status": ("FINITE97_CORE97_AUTHENTICATION.json", ("status",), "PENDING"),
            "auth-check-count": ("FINITE97_CORE97_AUTHENTICATION.json", ("checks",), 204),
            "auth-intake": ("FINITE97_CORE97_AUTHENTICATION.json", ("original_log_requests",), 2),
            "auth-parser": ("FINITE97_CORE97_AUTHENTICATION.json", ("parser_invocations",), 2),
            "auth-raw-decode": ("FINITE97_CORE97_AUTHENTICATION.json", ("raw_gzip_decodes",), 1),
            "comparison-check": ("FINITE97_CORE97_AUTHENTICATION_COMPARISON.json", ("checks", 0, "pass"), False),
            "comparison-failure": ("FINITE97_CORE97_AUTHENTICATION_COMPARISON.json", ("failures",), ["synthetic"]),
            "locators-raw": ("FINITE97_CORE97_OBJECT_LOCATORS.json", ("raw_identity_verified",), True),
            "locators-install": ("FINITE97_CORE97_OBJECT_LOCATORS.json", ("raw_installations",), 1),
            "handoff-parent": ("FINITE97_CORE97_CUSTODY_HANDOFF.json", ("sole_parent",), "0"*40),
            "handoff-install": ("FINITE97_CORE97_CUSTODY_HANDOFF.json", ("raw_installations",), 1),
            "readback-status": ("FINITE97_CORE97_COMMITTED_READBACKS.json", ("files", 0, "status"), "PENDING"),
            "readback-target": ("FINITE97_CORE97_COMMITTED_READBACKS.json", ("files", 0, "ref"), "0"*40),
            "release-status": ("FINITE97_CORE97_ROOT_RELEASE.json", ("status",), "PENDING"),
            "release-count": ("FINITE97_CORE97_ROOT_RELEASE.json", ("checks",), 89),
            "release-failure": ("FINITE97_CORE97_ROOT_RELEASE.json", ("failures",), 1),
            "publication-status": ("FINITE97_CORE97_PUBLICATION.json", ("status",), "PENDING"),
            "publication-target": ("FINITE97_CORE97_PUBLICATION.json", ("postread", "object", "sha"), "0"*40),
            "publication-force": ("FINITE97_CORE97_PUBLICATION.json", ("force",), True),
            "publication-count": ("FINITE97_CORE97_PUBLICATION.json", ("create_calls",), 2),
            "publication-raw-gate": ("FINITE97_CORE97_PUBLICATION.json", ("raw_before_install_mandatory",), False),
            "publication-canonical": ("FINITE97_CORE97_PUBLICATION.json", ("canonical_acceptance",), True),
            "prior-foundation": ("FINITE97_CORE97_SOURCE_RESTORATION.json", ("foundation_bundle", "selected", 0, "object", "bytes"), 1),
            "prior-limits": ("FINITE97_CORE97_SOURCE_RESTORATION.json", ("limits", "per_subject_wall_seconds"), 1201),
        }
        process_mutations = {
            "coherent-process-return": ("returncode", 1),
            "coherent-process-termination": ("termination", "synthetic timeout"),
            "coherent-process-wall": ("wall_limit_seconds", 1201),
            "coherent-process-memory": ("address_space_limit_bytes", 6442450945),
            "coherent-process-negative-cost": ("elapsed_seconds", -1),
            "coherent-process-excess-cost": ("elapsed_seconds", 1200.125),
            "coherent-process-rss": ("peak_rss_kib", 0),
        }
        api_mutations = {"api-schema": ("schema", "invalid"), "api-status": ("status", "PENDING"),
                         "api-raw": ("raw_verification_completed", True),
                         "api-mandatory": ("raw_before_install_mandatory", False),
                         "api-canonical": ("canonical_acceptance", True),
                         "api-ledger": ("ledger_adoption", True)}

        def prepared(change=None, repin=False):
            state = {"manifest": copy.deepcopy(frozen_manifest), "api": copy.deepcopy(frozen_api),
                     "docs": copy.deepcopy(frozen_docs),
                     "constants": {name: copy.deepcopy(getattr(C, name)) for name in constant_names}}
            if change in mutations:
                name, path, value = mutations[change]
                target = state["docs"][name]
                for key in path[:-1]:
                    target = target[key]
                target[path[-1]] = copy.deepcopy(value)
            if change in process_mutations:
                subject = state["docs"]["FINITE97_CORE97_RESULT.json"]["subjects"][0]
                old_process = copy.deepcopy(subject["execution"])
                new_process = copy.deepcopy(old_process)
                field, value = process_mutations[change]
                new_process[field] = value
                state = replace_exact(state, old_process, new_process)
            if change == "coherent-disallowed-axiom":
                old_audit = copy.deepcopy(state["docs"]["FINITE97_CORE97_RESULT.json"]["subjects"][0]["axioms"])
                new_audit = copy.deepcopy(old_audit)
                new_audit[0]["axioms"].append("sorryAx")
                state = replace_exact(state, old_audit, new_audit)
            if change == "coherent-current-raw-verified":
                old_row = copy.deepcopy(state["constants"]["FINITE97_CURRENT_ROWS"][1])
                new_row = dict(copy.deepcopy(old_row), raw_identity_verified=True)
                state = replace_exact(state, old_row, new_row)
            if change in api_mutations:
                field, value = api_mutations[change]
                state["api"][field] = value
            if change == "api-count":
                state["api"]["counts"]["selected_originals"] = 4
            if change == "api-history":
                state["api"]["batches"]["core97"]["counts"]["failed"] = 1
            if change == "current-duplicate":
                state["manifest"]["original_objects"].append(copy.deepcopy(state["manifest"]["original_objects"][-1]))
            if change == "current-missing":
                state["manifest"]["original_objects"].pop()
            if change == "current-source":
                state["manifest"]["original_objects"][-1]["source"]["sha256"] = "0"*64
            if change == "current-selection":
                state["manifest"]["selected_finite97_current_modules"] = []
            if change == "subject-overlap":
                state["constants"]["SUBJECTS"] = (*C.SUBJECTS, (C.FINITE97_CURRENT_MODULES[0], "0"*40))
            if change == "guard-data-object":
                module = C.FINITE97_CURRENT_MODULES[0]
                row = next(item for item in state["docs"]["CORE97_GUARD4_OBJECT_LOCATORS.json"]["objects"]
                           if item["module"] == module)
                row["raw_object"]["bytes"] += 1
            if change == "guard-data-audit":
                module = C.FINITE97_CURRENT_MODULES[0]
                row = next(item for item in state["docs"]["CORE97_GUARD4_RESULT.json"]["subjects"]
                           if item["module"] == module)
                row["axioms"] = [{"declaration": "Synthetic.extra", "axioms": []}]
            raw = dict(frozen_raw)
            if change is not None or repin:
                order = ("FINITE97_CORE97_SOURCE_RESTORATION.json", "FINITE97_CORE97_RESULT.json",
                         "FINITE97_CORE97_AUTHENTICATION_COMPARISON.json", "FINITE97_CORE97_AUTHENTICATION.json",
                         "FINITE97_CORE97_OBJECT_LOCATORS.json", "FINITE97_CORE97_COMMITTED_READBACKS.json",
                         "FINITE97_CORE97_CUSTODY_HANDOFF.json", "FINITE97_CORE97_ROOT_RELEASE.json",
                         "FINITE97_CORE97_PUBLICATION.json") + guard_names
                for name in order:
                    data = (json.dumps(state["docs"][name], sort_keys=True, indent=2) + "\n").encode()
                    pin = C.pin_bytes(data)
                    mapping = (state["constants"]["FINITE97_CURRENT_METADATA_BINDINGS"] if name in names
                               else state["constants"]["CORE97_ADDITIONAL_METADATA_BINDINGS"])
                    state = replace_exact(state, mapping[name], pin)
                    raw[name] = data
                api_data = (json.dumps(state["api"], sort_keys=True, indent=2) + "\n").encode()
                api_pin = C.pin_bytes(api_data)
                state["constants"]["FINITE97_CURRENT_ORIGINALS_API"] = api_pin
                state["manifest"]["finite97_current_originals_api"] = api_pin
                raw[api_name] = api_data
            if change == "manifest-api-pin":
                state["manifest"]["finite97_current_originals_api"]["sha256"] = "0"*64
            if change == "manifest-metadata-pin":
                state["manifest"]["finite97_current_metadata_bindings"][names[0]]["sha256"] = "0"*64
            if change == "duplicate-json":
                raw[api_name] = raw[api_name][:-2] + b', "schema": "duplicate"}\n'
                pin = C.pin_bytes(raw[api_name])
                state["constants"]["FINITE97_CURRENT_ORIGINALS_API"] = pin
                state["manifest"]["finite97_current_originals_api"] = pin
            old_rows = {row["module"]: row for row in state["constants"]["EXPECTED_ORIGINAL_ROWS"]}
            inherited = {
                "status": "FIVE_CURRENT_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING",
                "selected_originals": 5,
                "objects": [{"module": module, "source": copy.deepcopy(old_rows[module]["source"]),
                             "object": copy.deepcopy(old_rows[module]["object"]),
                             "transport": copy.deepcopy(old_rows[module]["transport"]),
                             "raw_decode_and_identity_verification": "REQUIRED_BEFORE_INSTALL"}
                            for module in C.CORE97_CURRENT_RECENT_SELECTION["current_modules"]],
                "historical_only_modules": list(C.CORE97_CURRENT_RECENT_SELECTION["metadata_only_modules"]),
                "historical_only_payloads_restored": False,
                "additional_pre_install_metadata_authentication": {
                    "status": "TWO_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING"}}
            if change == "inherited-source":
                inherited["objects"][0]["source"]["sha256"] = "0"*64
            if change == "inherited-raw":
                inherited["objects"][0]["raw_decode_and_identity_verification"] = "COMPLETE"
            if change == "inherited-history-installed":
                inherited["historical_only_payloads_restored"] = True
            return {"manifest": state["manifest"], "constants": state["constants"],
                    "raw": raw, "inherited": inherited}

        def invoke(values, label, error=None, omit=None):
            gate, output = self.root / ("finite97-gate-" + label), self.root / ("finite97-output-" + label)
            gate.mkdir(parents=True)
            for name, data in values["raw"].items():
                if name != omit:
                    self.assertEqual(Path(name).name, name)
                    (gate / name).write_bytes(data)
            before = copy.deepcopy(values)
            denied = AssertionError("finite97 fixtures must not acquire, decode, install or execute")
            def inherited_only(manifest, actual_gate, actual_output):
                self.assertEqual(actual_gate, gate)
                self.assertEqual(actual_output, output)
                expected = dict(values["manifest"])
                expected["original_objects"] = list(values["constants"]["EXPECTED_ORIGINAL_ROWS"])
                self.assertEqual(manifest, expected)
                return copy.deepcopy(values["inherited"])
            with (
                mock.patch.multiple(C, **values["constants"]),
                mock.patch.object(C, "authenticate_core97_originals", side_effect=inherited_only) as inherited_auth,
                mock.patch.object(C, "git_blob", side_effect=denied) as fetch_blob,
                mock.patch.object(C, "api_json", side_effect=denied) as fetch_api,
                mock.patch.object(C.urllib.request, "urlopen", side_effect=denied) as urlopen,
                mock.patch.object(C, "run_process", side_effect=denied) as process,
                mock.patch.object(C.subprocess, "Popen", side_effect=denied) as popen,
                mock.patch.object(C.subprocess, "run", side_effect=denied) as subprocess_run,
                mock.patch.object(C, "download_toolchain", side_effect=denied) as toolchain,
                mock.patch.object(C, "decode_object", side_effect=denied) as decode,
                mock.patch.object(C, "bounded_gzip", side_effect=denied) as bounded_gzip,
                mock.patch.object(C.gzip, "decompress", side_effect=denied) as decompress,
                mock.patch.object(C.tarfile, "open", side_effect=denied) as tar_open,
                mock.patch.object(C.zipfile, "ZipFile", side_effect=denied) as zip_open,
                mock.patch.object(C, "copy_original", side_effect=denied) as install,
                mock.patch.object(C, "restore_foundation", side_effect=denied) as restore,
            ):
                if error is None:
                    receipt = C.authenticate_finite97_originals(values["manifest"], gate, output)
                    inherited_auth.assert_called_once()
                else:
                    with self.assertRaises(error):
                        C.authenticate_finite97_originals(values["manifest"], gate, output)
                    receipt = None
                for operation in (fetch_blob, fetch_api, urlopen, process, popen, subprocess_run,
                                  toolchain, decode, bounded_gzip, decompress, tar_open, zip_open,
                                  install, restore):
                    operation.assert_not_called()
            self.assertEqual(values, before)
            final = output / "RECENT_ORIGINAL_AUTHENTICATION.json"
            if error is None:
                self.assertEqual(C.strict_json(final.read_bytes()), receipt)
                retained = output / "finite97-current-original-metadata"
                self.assertEqual({path.name for path in retained.iterdir()}, set(names) | {api_name})
                for name in names + (api_name,):
                    self.assertEqual((retained / name).read_bytes(), values["raw"][name])
            else:
                self.assertFalse(final.exists())
            self.assertEqual(list(output.rglob("*.olean")), [])
            self.assertEqual(list(output.rglob("*.gz")), [])
            return receipt

        for number, repin in enumerate((False, True)):
            values = prepared(repin=repin)
            receipt = invoke(values, "valid-" + str(number))
            self.assertEqual(receipt["status"], "EIGHT_CURRENT_ORIGINAL_METADATA_ROWS_AUTHENTICATED_RAW_VERIFICATION_PENDING")
            self.assertEqual(receipt["selected_originals"], 8)
            self.assertEqual(receipt["new_selected_originals"], 3)
            expected_modules = list(C.CORE97_CURRENT_RECENT_SELECTION["current_modules"]) + list(C.FINITE97_CURRENT_MODULES)
            self.assertEqual([row["module"] for row in receipt["objects"]], expected_modules)
            self.assertFalse(set(receipt["historical_only_modules"]) & set(expected_modules))
            self.assertIs(receipt["historical_only_payloads_restored"], False)
            self.assertEqual(receipt["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL")
            self.assertEqual(receipt["source_or_native_invocations"], 0)
            self.assertIs(receipt["canonical_acceptance"], False)
            self.assertIs(receipt["ledger_adoption"], False)
            self.assertTrue(all(row["raw_decode_and_identity_verification"] == "REQUIRED_BEFORE_INSTALL"
                                for row in receipt["objects"]))
            for row in receipt["objects"][-3:]:
                expected = next(item for item in values["constants"]["FINITE97_CURRENT_ROWS"]
                                if item["module"] == row["module"])
                for field in ("source", "object", "transport", "original_execution", "printed_axioms"):
                    self.assertEqual(row[field], expected[field])
        changes = tuple(mutations) + tuple(process_mutations) + tuple(api_mutations) + (
            "coherent-disallowed-axiom", "coherent-current-raw-verified",
            "api-count", "api-history", "current-duplicate", "current-missing", "current-source",
            "current-selection", "subject-overlap", "guard-data-object", "guard-data-audit",
            "manifest-api-pin", "manifest-metadata-pin", "duplicate-json",
            "inherited-source", "inherited-raw", "inherited-history-installed")
        self.assertEqual(len(changes), len(set(changes)))
        for index, change in enumerate(changes):
            with self.subTest(finite97_metadata_rejection=change):
                invoke(prepared(change), "rejected-" + str(index), RuntimeError)
        for index, name in enumerate((api_name,) + names + guard_names):
            values = prepared()
            values["raw"][name] += b" "
            with self.subTest(finite97_exact_file_pin=name):
                invoke(values, "pin-" + str(index), RuntimeError)
            with self.subTest(finite97_required_file=name):
                invoke(prepared(), "missing-" + str(index), FileNotFoundError, name)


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
