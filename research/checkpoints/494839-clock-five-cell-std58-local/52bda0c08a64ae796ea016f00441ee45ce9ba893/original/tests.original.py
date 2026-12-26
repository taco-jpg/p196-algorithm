#!/usr/bin/env python3
"""Synthetic guards for the fifty-eight-source Std-only native controller."""
from __future__ import annotations
import argparse
import base64
from contextlib import contextmanager, redirect_stdout, redirect_stderr
import copy
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

GATE = Path(__file__).resolve().parent
EXPECTED_CONTROLLER = {
    "git_blob": "fb1fc1e2fb904ef713a60efbb5f8e61fc2daf7c9",
    "bytes": 64862,
    "sha256": "721d74b26b370b58fd274c2e664a31d10c279aaae5742ff530ec4d4764b1dad1",
}
spec = importlib.util.spec_from_file_location("clock_five_cell_std58_controller", GATE / "controller.py")
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
C.verify_bytes((GATE / "controller.py").read_bytes(), EXPECTED_CONTROLLER, "synthetic controller")
CFG = C.strict_json((GATE / "INPUTS.json").read_bytes())
C.verify_bytes((GATE / "RESTORATION.json").read_bytes(), CFG["restoration"], "synthetic inventory")
M = C.strict_json((GATE / "RESTORATION.json").read_bytes())
for row in M["subjects"]:
    C.verify_bytes((GATE.parent / row["stored_source"]).read_bytes(), row["source"],
                   "synthetic selected source")
for row in M["source_reviews"]:
    C.verify_bytes((GATE / "source-reviews" / (row["git_blob"] + ".json")).read_bytes(),
                   row, "synthetic independent source review")

@contextmanager
def fake_run(mode="pass"):
    with tempfile.TemporaryDirectory(prefix="p196-clock-zero-fixture-") as temporary:
        temporary = Path(temporary)
        root, runner = temporary / "repository", temporary / "runner"
        root.mkdir()
        runner.mkdir()
        gate = root / C.GATE / "gate"
        gate.mkdir(parents=True)
        for name in ("controller.py", "tests.py", "INPUTS.json", "RESTORATION.json"):
            (gate / name).write_bytes((GATE / name).read_bytes())
        (gate / "source-reviews").mkdir()
        for row in M["source_reviews"]:
            name = row["git_blob"] + ".json"
            (gate / "source-reviews" / name).write_bytes((GATE / "source-reviews" / name).read_bytes())
        for row in M["subjects"]:
            path = root / C.GATE / row["stored_source"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((GATE.parent / row["stored_source"]).read_bytes())
        calls = []
        def process(command, cwd, env, stdout, stderr, seconds, memory, file_limit,
                    log_limit=32 * 1024 * 1024):
            index = len(calls)
            calls.append(list(command))
            if mode == "interrupted" and index == 0:
                raise RuntimeError("invented fixture interruption before a final process record")
            module = M["subjects"][index]["module"]
            row = M["subjects"][index]
            stdout.parent.mkdir(parents=True, exist_ok=True)
            records = ["'" + name + "' does not depend on any axioms\n"
                       for name in row["axiom_commands"]]
            if mode == "audit_rejected" and index == 0:
                records[0] = "'" + row["axiom_commands"][0] + "' depends on axioms: [Fixture.unsupported]\n"
            stdout.write_text("".join(records))
            stderr.write_bytes(b"")
            object_path = Path(command[command.index("-o") + 1])
            object_path.parent.mkdir(parents=True, exist_ok=True)
            object_path.write_bytes(b"invented-synthetic-object:" + module.encode())
            return {
                "command": command, "returncode": 7 if mode == "compile_failed" and index == 0 else 0,
                "termination": None, "elapsed_seconds": 0.01, "user_seconds": 0.0,
                "system_seconds": 0.0, "peak_rss_kib": 0,
                "stdout": C.pin_file(stdout), "stderr": C.pin_file(stderr),
                "wall_limit_seconds": seconds, "address_space_limit_bytes": memory,
                "synthetic_fixture_record": True,
            }
        def toolchain(specification, work, output, token):
            return work / "invented-lean-not-executed", {"synthetic_fixture_toolchain": True}
        def git(arguments):
            if arguments != ["cat-file", "commit", CFG["source_stage_commit"]]:
                raise AssertionError("unexpected fixture Git operation")
            return ("tree " + "b"*40 + "\nparent " + CFG["source_checkpoint"] + "\n\nfixture\n").encode()
        env = {"GITHUB_WORKSPACE": str(root), "RUNNER_TEMP": str(runner),
               "GH_TOKEN": "invented-fixture-token"}
        captured = io.StringIO()
        with patch.dict(os.environ, env), \
             patch.object(C, "validate_activation", return_value={"synthetic_fixture_activation": True}), \
             patch.object(C, "git_read", side_effect=git), \
             patch.object(C, "download_toolchain", side_effect=toolchain), \
             patch.object(C, "run_process", side_effect=process), \
             patch.object(C.shutil, "which", return_value="/invented/zstd"), \
             patch.object(C.signal, "signal"), \
             redirect_stdout(captured), redirect_stderr(captured):
            yield root, runner, calls, captured

class Guards(unittest.TestCase):
    def assert_bad_scope(self, mutator):
        value = copy.deepcopy(M)
        mutator(value)
        with self.assertRaises((RuntimeError, KeyError, TypeError, ValueError)):
            C.validate_scope(value)

    def test_01_exact_scope(self):
        self.assertEqual(C.validate_scope(M), set())
        self.assertEqual(len(M["subjects"]), 58)
        self.assertEqual(sum(len(x["axiom_commands"]) for x in M["subjects"]), 59)
        self.assertEqual(len(M["imports"]), 58)
        self.assertEqual(M["subjects"][0]["imports"], ["Std"])
        self.assertEqual(M["subjects"][1]["imports"], [M["subjects"][0]["module"]])

    def test_02_scope_and_checkpoint(self):
        self.assert_bad_scope(lambda v: v["scope"].update(subjects=3))
        self.assert_bad_scope(lambda v: v["scope"].update(old_source_compiles=1))
        self.assert_bad_scope(lambda v: v.update(source_checkpoint="INVALID"))

    def test_03_exact_std_root_and_dependency_imports(self):
        self.assert_bad_scope(lambda v: v["subjects"][0].update(imports=["P196.Other"]))
        self.assert_bad_scope(lambda v: v["imports"].update({C.SUBJECTS[0][0]: ["P196.Other"]}))
        self.assert_bad_scope(lambda v: v["subjects"][1].update(imports=["Std"]))
        self.assert_bad_scope(lambda v: v["imports"].update({C.SUBJECTS[1][0]: ["Std"]}))
        self.assert_bad_scope(lambda v: v["subjects"][1].update(imports=[C.SUBJECTS[-1][0]]))

    def test_04_fixed_order_and_source(self):
        self.assert_bad_scope(lambda v: v["subjects"].reverse())
        self.assert_bad_scope(lambda v: v["subjects"][0]["source"].update(git_blob="0"*40))
        self.assert_bad_scope(lambda v: v["subjects"][0].update(prior_status="ALREADY_PASSED"))

    def test_05_no_research_payload_selection(self):
        self.assert_bad_scope(lambda v: v.update(original_objects=[{"module": "invented"}]))
        self.assert_bad_scope(lambda v: v.update(foundation_bundle={"invented": True}))

    def test_06_inventory_contract(self):
        self.assert_bad_scope(lambda v: v.update(external=["Std", "P196.Other"]))
        self.assert_bad_scope(lambda v: v.update(ready=True))
        self.assert_bad_scope(lambda v: v["subjects"][0].update(stored_source="../escape"))
        self.assert_bad_scope(lambda v: v["subjects"][0].update(axiom_commands=[]))
        self.assert_bad_scope(lambda v: v.update(source_reviews=[]))

    def test_07_duplicate_json_rejected(self):
        self.assertEqual(C.strict_json(b'{"a":1}'), {"a": 1})
        with self.assertRaises(RuntimeError):
            C.strict_json(b'{"a":1,"a":2}')

    def test_08_paths_confined(self):
        for name in ("../escape", "/absolute", "a/../b", "a\\b", ""):
            with self.subTest(name=name), self.assertRaises(RuntimeError):
                C.safe_name(name)
        for module in ("../Std", "Std", "P196.X/evil", "P196.X..Y"):
            with self.subTest(module=module), self.assertRaises(RuntimeError):
                C.module_file(module, ".olean")
        self.assertEqual(C.safe_name("lean-4.19.0-linux/lib/lean/Std.olean"),
                         "lean-4.19.0-linux/lib/lean/Std.olean")

    def test_09_exact_byte_pins(self):
        data = b"invented bytes"
        actual = C.pin_bytes(data)
        self.assertEqual(C.verify_bytes(data, actual, "fixture"), actual)
        for key, value in (("bytes", len(data)+1), ("sha256", "0"*64), ("git_blob", "0"*40)):
            wrong = dict(actual)
            wrong[key] = value
            with self.subTest(key=key), self.assertRaises(RuntimeError):
                C.verify_bytes(data, wrong, "fixture")

    def test_10_exact_axiom_records(self):
        for row in M["subjects"]:
            text = "".join("'" + x + "' does not depend on any axioms\n" for x in row["axiom_commands"])
            records = C.audit_axioms(text, row["module"], row["axiom_commands"])
            self.assertEqual([x["declaration"] for x in records], row["axiom_commands"])
            self.assertTrue(all(x["axioms"] == [] for x in records))

    def test_11_invalid_axioms_and_missing_prints(self):
        row = M["subjects"][-1]
        self.assertEqual(len(row["axiom_commands"]), 2)
        lines = ["'" + x + "' does not depend on any axioms\n" for x in row["axiom_commands"]]
        wrong_name = row["module"].removeprefix("P196.") + "." + row["axiom_commands"][0].rsplit(".", 1)[1]
        self.assertNotEqual(wrong_name, row["axiom_commands"][0])
        variants = [lines[:-1], list(reversed(lines)), [
            "'" + row["axiom_commands"][0] + "' depends on axioms: [Fixture.bad]\n", *lines[1:]],
            ["'" + wrong_name + "' does not depend on any axioms\n", *lines[1:]]]
        for variant in variants:
            with self.assertRaises(RuntimeError):
                C.audit_axioms("".join(variant), row["module"], row["axiom_commands"])
        with self.assertRaises(RuntimeError):
            C.audit_axioms("".join(lines), row["module"], [wrong_name, *row["axiom_commands"][1:]])

    def test_12_original_envelope_roundtrip(self):
        raw = b"invented original output only\n" * 10
        row = M["subjects"][0]
        envelope = C.original_envelope(raw, row["module"], row["source"], {"synthetic": True})
        compressed = base64.b64decode(envelope["data"], validate=True)
        self.assertEqual(gzip.decompress(compressed), raw)
        self.assertEqual(envelope["original_object"], C.pin_bytes(raw))
        self.assertEqual(envelope["compressed_bytes"], len(compressed))
        self.assertEqual(envelope["compressed_sha256"], hashlib.sha256(compressed).hexdigest())
        self.assertFalse(envelope["old_object_recompiled"])
        self.assertFalse(envelope["canonical_acceptance"])

    def test_13_bounded_process_nonzero(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            result = C.run_process(
                [sys.executable, "-c", "import sys; print('invented'); sys.exit(7)"],
                root, dict(os.environ), root/"out", root/"err", 5, 512*1024*1024, 1024*1024)
            self.assertEqual(result["returncode"], 7)
            self.assertIsNone(result["termination"])
            self.assertEqual(result["stdout"], C.pin_file(root/"out"))

    def test_14_process_timeout_truthful(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            result = C.run_process(
                [sys.executable, "-c", "import time; time.sleep(5)"],
                root, dict(os.environ), root/"out", root/"err", 0.15,
                512*1024*1024, 1024*1024)
            self.assertEqual(result["termination"], "WALL_TIMEOUT")
            self.assertNotEqual(result["returncode"], 0)

    def test_15_activation_exact_inverse(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            cfg = copy.deepcopy(CFG)
            cfg.update(ready=True, source_stage_commit="a"*40, source_stage_tree="b"*40)
            current = (json.dumps(cfg, indent=2)+"\n").encode()
            previous = current.replace(b'"ready": true', b'"ready": false', 1)
            head, parent = "c"*40, "d"*40
            old_digest, new_digest = hashlib.sha256(previous).hexdigest(), hashlib.sha256(current).hexdigest()
            before_workflow = ("config: "+old_digest+"\n").encode()
            workflow = root/C.WORKFLOW
            workflow.parent.mkdir(parents=True)
            workflow.write_bytes(before_workflow.replace(old_digest.encode(), new_digest.encode()))
            config_path = C.GATE+"/gate/INPUTS.json"
            responses = {
                ("rev-parse", "HEAD"): (head+"\n").encode(),
                ("rev-list", "--parents", "-n", "1", "HEAD"): (head+" "+parent+"\n").encode(),
                ("rev-list", "--parents", "-n", "1", parent): (parent+" "+cfg["source_stage_commit"]+"\n").encode(),
                ("rev-parse", cfg["source_stage_commit"]+"^{tree}"): (cfg["source_stage_tree"]+"\n").encode(),
                ("show", parent+":"+config_path): previous,
                ("show", parent+":"+C.WORKFLOW): before_workflow,
                ("diff", "--name-status", parent, head): ("M\t"+config_path+"\nM\t"+C.WORKFLOW+"\n").encode(),
            }
            env = {"GITHUB_REPOSITORY": C.REPOSITORY, "GITHUB_EVENT_NAME": "push",
                   "GITHUB_REF": "refs/heads/"+C.BRANCH, "GITHUB_RUN_ATTEMPT": "1",
                   "GITHUB_WORKFLOW_REF": C.REPOSITORY+"/"+C.WORKFLOW+"@refs/heads/"+C.BRANCH,
                   "P196_INPUTS_SHA256": new_digest, "GITHUB_SHA": head, "GITHUB_RUN_ID": "1"}
            with patch.dict(os.environ, env), patch.object(C, "git_read", side_effect=lambda x: responses[tuple(x)]):
                result = C.validate_activation(current, cfg, root)
                self.assertTrue(result["ready_only_inverse"])
                self.assertTrue(result["workflow_hash_only_inverse"])
                with patch.dict(os.environ, {"GITHUB_RUN_ATTEMPT": "2"}), self.assertRaises(RuntimeError):
                    C.validate_activation(current, cfg, root)
                responses[("diff", "--name-status", parent, head)] += b"M\tunowned-file\n"
                with self.assertRaises(RuntimeError):
                    C.validate_activation(current, cfg, root)

    def test_16_mock_fifty_eight_subject_success(self):
        with fake_run() as (_, runner, calls, captured):
            self.assertEqual(C.main(), 0)
            output = runner/"p196-clock-five-cell-std58-source-evidence"
            result = C.strict_json((output/"RESULT.json").read_bytes())
            self.assertEqual(len(calls), 58)
            self.assertEqual(result["native_invocations"], 58)
            self.assertEqual(result["completed_process_records"], 58)
            self.assertFalse(result["native_invocations_count_is_lower_bound"])
            self.assertEqual(result["restored_original_count"], 0)
            self.assertEqual(result["research_original_object_reads"], 0)
            self.assertEqual(result["old_source_compiles"], 0)
            self.assertEqual(len(result["successful_subjects"]), 58)
            self.assertIn("P196_CLOCK_FIVE_CELL_STD58_SOURCE_RESULT_BASE64=", captured.getvalue())
            for row in result["subjects"]:
                directory = output/"subjects"/row["module"]
                self.assertEqual(C.pin_file(directory/"ORIGINAL.olean.bin"), row["object"])
                self.assertEqual(row["object"], row["retained_original_object"])
                self.assertTrue(row["execution"]["synthetic_fixture_record"])

    def test_17_all_dependencies_block_after_first_failure(self):
        with fake_run("compile_failed") as (_, runner, calls, _):
            self.assertEqual(C.main(), 1)
            output = runner/"p196-clock-five-cell-std58-source-evidence"
            result = C.strict_json((output/"RESULT.json").read_bytes())
            self.assertEqual(len(calls), 1)
            self.assertEqual(result["native_invocations"], 1)
            self.assertEqual(result["completed_process_records"], 1)
            self.assertFalse(result["native_invocations_count_is_lower_bound"])
            self.assertEqual(result["subjects"][0]["status"], "OFFICIAL_COMPILE_FAILED")
            self.assertEqual(result["successful_subjects"], [])
            subject_names = {x["module"] for x in M["subjects"]}
            blocked = result["subjects"][1:]
            self.assertEqual(len(blocked), 57)
            for row in blocked:
                self.assertEqual(row["status"], "BLOCKED_BY_FAILED_SUBJECT")
                self.assertEqual(row["unmet_dependencies"],
                                 sorted(subject_names.intersection(M["imports"][row["module"]])))
                self.assertNotIn("execution", row)
                self.assertNotIn("object", row)
                self.assertFalse((output/"subjects"/row["module"]).exists())
            first = output/"subjects"/M["subjects"][0]["module"]
            self.assertTrue((first/"PARTIAL_UNACCEPTED.olean.bin").is_file())
            self.assertFalse((first/"ORIGINAL.olean.bin").exists())

    def test_18_raw_retention_before_audit_or_envelope_failure(self):
        with fake_run("audit_rejected") as (_, runner, _, _):
            self.assertEqual(C.main(), 1)
            output = runner/"p196-clock-five-cell-std58-source-evidence"
            result = C.strict_json((output/"RESULT.json").read_bytes())
            self.assertEqual(result["subjects"][0]["status"], "OFFICIAL_AXIOM_OUTPUT_REJECTED")
            first = output/"subjects"/M["subjects"][0]["module"]
            self.assertEqual(C.pin_file(first/"ORIGINAL.olean.bin"), result["subjects"][0]["object"])
            self.assertTrue((first/"ORIGINAL_OBJECT.json").is_file())
        with fake_run() as (_, runner, _, _):
            with patch.object(C, "original_envelope", side_effect=OSError("invented envelope write boundary")):
                self.assertEqual(C.main(), 2)
            first = runner/"p196-clock-five-cell-std58-source-evidence"/"subjects"/M["subjects"][0]["module"]
            self.assertTrue((first/"ORIGINAL.olean.bin").is_file())

    def test_19_interrupted_started_record_is_not_false_count(self):
        with fake_run("interrupted") as (_, runner, calls, _):
            self.assertEqual(C.main(), 2)
            result = C.strict_json((runner/"p196-clock-five-cell-std58-source-evidence"/"RESULT.json").read_bytes())
            self.assertEqual(len(calls), 1)
            self.assertEqual(result["completed_process_records"], 0)
            self.assertEqual(result["native_invocations"], 0)
            self.assertTrue(result["native_invocations_count_is_lower_bound"])
            self.assertEqual(result["started_without_final_process_record"], [M["subjects"][0]["module"]])
            self.assertEqual(result["subjects"][1]["status"], "NOT_INVOKED")

    def test_20_bounded_retained_emission(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)/"invented.json"
            path.write_bytes(b"invented retained bytes")
            captured = io.StringIO()
            with redirect_stdout(captured):
                record = C.emit_retained_text("original_object_envelope", M["subjects"][0]["module"],
                                              path, 8*1024*1024)
            self.assertTrue(record["log_emitted"])
            self.assertEqual(record["whole"], C.pin_file(path))
            lines = captured.getvalue().splitlines()
            self.assertEqual(len(lines), 3)
            self.assertTrue(lines[0].startswith("P196_CLOCK_FIVE_CELL_STD58_RETAINED_BEGIN_BASE64="))
            self.assertTrue(lines[1].startswith("P196_CLOCK_FIVE_CELL_STD58_RETAINED_PART_BASE64="))
            self.assertTrue(lines[2].startswith("P196_CLOCK_FIVE_CELL_STD58_RETAINED_END_BASE64="))
            payload = json.loads(base64.b64decode(lines[1].split("=", 1)[1], validate=True))
            self.assertEqual(base64.b64decode(payload["content_base64"], validate=True), path.read_bytes())
            with path.open("wb") as stream:
                stream.truncate(8*1024*1024+1)
            captured = io.StringIO()
            with redirect_stdout(captured):
                oversized = C.emit_retained_text("original_object_envelope", M["subjects"][0]["module"],
                                                 path, 8*1024*1024)
            self.assertFalse(oversized["log_emitted"])
            self.assertEqual(oversized["status"], "COMPLETE_FILE_RETAINED_IN_ARTIFACT_ONLY")
            self.assertEqual(captured.getvalue(), "")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", required=True)
    args = parser.parse_args()
    started = time.monotonic()
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(Guards)
    if suite.countTestCases() != 20:
        raise RuntimeError("exact twenty-case fixture scope")
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    report = {
        "schema": "p196-clock-five-cell-std58-synthetic-controller-fixtures-v1",
        "status": "PASS" if result.wasSuccessful() and result.testsRun == 20 else "FAIL",
        "tests_run": result.testsRun, "required_tests": 20,
        "failures": len(result.failures), "errors": len(result.errors),
        "elapsed_seconds": time.monotonic()-started,
        "controller": EXPECTED_CONTROLLER,
        "inventory": CFG["restoration"],
        "source_invocations": 0, "Lean_invocations": 0,
        "original_research_object_reads": 0, "original_artifact_acquisitions": 0,
        "qualification": "Synthetic data and mocked main-path compiler/toolchain calls only. Two bounded utility Python subprocess scenarios test exit and timeout handling. No Lean process or original research payload is used.",
    }
    C.atomic_json(Path(args.report), report)
    print(json.dumps(report, sort_keys=True))
    return 0 if report["status"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
