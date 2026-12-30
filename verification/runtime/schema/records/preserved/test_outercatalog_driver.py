#!/usr/bin/env python3
"""Owned non-Lean fault tests; no result establishes Lean verification."""
import argparse
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest import mock

D = PLAN = HANDOFF = None


def load_inputs(args):
    global D, PLAN, HANDOFF
    raw = Path(args.driver).read_bytes()
    if hashlib.sha256(raw).hexdigest() != args.driver_sha256:
        raise RuntimeError("DRIVER_IDENTITY")
    spec = importlib.util.spec_from_file_location("outercatalog_reviewed_driver", args.driver)
    D = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(D)
    PLAN = json.loads(Path(args.plan).read_text())
    raw = Path(args.handoff).read_bytes()
    D.match(raw, D.HANDOFF, "HANDOFF_IDENTITY")
    HANDOFF = D.parsed(raw)
    D.validate_plan(PLAN, HANDOFF)


class FaultTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        D.enable_subreaper()

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="outercatalog-owned-fixture-")
        self.root = Path(self.tmp.name)
        self.sequence = 0
        self.cpu = min(os.sched_getaffinity(0))

    def tearDown(self):
        self.tmp.cleanup()

    def fresh(self):
        self.sequence += 1
        root = self.root / str(self.sequence)
        D.mkdir(root)
        return root

    def child(self, code, cap=4096, wall=1.0, **kwargs):
        root = self.fresh()
        limits = dict(D.LIMITS, stream_bytes_combined=cap, wall_seconds=wall, cleanup_seconds=1)
        return D.run_process("owned", [sys.executable, "-I", "-B", "-c", code], root,
                             {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8"}, root,
                             limits, self.cpu, time.monotonic() + 5, **kwargs)

    def harness(self, fail=None, mutate=None):
        work = self.fresh()
        for name in ("sources", "objects", "stages", "audit", "home", "tmp"):
            D.mkdir(work / name)
        for row in HANDOFF["whole_canonical_source_records"]:
            path = work / "sources" / row["path"][5:]
            path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            D.write_new(path, row["complete_utf8"].encode("utf-8"))
        state = {"modules": [{"module": m, "compile": "NOT_ATTEMPTED", "replay": "NOT_ATTEMPTED",
                              "object": None} for m in PLAN["topological_order"]],
                 "phases": [], "official_replay_coverage": [], "target_audit": None,
                 "total_log_bytes": 0}
        runtime = {"compiler": {"path": str(Path(sys.executable).resolve())},
                   "checker": {"path": str(Path(sys.executable).resolve())},
                   "shared_libraries": [], "library_files": [],
                   "library_root": str(work / "home")}
        def runner(label, argv, cwd, env, folder, limits, cpu, deadline, **kw):
            module = argv[-1] if label == "replay" else None
            text = b""
            if label == "compile":
                path = Path(argv[argv.index("-o") + 1])
                module = argv[-1][:-5].replace("/", ".")
                D.write_new(path, b"OWNED_SYNTHETIC_NOT_A_LEAN_OBJECT:" + module.encode("ascii"))
            if label == "audit":
                text = self.audit_bytes()
            if mutate:
                mutate(label, module, work, state)
            out, err = folder / (label + ".stdout"), folder / (label + ".stderr")
            D.write_new(out, text)
            D.write_new(err, b"")
            bad = fail == label
            return {"status": "FAILED" if bad else "PASS", "exit_code": 17 if bad else 0,
                    "pid": None, "native_process_started": False, "captured_bytes": len(text), "stream_complete": True,
                    "cleanup": {"complete": True}, "synthetic_owned_fixture": True,
                    "streams": {"stdout": {"path": str(out), "identity": D.pin(text)},
                                "stderr": {"path": str(err), "identity": D.pin(b"")}}}
        def execute():
            with mock.patch.object(D, "ensure_runtime_program", return_value=str(Path(sys.executable).resolve())):
                return D.execute_work(PLAN, HANDOFF, runtime, {"cpu": self.cpu}, work, state,
                                      time.monotonic() + 60, runner=runner)
        return work, state, execute

    def audit_bytes(self):
        return "".join(e + " : Prop\n'" + e + "' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                       for e in PLAN["target_endpoints"]).encode("utf-8")


    def test_01_source_closure_path_identity_reject_before_launch(self):
        D.validate_plan(PLAN, HANDOFF)
        for key, value in (("path", "../escape.lean"), ("imports", ["P196.Unknown"]),
                           ("complete_utf8", "import Std\n")):
            with self.subTest(key=key):
                changed = copy.deepcopy(HANDOFF)
                changed["whole_canonical_source_records"][0][key] = value
                with self.assertRaises(D.Refusal):
                    D.validate_plan(PLAN, changed)
        self.assertEqual(D.imports('/- a /- import Fake -/ -/\nimport Std\n-- import Fake\n'), ["Std"])

    def test_02_flags_resource_executable_and_mapping_pins(self):
        for key, value in (("flags", ["-j2"]), ("limits", dict(PLAN["limits"], wall_seconds=1201))):
            changed = copy.deepcopy(PLAN)
            changed[key] = value
            with self.assertRaises(D.Refusal):
                D.validate_plan(changed, HANDOFF)
        row = {"path": str(Path(sys.executable).resolve()),
               "identity": {"bytes": 1, "sha256": "0" * 64, "git_blob": "0" * 40}}
        with self.assertRaises(D.Refusal):
            D.ensure_runtime_program({"compiler": row, "shared_libraries": []}, "compile")
        phase = self.child("import time; time.sleep(0.1)", approved_paths=set())
        self.assertEqual(phase["status"], "FAILED")
        self.assertIn("RUNTIME_", phase["failure"])

    def test_03_stale_symlink_nonregular_and_resume_objects(self):
        work = self.fresh()
        D.mkdir(work / "objects")
        obj = work / "objects" / "A.olean"
        D.write_new(obj, b"historical")
        with self.assertRaises(D.Refusal):
            D.object_snapshot(work, [], D.LIMITS)
        obj.unlink()
        obj.symlink_to(Path(sys.executable).resolve())
        with self.assertRaises(D.Refusal):
            D.object_snapshot(work, ["A"], D.LIMITS)
        obj.unlink()
        os.mkfifo(obj)
        with self.assertRaises(D.Refusal):
            D.object_snapshot(work, ["A"], D.LIMITS)
        with self.assertRaises(D.Refusal):
            D.read_path(str(obj), 64, True)
        changed = dict(PLAN, resume=True)
        with self.assertRaises(D.Refusal):
            D.validate_plan(changed, HANDOFF)

    def test_04_ambient_lean_path_and_shadowing(self):
        runtime = {"compiler": {"path": str(Path(sys.executable).resolve())},
                   "library_root": str(self.root)}
        for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LD_PRELOAD", "LD_LIBRARY_PATH"):
            with mock.patch.dict(os.environ, {name: "/unreviewed"}):
                with self.assertRaises(D.Refusal):
                    D.clean_environment(runtime, self.root)
        with mock.patch.dict(os.environ, {"UNRELATED_SECRET": "owned-test-value"}, clear=True):
            env = D.clean_environment(runtime, self.root)
            self.assertNotIn("UNRELATED_SECRET", env)
            self.assertEqual(env["LEAN_PATH"], str(self.root / "objects") + ":" + str(self.root))

    def test_05_limit_failure_and_exact_stack(self):
        calls = []
        def set_limit(k, values):
            calls.append((k, values))
            if k == resource.RLIMIT_STACK:
                raise OSError("owned stack rejection")
        with mock.patch.object(D.os, "sched_setaffinity"), \
             mock.patch.object(D.os, "sched_getaffinity", return_value={self.cpu}), \
             mock.patch.object(D.resource, "setrlimit", side_effect=set_limit), \
             mock.patch.object(D.resource, "getrlimit", side_effect=lambda k: dict(calls)[k]):
            with self.assertRaises(OSError):
                D.child_limits(D.LIMITS, self.cpu)
        self.assertIn((resource.RLIMIT_STACK, (67108864, 67108864)), calls)
        with mock.patch.object(D, "child_limits", side_effect=OSError("owned preexec rejection")):
            phase = self.child("raise SystemExit(99)")
        self.assertEqual(phase["status"], "FAILED")
        self.assertIsNone(phase["exit_code"])
        old_popen = D.subprocess.Popen
        created = []
        def raised_after_creation(*a, **kw):
            child = old_popen(*a, **kw)
            created.append(child)
            raise RuntimeError("owned constructor-window fault")
        with mock.patch.object(D.subprocess, "Popen", side_effect=raised_after_creation):
            phase = self.child("import time; time.sleep(10)")
        self.assertEqual(phase["status"], "FAILED")
        self.assertIsNone(phase["native_process_started"])
        self.assertEqual(phase["spawn_outcome"], "UNKNOWN_CONSTRUCTOR_OUTCOME")
        self.assertIsNone(phase["exit_code"])
        self.assertTrue(phase["cleanup"]["complete"])
        self.assertEqual(len(created), 1)
        self.assertIsNone(D.proc_record(created[0].pid))
        self.assertIn(created[0].pid, [r["pid"] for r in phase["cleanup"]["reaped_descendants"]])
        with self.assertRaises(ChildProcessError):
            os.waitpid(created[0].pid, os.WNOHANG)
        created[0].poll()  # Do not attribute the handle's ECHILD fallback as an actual exit.
        created[0].stdout.close()
        created[0].stderr.close()

    def test_06_wall_deadline_and_wait_error_cleanup(self):
        phase = self.child("import time; time.sleep(10)", wall=0.15)
        self.assertEqual(phase["status"], "FAILED")
        self.assertEqual(phase["failure"], "WALL_DEADLINE")
        self.assertLess(phase["elapsed_seconds"], 2)
        self.assertTrue(phase["cleanup"]["complete"])
        old = D.subprocess.Popen
        class WaitFault(old):
            injected = False
            def wait(self, *a, **kw):
                if not self.injected:
                    self.injected = True
                    raise OSError("owned wait fault")
                return super().wait(*a, **kw)
        with mock.patch.object(D.subprocess, "Popen", WaitFault):
            phase = self.child("pass")
        self.assertEqual(phase["status"], "FAILED")
        self.assertTrue(phase["cleanup"]["complete"])

    def test_07_true_nonzero_signal_despite_output_file(self):
        for ending, expected in (("raise SystemExit(1)", 1), ("raise SystemExit(134)", 134),
                                 ("import os,signal; os.kill(os.getpid(),signal.SIGTERM)", -signal.SIGTERM)):
            with self.subTest(expected=expected):
                phase = self.child("open('present.olean','wb').write(b'owned')\n" + ending)
                self.assertEqual(phase["status"], "FAILED")
                self.assertEqual(phase["exit_code"], expected)
                self.assertTrue(phase["stream_complete"])

    def test_08_complete_streams_boundaries_utf8_blocked_writer(self):
        for code in ("pass", "import os; os.write(1,b'a'*2048); os.write(2,b'b'*2048)"):
            phase = self.child(code)
            self.assertEqual(phase["status"], "PASS")
            self.assertTrue(phase["stream_complete"])
        phase = self.child("import os; os.write(1,b'a'*4097)")
        self.assertEqual(phase["failure"], "STREAM_OVERFLOW")
        self.assertEqual(phase["captured_bytes"], 4096)
        self.assertFalse(phase["stream_complete"])
        phase = self.child("import os; os.write(1,b'\\xff')")
        self.assertEqual(phase["status"], "FAILED")
        self.assertEqual(phase["failure"], "STREAM_NOT_UTF8")
        phase = self.child("import os\nwhile True: os.write(1,b'x'*65536)")
        self.assertEqual(phase["status"], "FAILED")
        self.assertTrue(phase["cleanup"]["complete"])
        old_fdopen = D.os.fdopen
        class PartialWriter:
            def __init__(self, stream):
                self.stream = stream
            def write(self, data):
                return self.stream.write(data[:max(1, len(data) // 2)])
            def __getattr__(self, name):
                return getattr(self.stream, name)
        def partial_fdopen(*a, **kw):
            return PartialWriter(old_fdopen(*a, **kw))
        with mock.patch.object(D.os, "fdopen", side_effect=partial_fdopen):
            phase = self.child("import os; os.write(1,b'abcdef')")
        self.assertEqual(phase["status"], "FAILED")
        self.assertEqual(phase["failure"], "STREAM_SHORT_WRITE")
        self.assertEqual(phase["captured_bytes"], 3)
        self.assertEqual(phase["captured_bytes"],
                         sum(r["identity"]["bytes"] for r in phase["streams"].values()))


    def test_09_descendant_capture_error_and_bound_cleanup(self):
        phase = self.child("import os,time,signal\n"
                           "p=os.fork()\n"
                           "if p==0:\n"
                           " os.setsid(); signal.signal(signal.SIGTERM,signal.SIG_IGN)\n"
                           " while True: time.sleep(1)\n"
                           "else:\n"
                           " open('child.pid','w').write(str(p)); print(p,flush=True); time.sleep(0.05)\n", wall=0.5)
        self.assertEqual(phase["status"], "FAILED")
        self.assertTrue(phase["cleanup"]["complete"])
        child_pid = int((Path(phase["streams"]["stdout"]["path"]).parent / "child.pid").read_text())
        child = D.proc_record(child_pid)
        self.assertTrue(child is None or child["state"] == "Z")
        old_select = D.selectors.DefaultSelector.select
        calls = [0]
        def broken_select(self_selector, *a, **kw):
            calls[0] += 1
            if calls[0] == 1:
                raise OSError("owned capture fault")
            return old_select(self_selector, *a, **kw)
        with mock.patch.object(D.selectors.DefaultSelector, "select", broken_select):
            phase = self.child("import time; time.sleep(5)")
        self.assertEqual(phase["status"], "FAILED")
        self.assertTrue(phase["cleanup"]["complete"])
        refresh = D.Descendants.refresh
        def bounded(obj, strict=True):
            if strict and obj.launched:
                raise D.Refusal("DESCENDANT_BOUND")
            return refresh(obj, strict=False)
        with mock.patch.object(D.Descendants, "refresh", bounded):
            phase = self.child("import time; time.sleep(5)")
        self.assertEqual(phase["failure"], "DESCENDANT_BOUND")
        self.assertTrue(phase["cleanup"]["complete"])

    def test_10_object_replacement_mutation_and_wrong_module(self):
        work = self.fresh()
        D.mkdir(work / "objects")
        obj = work / "objects" / "A.olean"
        D.write_new(obj, b"owned")
        original = D.object_snapshot(work, ["A"], D.LIMITS)
        temp = work / "objects" / "replacement"
        D.write_new(temp, b"owned")
        os.replace(temp, obj)
        self.assertNotEqual(D.object_snapshot(work, ["A"], D.LIMITS), original)
        with obj.open("ab") as out:
            out.write(b"changed")
        self.assertNotEqual(D.object_snapshot(work, ["A"], D.LIMITS)["A"]["identity"],
                            original["A"]["identity"])
        with self.assertRaises(D.Refusal):
            D.object_snapshot(work, ["Wrong"], D.LIMITS)

    def test_11_checker_fail_timeout_and_same_object_mutation(self):
        work, state, execute = self.harness(fail="replay")
        with self.assertRaises(D.Refusal):
            execute()
        self.assertEqual(len(state["official_replay_coverage"]), 0)
        self.assertEqual(state["phases"][-1]["exit_code"], 17)
        def mutate(label, module, work, state):
            if label == "replay":
                with (work / "objects" / (module.replace(".", "/") + ".olean")).open("ab") as f:
                    f.write(b"mutated")
        work, state, execute = self.harness(mutate=mutate)
        with self.assertRaisesRegex(D.Refusal, "OBJECT_CHANGED_BY_REPLAY"):
            execute()
        phase = self.child("import time; time.sleep(5)", wall=0.1)
        self.assertEqual(phase["status"], "FAILED")
        self.assertIsNotNone(phase["exit_code"])

    def test_12_audit_missing_duplicate_forbidden_and_nonzero(self):
        raw = self.audit_bytes()
        self.assertEqual(len(D.audit_observations(raw, PLAN["target_endpoints"])), 11)
        first = PLAN["target_endpoints"][0].encode("utf-8")
        failures = (raw.replace(first, b"Wrong.Endpoint"),
                    raw + b"'" + first + b"' does not depend on any axioms\n",
                    raw.replace(b"propext", b"sorryAx", 1),
                    raw.replace(b" : Prop", b" without-type", 1))
        for changed in failures:
            with self.assertRaises(D.Refusal):
                D.audit_observations(changed, PLAN["target_endpoints"])
        work, state, execute = self.harness(fail="audit")
        with self.assertRaises(D.Refusal):
            execute()
        self.assertEqual(len(state["official_replay_coverage"]), 25)
        self.assertIsNone(state["target_audit"])
        self.assertEqual(state["phases"][-1]["exit_code"], 17)

    def runtime_fixture(self):
        root = self.fresh()
        D.mkdir(root / "lib")
        D.mkdir(root / "bin")
        library = root / "lib" / "lean"
        D.mkdir(library)
        compiler, checker = root / "bin" / "lean", root / "bin" / "checker"
        D.write_new(compiler, b"OWNED_COMPILER_FIXTURE")
        D.write_new(checker, b"OWNED_CHECKER_FIXTURE")
        compiler.chmod(0o700)
        checker.chmod(0o700)
        for name in ("Std.olean", "libleanshared.so"):
            D.write_new(library / name, ("OWNED_" + name).encode("ascii"))
        rows = [{"relative": name, "identity": D.file_pin(library / name, 4096, True)}
                for name in sorted(("Std.olean", "libleanshared.so"))]
        runtime = {"schema": D.SCHEMA + ".runtime", "version": "Lean4.19.0",
                   "historical_shared_library_equality": None, "library_root": str(library),
                   "library_files": rows,
                   "compiler": {"path": str(compiler), "identity": D.file_pin(compiler, 4096, True)},
                   "checker": {"path": str(checker), "identity": D.file_pin(checker, 4096, True)},
                   "shared_libraries": [{"path": str(library / "libleanshared.so"),
                                         "identity": D.file_pin(library / "libleanshared.so", 4096, True)}],
                   "provenance": {"kind": "OWNED_SYNTHETIC_NOT_LEAN"}}
        return runtime


    def test_13_final_source_object_runtime_identity_changes(self):
        def mutate(label, module, work, state):
            if label == "audit":
                first = HANDOFF["whole_canonical_source_records"][0]["path"][5:]
                with (work / "sources" / first).open("ab") as out:
                    out.write(b"\n-- owned mutation\n")
        work, state, execute = self.harness(mutate=mutate)
        with self.assertRaises(D.Refusal):
            execute()
        runtime = self.runtime_fixture()
        with mock.patch.object(D, "COMPILER_SHA", runtime["compiler"]["identity"]["sha256"]), \
             mock.patch.object(D, "CHECKER_SHA", runtime["checker"]["identity"]["sha256"]):
            before = D.runtime_snapshot(runtime, D.LIMITS, time.monotonic() + 5)
            self.assertEqual(len(before["library_files"]), 2)
            with Path(runtime["shared_libraries"][0]["path"]).open("ab") as out:
                out.write(b"changed")
            with self.assertRaises(D.Refusal):
                D.runtime_snapshot(runtime, D.LIMITS, time.monotonic() + 5)

    def test_14_incomplete_ledger_and_historical_pass_substitution(self):
        work, state, execute = self.harness(fail="compile")
        with self.assertRaises(D.Refusal):
            execute()
        self.assertEqual(len(state["phases"]), 1)
        self.assertEqual(state["phases"][0]["exit_code"], 17)
        self.assertEqual(state["official_replay_coverage"], [])
        self.assertEqual(sum(r["compile"] == "NOT_ATTEMPTED" for r in state["modules"]), 24)
        work, state, execute = self.harness()
        state["official_replay_coverage"].append(PLAN["topological_order"][0])
        with self.assertRaisesRegex(D.Refusal, "COMPLETE_STAGE_COVERAGE"):
            execute()
        changed = dict(PLAN, historical_object_credit=True)
        with self.assertRaises(D.Refusal):
            D.validate_plan(changed, HANDOFF)

    def test_15_terminal_receipt_collision_and_write_failure(self):
        path = self.root / "RESULT.json"
        D.write_new(path, b"first")
        with self.assertRaises(FileExistsError):
            D.write_new(path, b"replacement")
        self.assertEqual(path.read_bytes(), b"first")
        with mock.patch.object(D.os, "write", return_value=0):
            with self.assertRaises(D.Refusal):
                D.write_new(self.root / "SHORT.json", b"must-not-pass")
        with mock.patch.object(D.os, "fsync", side_effect=OSError("owned fsync failure")):
            with self.assertRaises(OSError):
                D.write_new(self.root / "FSYNC.json", b"must-not-pass")
        stale = self.root / "CHECKPOINT.json.next"
        D.write_new(stale, b"previous interrupted write")
        with self.assertRaises(FileExistsError):
            D.checkpoint(self.root / "CHECKPOINT.json", {"status": "must-not-pass"})

    def test_16_owned_positive_operational_path_and_no_old_authority(self):
        phase = self.child("print('OWNED_NON_LEAN_FUNCTIONAL_TEST')", wall=1)
        self.assertEqual(phase["status"], "PASS")
        self.assertEqual(phase["exit_code"], 0)
        work, state, execute = self.harness()
        result = execute()
        self.assertEqual(len(result["phases"]), 51)
        self.assertTrue(all(r["synthetic_owned_fixture"] for r in result["phases"]))
        self.assertEqual(result["official_replay_coverage"], PLAN["topological_order"])
        self.assertEqual(len(result["objects"]), 25)
        self.assertEqual(len(result["target_audit"]["observations"]), 11)
        self.assertTrue(all(r["compile"] == "PASS" and r["replay"] == "PASS_SAME_OBJECT"
                            for r in result["modules"]))
        for decision in ({"schema": "p196.github.authority", "enabled": True},
                         {"schema": D.SCHEMA + ".execution-decision",
                          "decision": "READY_FOR_EXACT_LOCAL_RUN", "enabled": False}):
            with self.assertRaises(D.Refusal):
                D.admission(D.encoded(PLAN), D.encoded({}), D.encoded(decision), None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", required=True)
    parser.add_argument("--driver-sha256", required=True)
    parser.add_argument("--plan", required=True)
    parser.add_argument("--handoff", required=True)
    args, rest = parser.parse_known_args()
    load_inputs(args)
    program = unittest.main(argv=[sys.argv[0]] + rest, exit=False)
    result = program.result
    complete = result.testsRun == 16 and result.wasSuccessful() and not result.skipped
    print(json.dumps({"schema": "p196.local.outercatalog.owned-tests.v1",
                      "status": "PASS" if complete else "FAILED",
                      "tests": result.testsRun, "failures": len(result.failures),
                      "errors": len(result.errors), "skips": len(result.skipped),
                      "lean_execution": False, "native_execution": False, "native_verification_credit": None,
                      "driver_sha256": args.driver_sha256}, sort_keys=True), flush=True)
    return 0 if complete else 1


if __name__ == "__main__":
    sys.exit(main())
