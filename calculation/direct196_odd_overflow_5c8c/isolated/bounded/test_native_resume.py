#!/usr/bin/env python3
"""Small source-only integrity fixtures for the one-leaf native resume contract."""
import copy, hashlib, importlib.util, json, shutil, sys, tempfile, unittest
from pathlib import Path
sys.dont_write_bytecode = True
ROOT = Path.cwd().resolve()
CONTROL = Path(__file__).resolve().parent
POLICY = json.loads((CONTROL / "policy.json").read_bytes())
BASE = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/bounded_isolated3_native_original"
spec = importlib.util.spec_from_file_location("native_resume_under_test", CONTROL / "resume_native.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

def original(name):
    path = BASE / name
    pin = POLICY["resume_native"]["files"][name]
    raw = path.read_bytes()
    if len(raw) != pin["bytes"] or hashlib.sha256(raw).hexdigest() != pin["sha256"]:
        raise ValueError("fixed original fixture changed: " + name)
    return json.loads(raw)

TARGET = original("targets/00_AZeroSecondHold/target-0.json")
RUNTIME = original("runtime.json")
OLD_POLICY = original("policy.json")

class NativeResumeIntegrity(unittest.TestCase):
    def check(self, target=None, runtime=None, old=None, current=None):
        m.validate_native(target if target is not None else TARGET,
                          runtime if runtime is not None else RUNTIME,
                          old if old is not None else OLD_POLICY,
                          current if current is not None else POLICY)

    def bad_target(self, edit):
        target = copy.deepcopy(TARGET)
        edit(target)
        with self.assertRaises(ValueError):
            self.check(target=target)

    def test_exact_original_native_receipt(self):
        self.check()

    def test_source_changed(self):
        self.bad_target(lambda t: t.update(source_sha256="0" * 64))

    def test_object_changed(self):
        self.bad_target(lambda t: t.update(object_sha256="0" * 64))

    def test_native_failure(self):
        self.bad_target(lambda t: t.update(status="failed"))

    def test_incomplete_native_stage(self):
        self.bad_target(lambda t: t.update(stage="official_same_object_replay"))

    def test_wrong_endpoint_set(self):
        self.bad_target(lambda t: t.update(endpoints=t["endpoints"][:-1]))

    def test_replay_not_passed(self):
        self.bad_target(lambda t: t["replay"].update(status="failed", exit_code=1))

    def test_replay_object_not_unchanged(self):
        self.bad_target(lambda t: t.update(object_unchanged_after_replay=False))

    def test_wrong_checker_command(self):
        self.bad_target(lambda t: t["replay"].update(command=["other-checker", m.MODULE]))

    def test_warning_policy_removed(self):
        self.bad_target(lambda t: t["build"].update(
            command=[a for a in t["build"]["command"] if a != "-DwarningAsError=true"]))

    def test_resource_cap_changed(self):
        self.bad_target(lambda t: t["endpoint_audit"].update(cpu_limit_seconds=1201))

    def test_other_native_axioms(self):
        self.bad_target(lambda t: t["axioms"].update({t["endpoints"][0]: ["sorryAx"]}))

    def test_runtime_changed(self):
        runtime = copy.deepcopy(RUNTIME)
        runtime["compiler_sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            self.check(runtime=runtime)

    def test_original_dependency_policy_changed(self):
        old = copy.deepcopy(OLD_POLICY)
        old["required_original_modules"] = old["required_original_modules"][:-1]
        with self.assertRaises(ValueError):
            self.check(old=old)

    def test_new_import_added_to_resumed_leaf(self):
        current = copy.deepcopy(POLICY)
        current["targets"][m.MODULE]["imports"].append("P196.Unaccepted")
        with self.assertRaises(ValueError):
            self.check(current=current)

    def test_same_full_expected_types_by_alpha_rename(self):
        m.check_audit_alpha(ROOT, POLICY)

    def test_alpha_count_changed(self):
        current = copy.deepcopy(POLICY)
        current["resume_native"]["audit_reference_files"][m.MODULE]["renamed_occurrences"] += 1
        with self.assertRaises(ValueError):
            m.check_audit_alpha(ROOT, current)

    def test_semantic_audit_change_even_with_updated_hash(self):
        current = copy.deepcopy(POLICY)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for name, ref in current["resume_native"]["audit_reference_files"].items():
                for relative in (ref["path"], current["targets"][name]["audit_file"]):
                    destination = root / relative
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ROOT / relative, destination)
            audit = root / current["targets"][m.MODULE]["audit_file"]
            raw = audit.read_bytes()
            if b"Nat" not in raw:
                raise AssertionError("expected concrete Pi-type fixture")
            raw = raw.replace(b"Nat", b"Int", 1)
            audit.write_bytes(raw)
            current["targets"][m.MODULE]["audit_sha256"] = hashlib.sha256(raw).hexdigest()
            with self.assertRaises(ValueError):
                m.check_audit_alpha(root, current)

if __name__ == "__main__":
    unittest.main()
