#!/usr/bin/env python3
"""Bounded integrity fixtures for reuse of the original complete SecondHold audit."""
import copy, hashlib, importlib.util, json, sys, unittest
from pathlib import Path
sys.dont_write_bytecode = True
ROOT = Path.cwd().resolve()
CONTROL = Path(__file__).resolve().parent
POLICY = json.loads((CONTROL / "policy.json").read_bytes())
BASE = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/bounded_isolated4_completed_original"
NATIVE = ROOT / "calculation/direct196_odd_overflow_5c8c/verification/bounded_isolated3_native_original"
spec = importlib.util.spec_from_file_location("complete_resume_under_test", CONTROL / "resume_complete.py")
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

def original(name):
    raw = (BASE / name).read_bytes()
    pin = POLICY["resume_complete"]["files"][name]
    if len(raw) != pin["bytes"] or hashlib.sha256(raw).hexdigest() != pin["sha256"]:
        raise ValueError("fixed completed-audit fixture changed: " + name)
    return json.loads(raw)

LOCAL = original("targets/00_AZeroSecondHold/execution.json")
FULL = original("execution.json")
RUNTIME = original("runtime.json")
OLD_POLICY = original("policy.json")
native_path = NATIVE / POLICY["resume_native"]["target_receipt"]
native_raw = native_path.read_bytes()
native_pin = POLICY["resume_native"]["files"][POLICY["resume_native"]["target_receipt"]]
if len(native_raw) != native_pin["bytes"] or hashlib.sha256(native_raw).hexdigest() != native_pin["sha256"]:
    raise ValueError("fixed native fixture changed")
NATIVE_TARGET = json.loads(native_raw)

class CompleteResumeIntegrity(unittest.TestCase):
    def check(self, local=None, full=None, runtime=None, old=None, current=None, native=None):
        return m.validate_audit(LOCAL if local is None else local,
            FULL if full is None else full, RUNTIME if runtime is None else runtime,
            OLD_POLICY if old is None else old, POLICY if current is None else current,
            NATIVE_TARGET if native is None else native)

    def bad_local(self, edit):
        value = copy.deepcopy(LOCAL)
        edit(value)
        with self.assertRaises(ValueError):
            self.check(local=value)

    def bad_full(self, edit):
        value = copy.deepcopy(FULL)
        edit(value)
        with self.assertRaises(ValueError):
            self.check(full=value)

    def test_exact_original_completed_audit(self):
        self.assertEqual(self.check(), FULL["targets"][m.MODULE])

    def test_local_failure_is_not_reused(self):
        self.bad_local(lambda x: x.update(status="FAILED_INCOMPLETE"))

    def test_audit_failure_is_not_reused(self):
        self.bad_local(lambda x: x["full_type_audit"].update(status="failed", exit_code=1))

    def test_native_action_repeat_is_not_hidden(self):
        self.bad_local(lambda x: x.update(actions=[{"status":"passed"}]))

    def test_native_receipt_changed(self):
        self.bad_local(lambda x: x["reused_native"].update(receipt_sha256="0" * 64))

    def test_original_source_changed(self):
        self.bad_full(lambda x: x["targets"][m.MODULE].update(source_sha256="0" * 64))

    def test_original_object_changed(self):
        self.bad_full(lambda x: x["targets"][m.MODULE].update(object_sha256="0" * 64))

    def test_audit_contract_changed(self):
        current = copy.deepcopy(POLICY)
        current["targets"][m.MODULE]["audit_sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            self.check(current=current)

    def test_missing_endpoint(self):
        self.bad_full(lambda x: x["targets"][m.MODULE].update(
            endpoints=x["targets"][m.MODULE]["endpoints"][:-1]))

    def test_other_axioms(self):
        self.bad_full(lambda x: x["targets"][m.MODULE]["axioms"].update(
            {POLICY["targets"][m.MODULE]["endpoints"][0]:["sorryAx"]}))

    def test_wrong_original_run(self):
        self.bad_full(lambda x: x.update(run_id="1"))

    def test_wrong_original_source_commit(self):
        self.bad_full(lambda x: x.update(source_commit="0" * 40))

    def test_original_whole_gate_failure_is_retained(self):
        self.bad_full(lambda x: x.update(status="ISOLATED_ACCEPTANCE"))

    def test_other_completed_leaf_rejected(self):
        self.bad_full(lambda x: x["completed_targets"].append(POLICY["target_order"][1]))

    def test_original_policy_pin_changed(self):
        self.bad_full(lambda x: x.update(policy_sha256="0" * 64))

    def test_original_dependencies_changed(self):
        old = copy.deepcopy(OLD_POLICY)
        old["required_original_modules"] = old["required_original_modules"][:-1]
        with self.assertRaises(ValueError):
            self.check(old=old)

    def test_original_utility_changed(self):
        old = copy.deepcopy(OLD_POLICY)
        old["utility_sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            self.check(old=old)

    def test_runtime_changed(self):
        runtime = copy.deepcopy(RUNTIME)
        runtime["compiler_sha256"] = "0" * 64
        with self.assertRaises(ValueError):
            self.check(runtime=runtime)

    def test_warning_flag_removed(self):
        self.bad_local(lambda x: x["full_type_audit"].update(command=[
            a for a in x["full_type_audit"]["command"] if a != "-DwarningAsError=true"]))

    def test_resource_cap_changed(self):
        self.bad_local(lambda x: x["full_type_audit"].update(cpu_limit_seconds=1201))

    def test_wrong_import_environment(self):
        self.bad_local(lambda x: x["full_type_audit"].update(LEAN_PATH="/other/lib"))

    def test_wrong_audit_log(self):
        self.bad_local(lambda x: x["full_type_audit"].update(log_sha256="0" * 64))

    def test_exact_current_and_original_audit_bytes(self):
        r = POLICY["resume_complete"]
        expected = (BASE / r["audit_source"]).read_bytes()
        current = (ROOT / POLICY["targets"][m.MODULE]["audit_file"]).read_bytes()
        self.assertEqual(current, expected)
        self.assertEqual(hashlib.sha256(current).hexdigest(), r["audit_sha256"])

if __name__ == "__main__":
    unittest.main()
