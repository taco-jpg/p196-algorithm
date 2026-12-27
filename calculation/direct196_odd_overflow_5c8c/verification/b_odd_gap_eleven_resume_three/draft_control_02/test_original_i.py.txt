#!/usr/bin/env python3
"""Run492 original-I contract cases in exact historical J context after live admission."""
import hashlib, importlib.util, json, os, sys, tempfile, unittest
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1"

def main():
    root=Path.cwd().resolve()
    policy_path=root/CONTROL/"policy.json"
    raw=policy_path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=os.environ["PINS_SHA256"]:
        raise AssertionError("actual current odd-gap eleven policy")
    policy=json.loads(raw)
    common_path=CONTROL+"/common.py"
    if hashlib.sha256((root/common_path).read_bytes()).hexdigest()!=policy["program_sha256"][common_path]:
        raise AssertionError("exact current odd-gap eleven common")
    spec=importlib.util.spec_from_file_location("j_original_i_fixture_admission",root/common_path)
    common=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(common)
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
        common.verify(root,Path(directory),policy_path,policy)
    path=CONTROL+"/restore_i.py"
    restorer=common.load(root,path,policy["program_sha256"][path],"j_original_i_fixture_restorer")
    path=CONTROL+"/original_i_contract_fixtures.py"
    adapter=common.load(root,path,policy["program_sha256"][path],"j_original_i_contracts")
    historical_common,historical_policy=common.historical_j_context(root,policy)
    suite,counts=adapter.load_suite(root,historical_policy,historical_common,restorer)
    expected={"positive_cases":9,"typed_original_negative_cases":378,
        "original_text_corruption_cases":29,"current_envelope_negative_cases":76,
        "negative_cases":483,"total_cases":492,
        "scope":"original_I_pure_contracts_and_current_envelopes",
        "includes_historical_F_cases":0,"includes_original_three_cases":0,
        "includes_current_J_admission_or_acquisition_tests":0,
        "materialization_stub_used_only_for_current_envelope_tests":True}
    if suite.countTestCases()!=492 or any(type(counts.get(key)) is not type(value) or
            counts.get(key)!=value for key,value in expected.items()):
        raise AssertionError("complete current original-I fixture inventory and explicit pure scope")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)

if __name__ == "__main__":
    main()
