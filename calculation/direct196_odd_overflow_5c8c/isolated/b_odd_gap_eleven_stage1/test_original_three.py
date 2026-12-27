#!/usr/bin/env python3
"""Run316 exact historical-I original-three cases after genuine current J admission.

The I plan remains334-to335/full2/four actions only in these pure saved-contract
vectors. New J acquisition and335-to366 admission are tested separately.
"""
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
    spec=importlib.util.spec_from_file_location("j_historical_i_fixture_admission",root/common_path)
    common=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(common)
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
        common.verify(root,Path(directory),policy_path,policy)
    historical_common,historical_policy=common.historical_i_context(root,policy)
    path=common.RETAINED_I["restore_three_file"]
    restorer=common.load(root,path,policy["program_sha256"][path],"j_historical_i_three_restorer")
    path=historical_common.CONTROL+"/original_three_contract_fixtures.py"
    adapter=common.load(root,path,policy["program_sha256"][path],"j_historical_i_three_contracts")
    suite,metadata=adapter.load_suite(root,historical_policy,historical_common,restorer)
    expected={"authored_cases":316,"constructed_cases":316,"executed_by_loader":0,
              "static_cases":19,"mutation_cases":258,"text_corruption_cases":27,
              "text_shape_cases":3,"archive_name_cases":9,"original_context":331,
              "restored_original_context":334,"fresh_I_modules":1,"fresh_I_actions":4,
              "fresh_I_full_assertions":2,"complete_I_context":335,"native_actions":0}
    if suite.countTestCases()!=316 or any(metadata.get(key)!=value for key,value in expected.items()):
        raise AssertionError("complete exact original-three fixture inventory")
    if metadata["actual_environment_preserved"] is not True or metadata["active_admission_owned_by_caller"] is not True:
        raise AssertionError("genuine current odd-gap eleven admission remains separate")
    if metadata["original_archive_or_object_access"] is not False:
        raise AssertionError("fixture inputs are saved original texts only")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)

if __name__ == "__main__":
    main()
