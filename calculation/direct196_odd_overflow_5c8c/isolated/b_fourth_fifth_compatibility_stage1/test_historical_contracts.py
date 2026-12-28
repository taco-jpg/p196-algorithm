#!/usr/bin/env python3
"""Run1320 exact historical pure-contract cases after genuine current fourth/fifth actual-column compatibility admission."""
import hashlib, importlib.util, json, os, sys, tempfile, unittest
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_fourth_fifth_compatibility_stage1"

def main():
    root=Path.cwd().resolve()
    policy_path=root/CONTROL/"policy.json"
    raw=policy_path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=os.environ["PINS_SHA256"]:
        raise AssertionError("actual current fourth/fifth actual-column compatibility policy")
    policy=json.loads(raw)
    common_path=CONTROL+"/common.py"
    if hashlib.sha256((root/common_path).read_bytes()).hexdigest()!=policy["program_sha256"][common_path]:
        raise AssertionError("exact current fourth/fifth actual-column compatibility common")
    spec=importlib.util.spec_from_file_location("h_historical_fixture_admission",root/common_path)
    common=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(common)
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
        common.verify(root,Path(directory),policy_path,policy)
    _,historical=common.historical_context(root,policy)
    path=CONTROL+"/historical_f_contract_fixtures.py"
    adapter=common.load(root,path,policy["program_sha256"][path],"h_pure_historical_f_contracts")
    def load_pinned(path,wanted,label):
        if policy["program_sha256"].get(path)!=wanted:
            raise AssertionError("historical helper also pinned by actual H")
        return common.load(root,path,wanted,label)
    suite,metadata=adapter.load_suite(root,historical,load_pinned)
    if suite.countTestCases()!=1320 or metadata["retained_total"]!=1320 or metadata["excluded_total"]!=50:
        raise AssertionError("complete historical pure suite and explicit exclusions")
    if metadata["historical_counts_are_not_current_G_execution_results"] is not True:
        raise AssertionError("separate historical and current execution")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)

if __name__ == "__main__":
    main()
