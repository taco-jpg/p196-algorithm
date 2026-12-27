#!/usr/bin/env python3
"""Run631 original-four contract cases after genuine current G admission."""
import hashlib, importlib.util, json, os, sys, tempfile, unittest
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_finite6_stage1"

def main():
    root=Path.cwd().resolve()
    policy_path=root/CONTROL/"policy.json"
    raw=policy_path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=os.environ["PINS_SHA256"]:
        raise AssertionError("actual current G resume-four policy")
    policy=json.loads(raw)
    common_path=CONTROL+"/common.py"
    if hashlib.sha256((root/common_path).read_bytes()).hexdigest()!=policy["program_sha256"][common_path]:
        raise AssertionError("exact current G common")
    spec=importlib.util.spec_from_file_location("g_original_four_fixture_admission",root/common_path)
    common=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(common)
    with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as directory:
        common.verify(root,Path(directory),policy_path,policy)
    path=CONTROL+"/resume_four.py"
    resumer=common.load(root,path,policy["program_sha256"][path],"g_original_four_fixture_restorer")
    path=CONTROL+"/test_original_four_contracts.py"
    adapter=common.load(root,path,policy["program_sha256"][path],"g_original_four_contracts")
    suite,metadata=adapter.load_suite(root,policy,common,resumer)
    expected={
        "schema":"p196.b-finite6.original-four-fixture-counts.v1",
        "status":"AUTHORED_UNEXECUTED_BY_FIXTURE_AUTHOR",
        "case_count":631,"original_negative_cases":590,"original_genuine_before_values":590,
        "current_restoration_negative_cases":30,"positive_cases":11,
        "routes":{"contract":356,"texts":56,"context":114,"api":64},
        "original_modules":4,"original_full_assertions":10,"original_actions":16,
        "fresh_modules":2,"fresh_full_assertions":6,"fresh_actions":8,
        "accepted_inputs":334,"ready_context":338,"complete_context":340,
        "original_text_members":56,"current_context_api_replies":12,
        "object_payloads_read":0,"archives_read":0,"requests":0,"native_invocations":0,
        "fixture_author_execution_claimed":False,
        "caller_owns_current_admission_and_io_order":True}
    canonical=lambda value:json.dumps(value,sort_keys=True,separators=(",",":"))
    if suite.countTestCases()!=631 or canonical(metadata)!=canonical(expected):
        raise AssertionError("complete exact original-four fixture inventory")
    result=unittest.TextTestRunner(verbosity=1).run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)

if __name__ == "__main__":
    main()
