#!/usr/bin/env python3
"""Validate the unchanged verifier's exact A85 publication report."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    directory=Path("calculation/direct196_odd_overflow_5c8c/publication")
    request=json.loads((directory/"proof_request.json").read_text())
    report=json.loads((a.out/"official.json").read_text())
    mapping=json.loads((directory/"accepted_A_main_publication_map.json").read_text())
    modules={row["module"] for row in mapping["additions"]}
    assert len(modules)==85
    assert report["status"]=="passed" and report["errors"]==[]
    assert report["source_commit"]==os.environ["GITHUB_SHA"]
    assert report["mode"]=="changed" and report["base"]==request["baseline_main"]
    assert set(report["requested_build_modules"])==modules
    for phase in ("rules","build","kernel_replay","axioms"):
        assert report["phases"][phase]["status"]=="passed",phase
        assert report["phases"][phase].get("errors",[])==[],phase
    assert report["verification_script_sha256"]=="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
    assert report["verification_support_sha256"]["lean_source.py"]=="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
    replay=report["phases"]["kernel_replay"]
    assert replay["module_count"]==85 and replay["incomplete_count"]==0
    assert replay["accepted_unchanged_count"]==85 and replay["requested_replay_count"]==0
    assert set(replay["accepted_module_keys"])==modules
    projects=request["registry_projects"]
    assert set(report["requested_audit_projects"])==set(projects)
    count=0
    for project in projects:
        registry=json.loads(Path("lean/registry.d",project+".json").read_text())[project]
        audit=report["endpoint_audits"][project]
        assert set(audit["requested"])==set(registry["endpoints"])
        count+=len(audit["requested"])
    assert count==172
    for row in mapping["additions"]+mapping["identical_main_reuse"]:
        assert report["source_modules_sha256"][row["module"]]==row["source_sha256"]
    imported=json.loads((a.out/"transport/import.json").read_text())
    assert imported["imported_keys"]==68 and imported["existing_original_entries_preserved"]
    assert imported["new_kernel_acceptance_claimed"] is False
    ledger=Path("lean/.lake/kernel-replay-ok.json")
    keys=json.loads(ledger.read_text())
    assert all(keys.get(module)==key for module,key in replay["accepted_module_keys"].items())
    assert not subprocess.check_output(["git","status","--porcelain=v1","-z"]), "tracked checkout changed"
    shutil.copyfile(ledger,a.out/"official_kernel_replay_ok.json")
    receipt={
        "schema":1,"status":"PASS_EXACT_ACCEPTED_A85_PUBLICATION_GATE",
        "source_commit":report["source_commit"],"baseline_main":request["baseline_main"],
        "run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
        "report_sha256":sha(a.out/"official.json"),"report_bytes":(a.out/"official.json").stat().st_size,
        "verification_script_sha256":report["verification_script_sha256"],
        "publication_modules":85,"audited_endpoints":172,"accepted_exact_reuses":85,
        "fresh_replays":0,"preexisting_keys_imported":68,"original_A6_keys_reused":17,
        "key_transport_receipt_sha256":sha(a.out/"transport/import.json"),
        "key_review_receipt_sha256":sha(a.out/"transport/review.json"),
        "official_ledger_sha256":sha(a.out/"official_kernel_replay_ok.json"),
        "proof_scope_widened":False,"protected_verifier_changed":False,
    }
    (a.out/"publication_receipt.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print(json.dumps(receipt,sort_keys=True),flush=True)

if __name__=="__main__":
    main()
