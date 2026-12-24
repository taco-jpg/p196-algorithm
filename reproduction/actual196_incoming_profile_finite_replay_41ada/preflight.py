#!/usr/bin/env python3
"""Require root activation of one missing same-object finite verification."""
import json,os,subprocess
from pathlib import Path
from common import ROOT,PACKAGE,REPOSITORY,need,plan,sha,record
def main():
    value,dispatch=plan()
    need(os.environ.get("GITHUB_ACTIONS")=="true" and os.environ.get("GITHUB_RUN_ATTEMPT")=="1",
         "First hosted attempt only")
    need(os.environ.get("GITHUB_REPOSITORY")==REPOSITORY and
         os.environ.get("GITHUB_REF_NAME")==dispatch["branch"] and
         dispatch["status"]=="READY_REVIEWED_FINITE_SAME_OBJECT_RECOVERY","Exact dispatch context")
    root=Path(os.environ["GITHUB_WORKSPACE"])
    head=subprocess.check_output(["git","rev-list","--parents","-n","1","HEAD"],cwd=root,text=True).split()
    need(len(head)==2 and head[0]==os.environ["GITHUB_SHA"] and
         head[1]==dispatch["expected_parent_commit"],"Exact reviewed single-parent boundary")
    need(sha(root/dispatch["workflow_path"])==dispatch["workflow_sha256"],"Workflow differs")
    review=json.loads((PACKAGE/"independent_review.json").read_text())
    need(sha(PACKAGE/"independent_review.json")==dispatch["independent_review_sha256"] and
         review["status"]=="PASS_INCOMING_PROFILE_FINITE_SAME_OBJECT_PACKET" and
         review["reviewed_commit"]==head[1] and review["plan_sha256"]==dispatch["plan_sha256"] and
         review["workflow_sha256"]==dispatch["workflow_sha256"] and
         review["modules"]==1 and review["endpoints"]==11 and review["protected_imports"]==28 and
         review["source_compilations"]==review["old_proof_replays"]==0,"Exact independent source review")
    changed=set(subprocess.check_output(["git","diff","--name-only",head[1],head[0]],cwd=root,text=True).splitlines())
    names={"dispatch.json","independent_review.json","activation.json"}
    allowed={str(PACKAGE.relative_to(root)/name)for name in names}
    need(changed<=allowed and str(PACKAGE.relative_to(root)/"dispatch.json")in changed and
         str(PACKAGE.relative_to(root)/"activation.json")in changed,"Root activation child only")
    activation=json.loads((PACKAGE/"activation.json").read_text())
    need(sha(PACKAGE/"activation.json")==dispatch["activation_sha256"] and
         activation["status"]=="CONFIRMED_PRIOR_RECEIPT_UNAVAILABLE_AFTER_EXECUTOR_REPLACEMENT" and
         activation["prior_local_official_attempt"]==3 and
         activation["terminal_receipt_available"] is False and
         activation["known_completed_successful_stages"]==[] and
         activation["root_activation"] is True and
         activation["source_sha256"]==value["targets"][0]["source_sha256"] and
         activation["object_sha256"]==value["targets"][0]["object_sha256"] and
         activation["history_sha256"]==value["files"]["history/local_interruption.json"]["sha256"],
         "Prior attempt must be conclusively unavailable without a known completed stage")
    for path in PACKAGE.rglob("*.py"):
        need(path.relative_to(PACKAGE).as_posix()in value["files"],"Unpinned executable source")
    need(len(value["imports"])==27 and len({r["module"]for r in value["imports"]})==27 and
         len(value["targets"])==1 and len(value["targets"][0]["endpoints"])==11,"Exact import/target scope")
    target=value["targets"][0];q=value["accepted_quotient"]
    need(target["module"]=="P196.FoldedDFAMonitor.NativeEncodingCompleteness.IncomingProfileQuotientTable" and
         target["mode"]=="SAME_OBJECT_MISSING_VERIFICATION_ONLY" and
         target["source_sha256"]=="5488dac52446d75605d858cee80424b331e347d966a4c4f725e098abbd6b76c4" and
         target["object_sha256"]=="1bac0de7b41834fcef4df5dce86d10033a1de70df6c5f33f584f6032cf8bab31" and
         target["compiled_object"]["object_bytes"]==1664248 and
         q["module"]=="P196.FoldedDFAMonitor.NativeEncodingCompleteness.IncomingProfileQuotient" and
         not ({target["module"],q["module"]}&{r["module"]for r in value["imports"]}),"Only saved finite target")
    need(value["runtime"]["address_space_limit_bytes"]==8*1024**3 and
         value["runtime"]["timeout_per_proof_stage_seconds"]==1200 and
         value["source_compilations"]==value["old_dependency_compiles"]==
         value["old_official_replays"]==value["solver_calls"]==0,"No new compile, old proof, or solver")
    registry=json.loads((PACKAGE/"registry.json").read_text())
    need(registry["modules"]==[target["module"]] and registry["endpoints"]==target["endpoints"],"Exact1/11 registry")
    need(not ROOT.exists(),"Fresh proof workspace required")
    record(Path(os.environ["RUNNER_TEMP"])/"incoming_finite_preflight.json",{
        "status":"PASS_REVIEWED_ROOT_ACTIVATED_SAME_OBJECT_PACKET","commit":head[0],"parent":head[1],
        "plan_sha256":dispatch["plan_sha256"],"workflow_sha256":dispatch["workflow_sha256"],
        "activation_sha256":dispatch["activation_sha256"],"modules":1,"endpoints":11,
        "proof_invocations":0})
    print("PASS_REVIEWED_ROOT_ACTIVATED_SAME_OBJECT_PACKET")
if __name__=="__main__":main()
