#!/usr/bin/env python3
"""Perform only the missing official replay and fresh eleven-endpoint audit."""
import contextlib,fcntl,json,os,sys,time
from pathlib import Path
from common import ROOT,OWN,BASE,PACKAGE,need,plan,sha,write_new,record,load_module,assert_snapshot
from restore_saved_objects import full_snapshot
def main():
    value,dispatch=plan()
    need(os.environ.get("GITHUB_ACTIONS")=="true" and os.environ.get("GITHUB_RUN_ATTEMPT")=="1",
         "One reviewed hosted attempt only")
    need(not os.environ.get("GH_TOKEN") and not os.environ.get("GITHUB_TOKEN"),"No credential in proof stage")
    target=value["targets"][0];q=value["accepted_quotient"]
    need(target["mode"]=="SAME_OBJECT_MISSING_VERIFICATION_ONLY","Compilation is excluded")
    with (OWN/"proof_queue.lock").open("a") as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        stage=OWN/"hosted_finite_stage";stage.mkdir(parents=True,exist_ok=False)
        receipt=stage/"receipt.json"
        state={"schema":"p196-finite-same-object-hosted-stage-v1","status":"RUNNING",
               "module":target["module"],"source_sha256":target["source_sha256"],
               "object_sha256":target["object_sha256"],"started_unix":time.time(),
               "plan_sha256":dispatch["plan_sha256"],"source_compilations":0,
               "old_dependency_compiles":0,"old_official_replays":0,"new_official_replays":0}
        record(receipt,state)
        try:
            before=full_snapshot(value)
            base=json.loads((OWN/"quotient_bootstrap_receipt.json").read_text())
            restored=json.loads((OWN/"finite_saved_objects_receipt.json").read_text())
            need(base["status"]=="PASS_EXACT27_ACCEPTED_IMPORTS" and
                 restored["status"]=="EXACT28_ACCEPTED_IMPORTS_AND_SAVED_FINITE_OBJECT_RESTORED" and
                 restored["protected_source_object_pairs"]==before,"Exact object bootstrap required")
            toolchain=ROOT/"toolchains/lean-4.19.0-linux";checker=Path(base["runtime_ready"]["checker"])
            need(sha(toolchain/"bin/lean")==value["runtime"]["lean_sha256"] and
                 sha(checker)==value["runtime"]["checker_sha256"],"Original runtime differs")
            os.environ["LEAN_SYSROOT"]=str(toolchain)
            os.environ["LD_LIBRARY_PATH"]=str(toolchain/"lib/lean")+os.pathsep+str(toolchain/"lib")
            os.environ["LEAN_PATH"]=str(BASE);os.environ["LEAN_NUM_THREADS"]="1"
            stem=BASE/Path(*target["module"].split("."))
            need(not stem.with_suffix(".olean").is_symlink() and
                 stem.with_suffix(".olean").stat().st_size==target["compiled_object"]["object_bytes"] and
                 sha(stem.with_suffix(".lean"))==target["source_sha256"] and
                 sha(stem.with_suffix(".olean"))==target["object_sha256"],"Exact regular saved finite object required")
            helper=load_module("finite_original_replay",PACKAGE/"replay_owned_module.py",
                              value["files"]["replay_owned_module.py"]["sha256"])
            helper.R=ROOT;helper.D=OWN/"finite_official_verification"
            helper.B=BASE;helper.T=toolchain;helper.C=checker
            helper.NS="P196.FoldedDFAMonitor.NativeEncodingCompleteness."
            short=target["module"].split(".")[-1]
            helper.TARGETS={short:(target["endpoint_space"],target["endpoint_suffixes"],
                                  target["source_sha256"],target["object_sha256"])}
            expected={r["module"]:{"source":r["source_sha256"],"object":r["object_sha256"]}
                      for r in value["imports"]}
            expected[q["module"]]={"source":q["source_sha256"],"object":q["object_sha256"]}
            expected[target["module"]]={"source":target["source_sha256"],"object":target["object_sha256"]}
            need(len(expected)==29 and helper.closure(target["module"])==expected,"Exact29-module logical closure")
            hist=helper.D/"transport_kernel_verification"/short
            need(not hist.exists(),"A hosted official attempt already exists; no retry")
            sys.argv=[str(PACKAGE/"replay_owned_module.py"),short]
            with (stage/"replay_driver.log").open("w") as log,contextlib.redirect_stdout(log):
                helper.main()
            official=hist/"attempt_0001/receipt.json";result=json.loads(official.read_text())
            need(result["status"]=="PASS" and result["module"]==target["module"] and
                 result["before"]==result["after"]==expected and result["endpoints"]==target["endpoints"] and
                 result["source_recompile"] is False and
                 result["checker_sha256"]==value["runtime"]["checker_sha256"] and
                 result["compiler_sha256"]==value["runtime"]["lean_sha256"] and
                 result["address_space_limit_bytes"]==8*1024**3 and result["timeout_per_step"]==1200 and
                 [s["stage"]for s in result["steps"]]==["official_kernel_replay","imported_axiom_audit"] and
                 all(s["returncode"]==0 for s in result["steps"]),"Complete unchanged official gate required")
            for step in result["steps"]:
                need(sha(official.parent/(step["stage"]+".log"))==step["log_sha256"],"Official log differs")
            assert_snapshot(before);plan()
            need(sha(toolchain/"bin/lean")==value["runtime"]["lean_sha256"] and
                 sha(checker)==value["runtime"]["checker_sha256"] and
                 sha(stem.with_suffix(".lean"))==target["source_sha256"] and
                 sha(stem.with_suffix(".olean"))==target["object_sha256"],"Runtime or target changed")
            out=OWN/"finite_exports";out.mkdir(exist_ok=False)
            for source,name in [(stem.with_suffix(".lean"),"source.lean"),(stem.with_suffix(".olean"),"module.olean"),
                                (PACKAGE/target["compile_receipt"],"compile_receipt.json"),
                                (PACKAGE/target["compile_log"],"compiler.log")]:
                write_new(out/name,source.read_bytes())
            for source in official.parent.iterdir():
                need(source.is_file(),"Unexpected official output entry")
                write_new(out/"official"/source.name,source.read_bytes())
            state.update(status="PASS_FINITE_SAME_OBJECT_ELEVEN_ENDPOINTS",ended_unix=time.time(),
                         new_official_replays=1,fresh_imported_axiom_audits=1,audit_endpoints=11,
                         official_receipt_sha256=sha(official),compile_receipt_sha256=sha(PACKAGE/target["compile_receipt"]),
                         protected_imports_unchanged=True,ledger_writes=0)
            record(receipt,state)
            record(OWN/"finite_quotient_verification.json",{
                "status":state["status"],"target":target,"stage":state,"official_replays":1,
                "axiom_audit_commands":1,"audit_endpoints":11,"source_compilations":0,
                "protected_imports":28,"actual_target_closure":29,
                "prior_local_official_attempt3":"UNKNOWN_EXECUTOR_REPLACED",
                "old_dependency_compiles":0,"old_official_replays":0,"ledger_writes":0,
                "whole_repository_verification":False})
            print(json.dumps({"status":state["status"],"module":target["module"],
                              "official_receipt_sha256":sha(official)}))
        except BaseException as error:
            state.update(status="INCOMPLETE_STOP_WITHOUT_RETRY",error=repr(error),ended_unix=time.time())
            record(receipt,state);raise
if __name__=="__main__":main()
