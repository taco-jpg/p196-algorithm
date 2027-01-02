#!/usr/bin/env python3
"""Execute the fixed nine-program batch or join all nine same-run summaries."""
from pathlib import Path
import argparse
import base64
import hashlib
import importlib.util
import json
import os
import shutil
import sys
import time
import traceback

CORE_PIN = {"bytes":20856,"sha256":"42edf3b8e333841f20110166e18756480b054706d5e5a9565ebdb73f59a5ef76","git_blob":"098d0ee4ab0357585d45385692f9789773a890b9"}
HERE = Path(__file__).resolve().parent
_raw=(HERE/"repunit_core.py").read_bytes()
_pin={"bytes":len(_raw),"sha256":hashlib.sha256(_raw).hexdigest(),
      "git_blob":hashlib.sha1(b"blob "+str(len(_raw)).encode()+b"\0"+_raw).hexdigest()}
if _pin!=CORE_PIN: raise ValueError("EXACT_REPUNIT_CORE")
_spec=importlib.util.spec_from_file_location("repunit81_core",HERE/"repunit_core.py")
K=importlib.util.module_from_spec(_spec); _spec.loader.exec_module(K)
C=K.C

def interpreter_preflight(repo,env,out):
    python=Path(sys.executable).resolve()
    found=shutil.which("node",path=os.environ.get("PATH",""))
    C.need(found is not None,"PREINSTALLED_NODE_REQUIRED_NO_INSTALL")
    node=Path(found).resolve()
    for tool in (python,node): C.regular(tool)
    before={"python":{"path":str(python),"identity":C.file_pin(python)},
            "node":{"path":str(node),"identity":C.file_pin(node)}}
    pycode=("import sys,json,resource,random,itertools; "
            "assert __debug__ and sys.flags.optimize==0 and sys.flags.isolated==1 and sys.flags.dont_write_bytecode==1; "
            "assert sys.version_info[:2]>=(3,11); "
            "assert resource.getrlimit(resource.RLIMIT_AS)==(8589934592,8589934592); "
            "assert resource.getrlimit(resource.RLIMIT_CPU)==(1200,1200); "
            "assert resource.getrlimit(resource.RLIMIT_STACK)==(67108864,67108864); "
            "assert resource.getrlimit(resource.RLIMIT_NOFILE)==(128,128); "
            "assert resource.getrlimit(resource.RLIMIT_FSIZE)==(2147483648,2147483648); "
            "assert resource.getrlimit(resource.RLIMIT_CORE)==(0,0); "
            "print(json.dumps({'version':sys.version,'version_info':list(sys.version_info[:3]),"
            "'executable':sys.executable,'assertions':__debug__,'isolated':sys.flags.isolated,"
            "'limits':{str(k):list(resource.getrlimit(k)) for k in "
            "[resource.RLIMIT_AS,resource.RLIMIT_CPU,resource.RLIMIT_STACK,resource.RLIMIT_NOFILE,resource.RLIMIT_FSIZE,resource.RLIMIT_CORE]}}))")
    nodecode=("const a=require('node:assert/strict');"
              "a.equal(123456789123456789n*987654321n,121932631234567900112635269n);"
              "const v=process.versions.node.split('.').map(Number);"
              "a.ok(v[0]>20||(v[0]===20&&v[1]>=15));"
              "a.ok(process.execArgv.includes('--disable-wasm-trap-handler'));"
              "a.ok(process.execArgv.includes('--unhandled-rejections=strict'));"
              "a.equal(process.env.NODE_OPTIONS,undefined);"
              "console.log(JSON.stringify({version:process.version,versions:process.versions,execPath:process.execPath,"
              "transportFlags:['--disable-wasm-trap-handler'],literalFlags:['--unhandled-rejections=strict']}));")
    K.checked([str(python),"-I","-B","-c",pycode],repo,env,out,"python-preflight",60,bounded=True)
    K.checked([str(node),"--disable-wasm-trap-handler","--unhandled-rejections=strict","-e",nodecode],
              repo,env,out,"node-preflight",60,bounded=True)
    result={**before,"python_report":K.strict((out/"python-preflight/stdout.log").read_bytes()),
            "node_report":K.strict((out/"node-preflight/stdout.log").read_bytes())}
    for name,tool in (("python",python),("node",node)): C.match(tool,before[name]["identity"])
    return python,node,result

def write_output(summary):
    target=os.environ.get("GITHUB_OUTPUT")
    C.need(target and Path(target).is_absolute(),"ACTUAL_JOB_OUTPUT_PATH")
    C.regular(target)
    with open(target,"a",encoding="ascii") as stream: stream.write("summary="+K.encode(summary)+"\n")

def run_batch(args,state,actual,out,env):
    batch=args.batch; C.need(type(batch) is int and 0<=batch<9,"EXACT_BATCH_NUMBER")
    C.need(args.source_root is not None,"EXACT_SOURCE_CHECKOUT")
    repo=Path(args.source_root).absolute(); ci_repo=Path(args.ci_root).absolute()
    C.need(repo==repo.resolve() and ci_repo==ci_repo.resolve() and not repo.is_symlink() and not ci_repo.is_symlink(),"ORDINARY_CHECKOUT_ROOTS")
    C.need(repo!=ci_repo and not out.is_relative_to(repo) and not out.is_relative_to(ci_repo),"EXTERNAL_EVIDENCE_ROOT")
    started=time.monotonic()
    ci=K.ci_membership(ci_repo,state,actual,env,out)
    before=K.source_membership(repo,state,env,out)
    tests_path=out/"runner-tests.json"
    K.checked([str(Path(sys.executable).resolve()),"-I","-B",str(HERE/"test_repunit.py"),"--report",str(tests_path)],
              HERE,env,out,"runner-tests",300,metadata={"scope":"40 bounded runner cases; no original program execution"})
    tests=K.strict(tests_path.read_bytes())
    C.need(tests["status"]=="PASS" and tests["tests"]==40 and tests["failures"]==tests["errors"]==tests["skipped"]==0,
           "ALL_FORTY_CASES_BEFORE_PROGRAMS")
    python,node,interpreters=interpreter_preflight(repo,env,out)
    rows=[]; failures=[]
    for entry in state["plan"]["programs"][batch*9:batch*9+9]:
        row={"index":entry["index"],"path":entry["canonical_path"],"status":"FAIL","logical_argv":entry["argv"],
             "source_before":entry["identity"],"source_after":None,"comparison":None,
             "observer":state["config"]["observer"] if entry["entrypoint"]==K.OBSERVER_ENTRY else None}
        try:
            C.need(time.monotonic()-started<=10500,"FULL_PROGRAM_BUDGET_REMAINS")
            src=K.beneath(repo,entry["canonical_path"]); C.match(src,entry["identity"],1048576)
            for name,tool in (("python",python),("node",node)): C.match(tool,interpreters[name]["identity"])
            command=K.argv(entry,python,node); row["effective_argv"]=command; name="program-%03d"%entry["index"]
            proc=K.phase(command,repo,env,out,name,1200,bounded=True,
                         metadata={"program":entry["index"],"source":entry["identity"],"literal_argv":entry["argv"],
                                   "effective_argv":command,"retry":0})
            row["process"]=K.process_record(out/name,proc)
            C.successful(proc)
            row["source_after"]=C.file_pin(src,1048576)
            C.need(K.equal(row["source_after"],entry["identity"]),"SOURCE_AFTER_LITERAL")
            if entry["historical_receipt"]:
                expected=K.beneath(repo,entry["historical_receipt"]["path"])
                C.match(expected,entry["historical_receipt"]["identity"],1048576)
                row["comparison"]=K.compare((out/name/"stdout.log").read_bytes(),expected.read_bytes())
            row["status"]="PASS"
        except BaseException as error:
            row["error"]={"type":type(error).__name__,"message":str(error)}
            failures.append({"index":entry["index"],**row["error"]})
        rows.append(row)
        C.atomic(out/("program-%03d-result.json"%entry["index"]),row,initial=True)
    after=K.snapshot(repo,state["payload"]["files"])
    C.need(K.equal(before,after),"ALL_PROTECTED_SOURCE_AFTERIMAGES")
    raw,_=K.git(repo,env,out,"source-clean-after",["status","--porcelain=v1","-z","--untracked-files=all"])
    C.need(raw==b"","SOURCE_REPOSITORY_UNMODIFIED")
    for name,tool in (("python",python),("node",node)): C.match(tool,interpreters[name]["identity"])
    C.need(time.monotonic()-started<=11700,"EXACT_BATCH_WALL")
    C.need(not failures,"PROGRAM_FAILURES_"+json.dumps(failures,sort_keys=True))
    for name,identity in state["manifest"]["files"].items(): C.match(HERE/name,identity,16777216)
    C.match(HERE/"Root-INPUT.json",state["root_pin"],1048576)
    census=K.census(out)
    summary={"schema":"p196.repunit81.batch-result.v1","status":"PASSED_NINE_LITERAL_PROGRAMS",
             "batch":batch,"indices":[r["index"] for r in rows],"Root":state["root_pin"],"controls":state["manifest_pin"],
             "source":state["config"]["source"],"binding":actual,"ci":ci,"programs":rows,"before":before,"after":after,
             "interpreters":interpreters,"observer_path":str(HERE/"observe_completion.cjs"),"tests":tests,
             "evidence":{"bytes":census["bytes"],"files":len(census["files"])},"withdrawn_18_state_claim":"REMAINS_WITHDRAWN",
             "custody":"COMPLETE_LOCAL_FILES_UPLOAD_REQUIRED","program_edits":0,"retries":0,
             "native_acceptance":False,"format_or_main_grant":False}
    C.atomic(out/"batch-result.json",summary,initial=True)
    census=K.census(out)
    summary["evidence"]={"bytes":census["bytes"],"files":len(census["files"])}
    # External summary includes batch-result bytes; no circular self-hash is invented.
    C.atomic(out/"evidence-index.json",census,initial=True)
    return summary

def aggregate(args,state,actual,out,env):
    ci_root=Path(args.ci_root).absolute(); C.need(ci_root==ci_root.resolve() and not ci_root.is_symlink(),"ORDINARY_CI_ROOT")
    ci=K.ci_membership(ci_root,state,actual,env,out); values=[]
    C.need(args.batch_inputs is not None,"COMPLETE_BATCH_TRANSFER_DIRECTORY")
    transfer=Path(args.batch_inputs).absolute()
    C.need(transfer==out.parent/"repunit81-transfer" and not transfer.is_symlink(),"EXACT_BATCH_TRANSFER_LOCATION")
    names=["batch-%02d.b64"%i for i in range(9)]
    C.need(sorted(p.name for p in transfer.iterdir())==names,"ALL_NINE_TRANSFER_FILES")
    saved=out/"batch-inputs"; saved.mkdir(mode=0o700)
    for index,name in enumerate(names):
        path=K.beneath(transfer,name); identity=C.file_pin(path,1398104)
        raw=path.read_bytes(); C.need(K.pin(raw)==identity and raw,"NO_SKIPPED_BATCH_"+str(index))
        values.append(K.decode(raw.decode("ascii")))
        with (saved/name).open("xb") as stream: stream.write(raw)
    coverage=K.summaries(values,state,actual)
    result={"schema":"p196.repunit81.literal-replay-result.v1",
            "status":"PASSED_81_LITERAL_PROGRAM_EXECUTIONS_AND_9_HISTORICAL_JSON_COMPARISONS",
            "Root":state["root_pin"],"controls":state["manifest_pin"],"source":state["config"]["source"],
            "binding":actual,"ci":ci,"coverage":coverage,"batches":values,
            "full_stream_custody":"NINE_NEW_SAME_RUN_ARTIFACTS_REQUIRE_SEPARATE_COMPLETE_BYTE_ADMISSION",
            "withdrawn_18_state_claim":"REMAINS_WITHDRAWN","prior_execution_credit":0,
            "native_acceptance":False,"format_or_main_grant":False}
    C.atomic(out/"aggregate-result.json",result,initial=True)
    return result

def emit_result(result):
    raw=C.encoded(result); C.need(len(raw)<=4194304,"COMPLETE_AGGREGATE_RECEIPT_BOUND")
    encoded=base64.b64encode(raw).decode("ascii"); identity=K.pin(raw)
    print("P196_REPUNIT81_RESULT_BEGIN "+json.dumps(identity,sort_keys=True,separators=(",",":")),flush=True)
    for offset in range(0,len(encoded),4096): print("P196_REPUNIT81_RESULT_DATA "+encoded[offset:offset+4096],flush=True)
    print("P196_REPUNIT81_RESULT_END "+identity["sha256"],flush=True)

def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("mode",choices=["batch","aggregate"])
    parser.add_argument("--root-sha256",required=True); parser.add_argument("--controls-sha256",required=True)
    parser.add_argument("--ci-root",required=True); parser.add_argument("--source-root")
    parser.add_argument("--batch",type=int); parser.add_argument("--batch-inputs"); parser.add_argument("--output",required=True)
    args=parser.parse_args()
    job="repunit81-b%02d"%args.batch if args.mode=="batch" and args.batch is not None else "repunit81-aggregate"
    temp=Path(os.environ.get("RUNNER_TEMP","")).resolve(); C.need(temp.is_dir() and str(temp)!="/","ACTUAL_RUNNER_TEMP")
    out=Path(args.output).absolute()
    C.need(out==temp/job and not out.exists() and not out.is_symlink(),"NEW_EXACT_OWNED_OUTPUT")
    out.mkdir(mode=0o700); failure=None; result=None
    try:
        state=K.selected(args.root_sha256,args.controls_sha256); actual=K.binding(state["root"],job)
        C.enable_reaping()
        home=out/"home"; home.mkdir(mode=0o700); temporary=out/"temporary"; temporary.mkdir(mode=0o700)
        env=K.environment(home,temporary)
        C.atomic(out/"execution-input.json",{"Root":state["root_pin"],"binding":actual,"configuration":K.CONFIG_PIN,
                  "controls":state["manifest_pin"],"environment":env,"mode":args.mode,"batch":args.batch},initial=True)
        result=run_batch(args,state,actual,out,env) if args.mode=="batch" else aggregate(args,state,actual,out,env)
    except BaseException as error:
        failure={"schema":"p196.repunit81.failure.v1","status":"FAILED_NO_RETRY",
                 "error":{"type":type(error).__name__,"message":str(error)},"traceback":traceback.format_exc(),
                 "mode":args.mode,"batch":args.batch}
        C.atomic(out/"failure.json",failure,initial=True)
        print("REPUNIT81_FAILURE "+type(error).__name__+": "+str(error),file=sys.stderr,flush=True)
    finally:
        cleanup=C.cleanup_owned()
        if cleanup!={"killed":[],"remaining":{}}:
            C.atomic(out/"final-cleanup.json",cleanup,initial=True); failure=failure or {"error":"OWNED_DESCENDANT_REMAINS"}
        try:
            census=K.census(out)
            index_pin=C.atomic(out/"evidence-index.json",census,initial=not (out/"evidence-index.json").exists())
            C.need(census["bytes"]+index_pin["bytes"]<=1073741824,"COMPLETE_INDEX_INCLUDED_IN_EVIDENCE_BOUND")
            if result is not None and args.mode=="aggregate":
                C.need(result["coverage"]["evidence_bytes"]+census["bytes"]+index_pin["bytes"]<=1073741824,"ALL_TEN_JOBS_WITHIN_EXISTING_GIB")
            if result is not None and args.mode=="batch":
                result["evidence"]={"bytes":census["bytes"]+index_pin["bytes"],"files":len(census["files"])+1,"index":index_pin}
                result["artifact_name"]="p196-repunit81-%s-%s-b%02d"%(actual["GITHUB_RUN_ID"],actual["GITHUB_RUN_ATTEMPT"],args.batch)
        except BaseException as error:
            failure=failure or {"error":str(error)}
            C.atomic(out/"evidence-census-failure.json",{"error":str(error)},initial=True)
    if failure is None and result is not None:
        if args.mode=="batch": write_output(result)
        else: emit_result(result)
        return 0
    return 1
if __name__=="__main__":
    raise SystemExit(main())
