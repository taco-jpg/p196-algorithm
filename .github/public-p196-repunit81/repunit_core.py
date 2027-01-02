#!/usr/bin/env python3
"""Exact source, process, receipt, and same-run joins for the finite repunit81 domain."""
from pathlib import Path
import base64
import hashlib
import importlib.util
import json
import math
import os
import re
import shutil
import stat
import sys

COMMON_PIN = {"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"}
CONFIG_PIN = {"bytes":2932,"sha256":"bdc6be8708049a5232f268ec083b1955ae228ff600df88b7ffe5bab52e456148","git_blob":"b4e85ca0a2060eeb04eefd269a543f9cdb5aa737"}
HERE = Path(__file__).resolve().parent
BRANCH = "organization/physical-reorganization-checkpoint-35"
PACKAGE = ".github/public-p196-repunit81"
WORKFLOW = ".github/workflows/p196-repunit81.yml"
OBSERVER_ENTRY = "WHOLE_LITERAL_SCRIPT_COMPLETION_VALUE"
CONTROL_NAMES = {"public_common.py","bounded_exec.py","repunit_core.py","repunit_native.py","test_repunit.py",
                 "observe_completion.cjs","PLAN.json","PAYLOAD.json","NATIVE_PROVIDERS.json","configuration.json"}
ROOT_FIELDS = {"schema","mode","repository","branch","workflow","workflow_path","run_number","attempt",
               "ci_parent","ci_tree","ci_files","source","configuration","controls","programs",
               "historical_receipts","protected_files","process","batch_wall_seconds","maximum_parallel_batches",
               "program_edits","original_Actions_requests","retries","withdrawn_18_state_claim",
               "native_acceptance","format_grant","main_grant"}

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
_raw=(HERE/"public_common.py").read_bytes()
if pin(_raw)!=COMMON_PIN: raise ValueError("EXACT_LITERAL_COMMON")
_spec=importlib.util.spec_from_file_location("repunit81_literal_common",HERE/"public_common.py")
C=importlib.util.module_from_spec(_spec); _spec.loader.exec_module(C)

def equal(a,b):
    if type(a) is not type(b): return False
    if isinstance(a,dict): return set(a)==set(b) and all(equal(a[k],b[k]) for k in a)
    if isinstance(a,list): return len(a)==len(b) and all(equal(x,y) for x,y in zip(a,b))
    return a==b

def strict(raw):
    value=C.strict(raw)
    def visit(item):
        C.need(type(item) in (dict,list,str,int,float,bool,type(None)),"PLAIN_JSON_VALUE")
        if type(item) is float: C.need(math.isfinite(item),"FINITE_JSON_NUMBER")
        if type(item) is dict:
            for key,val in item.items(): C.need(type(key) is str,"JSON_STRING_KEY"); visit(val)
        if type(item) is list:
            for val in item: visit(val)
    visit(value)
    return value

def safe_relative(value):
    C.need(isinstance(value,str) and value and not value.startswith("/") and "\\" not in value
           and not any(c in value for c in "\0\r\n")
           and all(x not in ("",".","..") for x in value.split("/")),"EXACT_RELATIVE_PATH")
    return value

def beneath(root,relative):
    root=Path(root).absolute(); path=root
    C.need(not root.is_symlink() and root.resolve()==root,"ORDINARY_SOURCE_ROOT")
    for part in safe_relative(relative).split("/"):
        path=path/part; C.need(not path.is_symlink(),"NO_SYMLINK_SOURCE_COMPONENT")
    C.need(path.resolve().is_relative_to(root),"SOURCE_PATH_CONTAINMENT")
    return path

def snapshot(root,files):
    rows=[]
    for row in files:
        path=beneath(root,row["path"]); st=C.regular(path)
        C.need(stat.S_IMODE(st.st_mode)&0o111==0,"EXACT_NONEXECUTABLE_SOURCE_MODE")
        C.match(path,row["identity"],1048576)
        rows.append({"path":row["path"],"mode":"100644","identity":C.file_pin(path,1048576)})
    return rows

def validate_plan(plan,payload,cfg):
    C.need(plan["schema"]=="p196.repunit81.literal-replay-plan.v1","EXACT_PLAN_SCHEMA")
    C.need(equal(plan["source"],cfg["source"]) and equal(payload["source"],cfg["source"]),"EXACT_PLAN_SOURCE")
    rows=plan["programs"]; files=payload["files"]
    C.need(len(rows)==81 and len(files)==90 and len({r["path"] for r in files})==90,"EXACT_81_AND_90")
    bypath={r["path"]:r for r in files}
    C.need(sum(r["identity"]["bytes"] for r in rows)==182966,"EXACT_PROGRAM_BYTE_COUNT")
    C.need([r["canonical_path"] for r in rows]==sorted(r["canonical_path"] for r in rows),"EXACT_CANONICAL_ORDER")
    receipts=[]
    for index,row in enumerate(rows):
        path=safe_relative(row["canonical_path"])
        C.need(row["index"]==index and row["batch"]==index//9
               and row["program_id"]=="repunit81-%03d"%(index+1),"EXACT_INDEX_AND_BATCH")
        C.need(path in bypath and equal(bypath[path]["identity"],row["identity"]),"COMPLETE_SELECTED_SOURCE")
        C.need(row["arguments"]==[] and row["runtime_arguments_read"] is False
               and row["external_source_imports"]==[] and row["file_reads"]==[]
               and row["file_writes"]==[] and row["network_access"]==[],"EXACT_STANDALONE_DOMAIN")
        expected=(["python3","-I","-B",path] if row["runtime"]=="CPython" else
                  ["node","--unhandled-rejections=strict",path])
        if row["entrypoint"]==OBSERVER_ENTRY:
            expected=["node","--unhandled-rejections=strict","controls/observe_completion.cjs",path]
        C.need(row["argv"]==expected and row["entrypoint"] in ("DIRECT_LITERAL_FILE",OBSERVER_ENTRY),"EXACT_ORIGINAL_ARGV")
        receipt=row["historical_receipt"]
        if receipt:
            C.need(receipt["path"] in bypath and equal(bypath[receipt["path"]]["identity"],receipt["identity"]),
                   "EXACT_HISTORICAL_RECEIPT")
            receipts.append(receipt["path"])
    C.need(len(receipts)==9 and len(set(receipts))==9,"NINE_DISTINCT_ORIGINAL_RECEIPTS")
    C.need(sum(r["entrypoint"]==OBSERVER_ENTRY for r in rows)==3,"THREE_PINNED_OBSERVERS")
    for row in files:
        C.need(row["mode"]=="100644" and row["type"]=="blob"
               and equal(pin(row["body"].encode("utf-8")),row["identity"]),"WHOLE_LITERAL_PAYLOAD")
    C.need(set(bypath)=={r["canonical_path"] for r in rows}|set(receipts),"NO_UNRELATED_PAYLOAD")
    C.need(plan["Root_selection"] is None and plan["actual_CI"] is None
           and plan["actual_run"] is None and plan["actual_execution"] is None,"INERT_ORIGINAL_PLAN")
    return bypath

def validate_root(root,cfg,manifest_pin):
    C.need(set(root)==ROOT_FIELDS and root["schema"]=="p196.repunit81.Root-input.v1"
           and root["mode"]=="EXECUTE_81_LITERAL_PROGRAMS","EXACT_ROOT_FIELDS")
    expected={"repository":cfg["repository"],"branch":BRANCH,"workflow":cfg["workflow_name"],
              "workflow_path":WORKFLOW,"source":cfg["source"],"configuration":CONFIG_PIN,"controls":manifest_pin,
              "programs":81,"historical_receipts":9,"protected_files":90,"process":cfg["process"],
              "batch_wall_seconds":11700,"maximum_parallel_batches":2,"program_edits":0,
              "original_Actions_requests":0,"retries":0,"withdrawn_18_state_claim":"REMAINS_WITHDRAWN",
              "native_acceptance":False,"format_grant":False,"main_grant":False}
    for key,value in expected.items(): C.need(equal(root[key],value),"ROOT_SELECTION_"+key)
    C.need(re.fullmatch("[0-9a-f]{40}",root["ci_parent"]) and re.fullmatch("[0-9a-f]{40}",root["ci_tree"])
           and type(root["ci_files"]) is int and root["ci_files"]>0,"ROOT_NATIVE_BASIS")
    C.need(type(root["run_number"]) is int and root["run_number"]>0 and type(root["attempt"]) is int and root["attempt"]==1,"EXACT_FIRST_ATTEMPT")
    return root

def selected(root_sha,manifest_sha):
    C.need(re.fullmatch("[0-9a-f]{64}",root_sha) and re.fullmatch("[0-9a-f]{64}",manifest_sha),"EXTERNAL_WHOLE_PINS")
    manifest_raw=(HERE/"controls.json").read_bytes()
    C.need(len(manifest_raw)<=1048576 and hashlib.sha256(manifest_raw).hexdigest()==manifest_sha,"WHOLE_CONTROLS")
    manifest=strict(manifest_raw)
    C.need(manifest["schema"]=="p196.repunit81.control-files.v1" and set(manifest)=={"schema","files"}
           and set(manifest["files"])==CONTROL_NAMES,"EXACT_TEN_CONTROL_FILES")
    for name,p in manifest["files"].items(): C.match(beneath(HERE,name),p,16777216)
    C.match(HERE/"configuration.json",CONFIG_PIN,1048576)
    cfg=strict((HERE/"configuration.json").read_bytes())
    for name,key in [("PLAN.json","plan"),("PAYLOAD.json","payload"),("NATIVE_PROVIDERS.json","native_provider_proof"),
                     ("observe_completion.cjs","observer"),("public_common.py","common")]:
        C.match(HERE/name,cfg[key],16777216)
    plan=strict((HERE/"PLAN.json").read_bytes()); payload=strict((HERE/"PAYLOAD.json").read_bytes())
    validate_plan(plan,payload,cfg)
    root_raw=(HERE/"Root-INPUT.json").read_bytes()
    C.need(len(root_raw)<=1048576 and hashlib.sha256(root_raw).hexdigest()==root_sha,"WHOLE_EXTERNAL_ROOT")
    root=validate_root(strict(root_raw),cfg,pin(manifest_raw))
    return {"root":root,"root_pin":pin(root_raw),"manifest":manifest,"manifest_pin":pin(manifest_raw),
            "config":cfg,"plan":plan,"payload":payload}

def binding(root,job):
    expected={"GITHUB_REPOSITORY":root["repository"],"GITHUB_REF":"refs/heads/"+BRANCH,
              "GITHUB_WORKFLOW":root["workflow"],"GITHUB_EVENT_NAME":"push","GITHUB_JOB":job,
              "GITHUB_RUN_NUMBER":str(root["run_number"]),"GITHUB_RUN_ATTEMPT":"1",
              "GITHUB_WORKFLOW_REF":root["repository"]+"/"+WORKFLOW+"@refs/heads/"+BRANCH}
    for key,value in expected.items(): C.need(os.environ.get(key)==value,"ACTUAL_RUNTIME_"+key)
    C.need(re.fullmatch("[0-9a-f]{40}",os.environ.get("GITHUB_SHA","")),"ACTUAL_CI_HEAD")
    C.need(re.fullmatch("[1-9][0-9]*",os.environ.get("GITHUB_RUN_ID","")),"ACTUAL_RUN_ID")
    return {key:os.environ[key] for key in sorted([*expected,"GITHUB_SHA","GITHUB_RUN_ID"])}

def environment(home,tmp):
    env=C.clean_environment(home,tmp,"/usr/local/bin:/usr/bin:/bin"); env.pop("LEAN_NUM_THREADS",None)
    for name in ("NODE_OPTIONS","PYTHONPATH","PYTHONHOME","PYTHONOPTIMIZE"):
        C.need(name not in env,"EMPTY_INTERPRETER_OVERRIDE")
    return env

def argv(row,python,node,observer_path=None):
    path=row["canonical_path"]
    if row["runtime"]=="CPython":
        C.need(row["argv"]==["python3","-I","-B",path],"LITERAL_PYTHON_COMMAND")
        return [str(python),"-I","-B",path]
    C.need(row["runtime"]=="Node.js","EXACT_INTERPRETER")
    if row["entrypoint"]==OBSERVER_ENTRY:
        C.need(row["argv"]==["node","--unhandled-rejections=strict","controls/observe_completion.cjs",path],
               "LITERAL_OBSERVER_COMMAND")
        return [str(node),"--disable-wasm-trap-handler","--unhandled-rejections=strict",str(observer_path or HERE/"observe_completion.cjs"),path]
    C.need(row["argv"]==["node","--unhandled-rejections=strict",path],"LITERAL_NODE_COMMAND")
    return [str(node),"--disable-wasm-trap-handler","--unhandled-rejections=strict",path]

def process_record(directory,record):
    return {"receipt":C.file_pin(directory/"receipt.json",1048576),"status":record["status"],
            "streams":record["streams"],"complete_streams":record["complete_streams"],"returncode":record["returncode"],
            "overflow":record["overflow"],"cleanup":record["cleanup"],"interrupted_signal":record["interrupted_signal"]}

def phase(command,cwd,env,out,name,seconds=60,cap=16777216,metadata=None,bounded=False):
    C.need(re.fullmatch("[a-z0-9_-]+",name),"EXACT_PHASE_NAME")
    if bounded: command=[str(Path(sys.executable).resolve()),"-I","-B",str(HERE/"bounded_exec.py"),"--",*command]
    return C.run(command,cwd,env,out/name,seconds,log_cap=cap,metadata=metadata)

def checked(*args,**kwargs):
    record=phase(*args,**kwargs); C.successful(record); return record

def git(repo,env,out,name,args):
    target=Path(shutil.which("git",path=env["PATH"]) or "").resolve(); C.need(target.is_file(),"ACTUAL_GIT_TOOL")
    record=checked([str(target),"--no-replace-objects","--no-lazy-fetch","--no-optional-locks",
                    "-c","core.hooksPath=/dev/null",*args],repo,env,out,name,60)
    return (out/name/"stdout.log").read_bytes(),record

def ci_membership(repo,state,actual,env,out):
    root=state["root"]
    raw,_=git(repo,env,out,"ci-parents",["rev-list","--parents","-n","1","HEAD"])
    C.need(raw.decode("ascii").strip().split()==[actual["GITHUB_SHA"],root["ci_parent"],root["source"]["commit"]],
           "EXACT_CURRENT_CI_PARENTS")
    paths=sorted([PACKAGE+"/"+n for n in CONTROL_NAMES|{"controls.json","Root-INPUT.json"}]+[WORKFLOW])
    C.need(len(paths)==13,"THIRTEEN_ADDITIONS")
    raw,_=git(repo,env,out,"ci-additions",["diff-tree","--no-commit-id","--name-status","--no-renames","-r","-z",
                                         root["ci_parent"],"HEAD"])
    parts=raw.split(b"\0"); C.need(parts[-1]==b"" and len(parts)==2*len(paths)+1,"EXACT_ADDITIVE_CI_DIFF")
    C.need(sorted((parts[i].decode("ascii"),parts[i+1].decode("utf-8")) for i in range(0,len(parts)-1,2))
           ==[("A",path) for path in paths],"ONLY_THIRTEEN_NEW_CONTROL_FILES")
    raw,_=git(repo,env,out,"ci-file-count",["ls-tree","-r","-z","--name-only","HEAD"])
    C.need(raw.endswith(b"\0") and len(raw.split(b"\0"))-1==root["ci_files"]+13,"EXACT_CI_FILE_COUNT")
    raw,_=git(repo,env,out,"ci-clean",["status","--porcelain=v1","-z","--untracked-files=all"])
    C.need(raw==b"","UNCHANGED_CI_WORKTREE")
    return {"head":actual["GITHUB_SHA"],"parents":[root["ci_parent"],root["source"]["commit"]],"additions":13,
            "workflow":C.file_pin(beneath(repo,WORKFLOW),1048576),"control_files":state["manifest"]["files"],
            "Root":state["root_pin"],"controls":state["manifest_pin"]}

def source_membership(repo,state,env,out):
    source=state["config"]["source"]
    raw,_=git(repo,env,out,"source-head",["rev-parse","HEAD"])
    C.need(raw.decode("ascii").strip()==source["commit"],"EXACT_SOURCE_COMMIT")
    raw,_=git(repo,env,out,"source-root",["rev-parse","HEAD^{tree}"])
    C.need(raw.decode("ascii").strip()==source["tree"],"EXACT_SOURCE_TREE")
    files=state["payload"]["files"]
    raw,_=git(repo,env,out,"source-members",["ls-tree","-r","-z","HEAD","--",*[r["path"] for r in files]])
    entries={}
    for line in raw.split(b"\0"):
        if not line: continue
        modekind,path=line.split(b"\t",1); mode,kind,sha=modekind.decode("ascii").split(); path=path.decode("utf-8")
        C.need(path not in entries,"DISTINCT_ACTUAL_SOURCE_MEMBER"); entries[path]={"mode":mode,"type":kind,"sha":sha}
    C.need(set(entries)=={r["path"] for r in files},"ALL_90_CURRENT_MEMBERS")
    for row in files:
        C.need(entries[row["path"]]=={"mode":"100644","type":"blob","sha":row["identity"]["git_blob"]},"EXACT_NATIVE_SOURCE_MEMBER")
    raw,_=git(repo,env,out,"source-clean-before",["status","--porcelain=v1","-z","--untracked-files=all"])
    C.need(raw==b"","CLEAN_SOURCE_BEFORE")
    return snapshot(repo,files)

def compare(stdout,expected):
    C.need(equal(strict(stdout),strict(expected)),"COMPLETE_HISTORICAL_JSON_EQUALITY")
    return {"status":"EXACT_COMPLETE_JSON_VALUE_EQUAL","stdout":pin(stdout),"original":pin(expected)}

def census(out,limit=1073741824):
    rows=[]; total=0
    for path in sorted(out.rglob("*")):
        C.need(not path.is_symlink(),"NO_EVIDENCE_SYMLINK")
        if path.is_dir(): continue
        relative=path.relative_to(out).as_posix()
        if relative=="evidence-index.json": continue
        identity=C.file_pin(path,limit); total+=identity["bytes"]
        C.need(total<=limit,"COMPLETE_EVIDENCE_AGGREGATE_BOUND"); rows.append({"path":relative,"identity":identity})
    C.need(len(rows)<=1000,"BOUNDED_EVIDENCE_FILE_COUNT")
    return {"schema":"p196.repunit81.evidence-index.v1","files":rows,"bytes":total,"complete":True}

def encode(value):
    raw=C.encoded(value); C.need(len(raw)<=1048576,"COMPLETE_BATCH_SUMMARY_BOUND")
    return base64.b64encode(raw).decode("ascii")

def decode(value):
    C.need(isinstance(value,str) and len(value)<=1398104,"BOUNDED_COMPLETE_BATCH_BASE64")
    raw=base64.b64decode(value,validate=True)
    C.need(len(raw)<=1048576 and base64.b64encode(raw).decode("ascii")==value,"CANONICAL_COMPLETE_BATCH_BASE64")
    return strict(raw)

def summaries(values,state,actual):
    C.need(len(values)==9 and {s.get("batch") for s in values}==set(range(9)),"NINE_COMPLETE_BATCHES")
    all_rows=[]; total=0
    expected_before=[{"path":r["path"],"mode":"100644","identity":r["identity"]} for r in state["payload"]["files"]]
    for batch,s in enumerate(sorted(values,key=lambda s:s["batch"])):
        C.need(s["schema"]=="p196.repunit81.batch-result.v1" and s["status"]=="PASSED_NINE_LITERAL_PROGRAMS","SUCCESSFUL_BATCH_RECORD")
        C.need(equal(s["Root"],state["root_pin"]) and equal(s["controls"],state["manifest_pin"])
               and equal(s["source"],state["config"]["source"]),"SAME_SELECTED_ROOT_AND_SOURCE")
        for key in ("GITHUB_REPOSITORY","GITHUB_REF","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_NUMBER","GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW_REF"):
            C.need(s["binding"][key]==actual[key],"SAME_ACTUAL_RUN_"+key)
        C.need(s["binding"]["GITHUB_JOB"]=="repunit81-b%02d"%batch,"EXACT_PRODUCING_JOB")
        C.need(s["indices"]==list(range(batch*9,batch*9+9)) and len(s["programs"])==9,"EXACT_BATCH_DOMAIN")
        C.need(isinstance(s["observer_path"],str) and Path(s["observer_path"]).is_absolute()
               and s["observer_path"].endswith("/"+PACKAGE+"/observe_completion.cjs"),"EXACT_OBSERVER_LOCATION")
        C.need(equal(s["before"],expected_before) and equal(s["after"],expected_before),"ALL_90_BEFORE_AFTER_LITERAL")
        C.need(s["tests"]["status"]=="PASS" and s["tests"]["failures"]==s["tests"]["errors"]==s["tests"]["skipped"]==0
               and s["tests"]["tests"]==40,"FORTY_ACTUAL_RUNNER_CASES")
        C.need(s["retries"]==0 and s["program_edits"]==0 and s["native_acceptance"] is False
               and s["withdrawn_18_state_claim"]=="REMAINS_WITHDRAWN","UNCHANGED_SCOPE")
        for row in s["programs"]:
            C.need(type(row["index"]) is int and row["index"] in s["indices"],"SELECTED_PROGRAM_INDEX")
            expected=state["plan"]["programs"][row["index"]]
            C.need(row["path"]==expected["canonical_path"] and equal(row["source_before"],expected["identity"])
                   and equal(row["source_after"],expected["identity"]),"EXACT_EXECUTED_SOURCE")
            C.need(row["status"]=="PASS" and row["logical_argv"]==expected["argv"],"EXACT_EXECUTED_COMMAND")
            expected_argv=argv(expected,s["interpreters"]["python"]["path"],s["interpreters"]["node"]["path"],s["observer_path"])
            C.need(row["effective_argv"]==expected_argv,"EXACT_EFFECTIVE_INTERPRETER_PREFIX")
            process=row["process"]
            C.need(process["status"]=="PASSED" and process["complete_streams"] is True and type(process["returncode"]) is int
                   and process["returncode"]==0 and process["overflow"] is False
                   and process["cleanup"]=={"killed":[],"remaining":{}} and process["interrupted_signal"] is None,"COMPLETE_SUCCESSFUL_PROCESS")
            C.need(set(process["streams"])=={"stdout","stderr"},"BOTH_COMPLETE_PROGRAM_STREAMS")
            C.need(sum(p["bytes"] for p in process["streams"].values())<=16777216,"ORIGINAL_COMBINED_STREAM_BOUND")
            receipt=expected["historical_receipt"]
            if receipt:
                C.need(row["comparison"]["status"]=="EXACT_COMPLETE_JSON_VALUE_EQUAL"
                       and equal(row["comparison"]["original"],receipt["identity"])
                       and equal(row["comparison"]["stdout"],{k:process["streams"]["stdout"][k] for k in ("bytes","sha256","git_blob")}),
                       "NINE_ORIGINAL_RECEIPT_JOINS")
            else: C.need(row["comparison"] is None,"NO_INVENTED_RECEIPT")
            C.need(equal(row["observer"],state["config"]["observer"] if expected["entrypoint"]==OBSERVER_ENTRY else None),
                   "EXACT_OBSERVER_CLASSIFICATION")
            all_rows.append(row)
        C.need(type(s["evidence"]["bytes"]) is int and s["evidence"]["bytes"]>=s["evidence"]["index"]["bytes"]
               and type(s["evidence"]["files"]) is int and s["evidence"]["files"]>0,"COMPLETE_EVIDENCE_SIZE")
        total+=s["evidence"]["bytes"]; C.need(total<=1073741824,"ALL_BATCH_EVIDENCE_WITHIN_EXISTING_GIB")
    C.need(sorted(r["index"] for r in all_rows)==list(range(81)),"ALL_81_EXACTLY_ONCE")
    C.need(sum(r["comparison"] is not None for r in all_rows)==9,"NINE_COMPLETE_COMPARISONS")
    C.need(sum(r["observer"] is not None for r in all_rows)==3,"THREE_COMPLETE_OBSERVATIONS")
    return {"programs":81,"historical_receipts":9,"protected_files":90,"program_streams":162,
            "evidence_bytes":total,"indices":list(range(81))}
