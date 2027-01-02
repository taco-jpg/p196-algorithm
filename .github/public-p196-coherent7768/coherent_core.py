#!/usr/bin/env python3
"""One same-run object family; fresh dependent compilation and no inherited replay."""
from pathlib import Path, PurePosixPath
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat

PACKAGE=Path(__file__).resolve().parent
SHARED=PACKAGE.parent/"public-p196-shared"
SHARED_PINS={
 "public_common.py":{"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"},
 "public_products.py":{"bytes":12038,"sha256":"72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a","git_blob":"207950cdae8129a5ef8e5e6d2ca7dca24f953a1e"},
 "public_report.py":{"bytes":6718,"sha256":"5807557e384cf7783830a2be629f6591e0720617cf8b3cc8efb1503060e10a96","git_blob":"45b0a1654722ff8edaa3aa7e568f8402997fceaf"}
}
def shared(name):
    path=SHARED/name
    if SHARED.is_symlink() or SHARED.resolve().parent!=PACKAGE.parent:
        raise ValueError("Exact ordinary shared-control sibling")
    if path.is_symlink() or not path.is_file() or path.stat().st_size>1048576:
        raise ValueError("Ordinary bounded immutable shared source")
    raw=path.read_bytes()
    pin={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
         "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if pin!=SHARED_PINS[name]:raise ValueError("Exact shared source: "+name)
    spec=importlib.util.spec_from_file_location("coherent_"+name[:-3],path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    if path.read_bytes()!=raw:raise ValueError("Shared source changed during import")
    return value
C=shared("public_common.py")
P=shared("public_products.py")
V=shared("public_report.py")

COUNTS={"old_modules":7526,"new_modules":242,"modules":7768,"old_inputs":8230,
        "inputs":8477,"lean_leaves":8467,"old_registry_fragments":689,
        "registry_fragments":694,"added_registry_fragments":5,
        "new_public_queries":1031,"dependency_memberships":159,"distinct_dependencies":137}
CAPS={"max_files":65536,"max_file_bytes":2147483648,"max_total_bytes":68719476736}
RESOURCE={"address_space_bytes":8589934592,"cpu_seconds_per_native_call":1200,
          "wall_seconds_per_native_call":1200,"stack_bytes":67108864,"lean_threads":1,
          "replay_jobs":1,"replay_batch_size":1,"replay_chunk_size":1,"inherited_replay_keys":0,
          "job_wall_seconds":20880,"setup_wall_seconds":900,"verifier_wall_seconds":18480}
PROVIDER_KEYS=("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_REF","GITHUB_RUN_ID",
               "GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW","GITHUB_EVENT_NAME")
MODULE=re.compile(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+")
NAME=re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
MANIFEST_CAP=16777216
PART_CAP=4194304
PART_ROWS=1024

def same(observed,expected,label):
    def exact(a,b):
        if type(a) is not type(b):return False
        if isinstance(a,dict):return set(a)==set(b) and all(exact(a[k],b[k]) for k in a)
        if isinstance(a,(list,tuple)):return len(a)==len(b) and all(exact(x,y) for x,y in zip(a,b))
        return a==b
    C.need(exact(observed,expected),label)

def identity(value,label):
    C.need(isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"}
           and type(value["bytes"]) is int and 0<=value["bytes"]<=2147483648
           and isinstance(value["sha256"],str) and re.fullmatch("[0-9a-f]{64}",value["sha256"])
           and isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]),label)
    return value

def bounded_json(path,cap=MANIFEST_CAP):
    C.regular(path)
    C.need(Path(path).stat().st_size<=cap,"Bounded JSON before complete read")
    raw=Path(path).read_bytes()
    C.need(len(raw)<=cap,"Complete bounded JSON")
    return raw,C.strict(raw)

def same_provider(value,current,job):
    C.need(isinstance(value,dict),"Whole provider object")
    for key in PROVIDER_KEYS:
        C.need(type(value.get(key)) is str and value[key]==current[key],"Exact same-run provider "+key)
    C.need(value.get("GITHUB_JOB")==job,"Exact original producer job")

def artifact_row(row,name,used):
    C.need(isinstance(row,dict) and set(row)=={"artifact_id","artifact_digest","artifact_name"}
           and isinstance(row["artifact_id"],str) and re.fullmatch("[1-9][0-9]*",row["artifact_id"])
           and row["artifact_id"] not in used
           and isinstance(row["artifact_digest"],str) and re.fullmatch("[0-9a-f]{64}",row["artifact_digest"])
           and row["artifact_name"]==name,"Unique exact same-run artifact role")
    used.add(row["artifact_id"])
    return row

def delivery_check(row,provider,mode,Root_input,old_Root):
    expected={"schema","stage","provider","Root_input","old_Root_input","old_evidence","original_endpoint_requests"}
    expected|={"old_products"} if mode=="compile" else {"coherent_products","compile_evidence"}
    C.need(isinstance(row,dict) and set(row)==expected and row.get("schema")=="p196.coherent7768.same-run-delivery.v1"
           and row.get("stage")==mode and type(row.get("original_endpoint_requests")) is int
           and row["original_endpoint_requests"]==0,"Exact finite same-run delivery")
    same_provider(row["provider"],provider,"coherent_compile" if mode=="compile" else "coherent_verify")
    same(row["Root_input"],Root_input,"Current same-run artifact Root input")
    same(row["old_Root_input"],old_Root,"Original source authority is retained")
    suffix=provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"];used=set()
    artifact_row(row["old_evidence"],"p196-completed-evidence-"+suffix+"-verify",used)
    if mode=="verify":
        artifact_row(row["coherent_products"],"p196-coherent7768-"+suffix,used)
        artifact_row(row["compile_evidence"],"p196-coherent-evidence-"+suffix+"-compile",used)
    return row

def ordinary_census(root,total_cap=1073741824,file_cap=1073741824,max_files=100000):
    root=Path(root)
    C.need(root.is_dir() and not root.is_symlink(),"Ordinary complete evidence root")
    result={};total=0
    for path in sorted(root.rglob("*")):
        st=path.lstat()
        C.need(not stat.S_ISLNK(st.st_mode),"No evidence links")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"Ordinary evidence files only")
        name=path.relative_to(root).as_posix();pin=C.file_pin(path,file_cap)
        total+=pin["bytes"]
        C.need(total<=total_cap and len(result)<max_files,"Unchanged bounded whole evidence domain")
        result[name]=pin
    return result

def write_parts(root,name,rows):
    """Small ordered whole records, with a complete typed inverse and no invented whole file."""
    root=Path(root)
    C.need(isinstance(rows,dict) and len(rows)<=65536 and re.fullmatch("[a-z-]+",name),
           "Finite indexed-record domain")
    directory=root/name
    C.need(not directory.exists() and not directory.is_symlink(),"New indexed-record directory")
    directory.mkdir(mode=0o700)
    names=sorted(rows);parts=[]
    for index,start in enumerate(range(0,len(names),PART_ROWS)):
        chunk={k:rows[k] for k in names[start:start+PART_ROWS]}
        raw=C.encoded(chunk)
        C.need(len(raw)<=PART_CAP,"Each inventory part stays below the existing manifest bound")
        filename="part-%03d.json"%index
        C.atomic(directory/filename,chunk,initial=True)
        parts.append({"index":index,"path":filename,"first":names[start],
                      "last":names[min(start+PART_ROWS,len(names))-1],
                      "entries":len(chunk),"identity":C.pin(raw)})
    descriptor={"schema":"p196.coherent7768.indexed-record.v1","name":name,
                "entries":len(rows),"whole_logical_identity":C.pin(C.encoded(rows)),
                "whole_file_materialized":False,"parts":parts}
    C.atomic(directory/"index.json",descriptor,initial=True)
    same(read_parts(directory),rows,"Complete indexed-record readback and inverse")
    return C.file_pin(directory/"index.json",1048576)

def read_parts(directory):
    directory=Path(directory)
    C.need(directory.is_dir() and not directory.is_symlink(),"Ordinary indexed-record root")
    _,d=bounded_json(directory/"index.json",1048576)
    C.need(isinstance(d,dict) and set(d)=={"schema","name","entries","whole_logical_identity","whole_file_materialized","parts"}
           and d["schema"]=="p196.coherent7768.indexed-record.v1"
           and isinstance(d["name"],str) and re.fullmatch("[a-z-]+",d["name"])
           and d["name"]==directory.name
           and type(d["entries"]) is int and 0<=d["entries"]<=65536
           and d["whole_file_materialized"] is False
           and isinstance(d["parts"],list) and len(d["parts"])<=64,"Exact bounded indexed-record schema")
    identity(d["whole_logical_identity"],"Complete logical identity")
    expected={"index.json"};out={};last=None
    for index,p in enumerate(d["parts"]):
        C.need(isinstance(p,dict) and set(p)=={"index","path","first","last","entries","identity"}
               and type(p["index"]) is int and p["index"]==index
               and p["path"]=="part-%03d.json"%index
               and type(p["entries"]) is int and 1<=p["entries"]<=PART_ROWS,
               "Complete ordered part descriptor")
        identity(p["identity"],"Whole original part identity")
        C.match(directory/p["path"],p["identity"],PART_CAP)
        raw,body=bounded_json(directory/p["path"],PART_CAP)
        C.need(isinstance(body,dict) and raw==C.encoded(body) and list(body)==sorted(body)
               and len(body)==p["entries"] and list(body)[0]==p["first"] and list(body)[-1]==p["last"],
               "Exact original ordered part bytes")
        C.need(last is None or last<p["first"],"Strict disjoint part order")
        last=p["last"];expected.add(p["path"]);out.update(body)
    C.need(set(p.name for p in directory.iterdir())==expected and len(out)==d["entries"],
           "No missing, duplicate, or surplus inventory part")
    same(C.pin(C.encoded(out)),d["whole_logical_identity"],"Complete logical whole inverse")
    return out

def selection_check(selection,current_files,old_files):
    C.need(isinstance(selection,dict) and selection.get("schema")=="p196.coherent7768.source-selection.v1"
           and selection.get("status")=="SOURCE_ONLY_NO_ROOT_GRANT"
           and selection.get("Root_input") is None and selection.get("native_acceptance") is False,
           "Exact inert current source selection")
    same(selection["counts"],COUNTS,"Exact7768 complete source counts")
    same(selection["object_bounds"],CAPS,"Literal artifact bounds")
    same(selection["resource_policy"],RESOURCE,"Literal per-process and job bounds")
    C.need(type(selection["old_replay_credit"]) is int and selection["old_replay_credit"]==0
           and type(selection["original_endpoint_requests"]) is int and selection["original_endpoint_requests"]==0,
           "No acquisition or replay authority in source configuration")
    same(C.pin(C.encoded(old_files)),selection["old_inventory"],"Whole pinned old7526 native inventory")
    same(C.pin(C.encoded(current_files)),selection["current_inventory"],"Whole pinned current7768 native inventory")
    C.need(len(old_files)==8230 and len(current_files)==8477,"Complete selected native-file domains")
    for path,row in old_files.items():
        same(current_files.get(path),row,"Every old native source byte remains exact: "+path)
    rows=selection["new_sources"];registries=selection["registry"]
    C.need(isinstance(rows,list) and len(rows)==242 and isinstance(registries,list) and len(registries)==5,
           "Exactly242 new modules and five new fragments")
    modules=[];paths=[];names=[];scope_counts={}
    for row in rows:
        module=row["module"];path=row["path"]
        C.need(isinstance(module,str) and MODULE.fullmatch(module)
               and path=="lean/"+module.replace(".","/")+".lean" and path not in old_files,
               "Canonical new source path")
        same(current_files.get(path),{"mode":"100644","identity":identity(row["source"],"Whole new source")},
             "Exact actual current new source bytes")
        C.need(isinstance(row["imports"],list) and len(row["imports"])==len(set(row["imports"]))
               and isinstance(row["public_declarations"],list)
               and len(row["public_declarations"])==len(set(row["public_declarations"]))
               and all(isinstance(n,str) and NAME.fullmatch(n) for n in row["public_declarations"]),
               "Whole literal import and public query domain")
        modules.append(module);paths.append(path);names.extend(row["public_declarations"])
        scope_counts[row["scope"]]=scope_counts.get(row["scope"],0)+1
    same(scope_counts,{"fresh232":232,"tail3":3,"new5":5,"new2":2},"Exact independently qualified source scopes")
    C.need(len(set(modules))==242 and len(names)==1031 and len(set(names))==1031,
           "No duplicate module or public endpoint identity")
    projects=set()
    for row in registries:
        C.need(row["path"].startswith("lean/registry.d/") and row["path"].endswith(".json")
               and row["path"] not in old_files and row["project"] not in projects,"Distinct additive registry project")
        same(current_files.get(row["path"]),{"mode":"100644","identity":row["identity"]},"Whole actual registry bytes")
        projects.add(row["project"]);paths.append(row["path"])
    C.need(set(current_files)-set(old_files)==set(paths) and len(paths)==247,"Exact247 native additions and full inverse")
    old_modules=sorted(p[5:-5].replace("/",".") for p in old_files if p.startswith("lean/P196/") and p.endswith(".lean"))
    same(old_modules,selection["old_modules"],"Whole old7526 module universe")
    same(sorted(modules),selection["mandatory_fresh_modules"],"Every242 addition requires fresh compilation")
    C.need(len(old_modules)==7526 and not set(old_modules)&set(modules),"Disjoint exact current7768 cover")
    dependency_rows=selection["dependency_memberships"]
    C.need(len(dependency_rows)==159 and len({r["module"] for r in dependency_rows})==137,
           "Supplier memberships do not count as new modules")
    for row in dependency_rows:
        same(current_files.get(row["path"]),{"mode":"100644","identity":row["source"]},"Exact retained supplier bytes")
    return True

def project_old(current,selection,old_files,toolchain):
    selection_check(selection,current["files"],old_files)
    old=set(selection["old_modules"]);new=set(selection["mandatory_fresh_modules"])
    C.need(set(current["modules_sha256"])==old|new and set(current["graph"])==old|new
           and set(current["weights"])==old|new,"Complete actual current module graph")
    C.need(all(set(current["graph"][m])<=old for m in old),"Every old source remains independent of later additions")
    for row in selection["new_sources"]:
        expected=sorted(d for d in row["imports"] if d=="P196" or d.startswith("P196."))
        same(current["graph"][row["module"]],expected,"Every current additive import is literal")
    done=set(old)
    order=selection["topological_order"]
    C.need(isinstance(order,list) and len(order)==242 and set(order)==new,"Exact complete new topological order")
    for module in order:
        C.need(set(current["graph"][module])<=done,"Every selected dependency precedes fresh use")
        done.add(module)
    prior={"files":copy.deepcopy(old_files),
           "modules_sha256":{m:current["modules_sha256"][m] for m in sorted(old)},
           "graph":{m:current["graph"][m] for m in sorted(old)},
           "weights":{m:current["weights"][m] for m in sorted(old)},
           "registry":copy.deepcopy(current["registry"])}
    for row in selection["registry"]:
        same(prior["registry"]["projects"].pop(row["project"],None),row["contract"],"Exact added registry inverse")
    C.need({m for p in prior["registry"]["projects"].values() for m in p["modules"]}==old,
           "Complete original old registry coverage after exact inverse")
    prior["registry_sha256"]=hashlib.sha256(json.dumps(prior["registry"],sort_keys=True).encode()).hexdigest()
    prior["source_tree_sha256"]=hashlib.sha256(json.dumps(
        {"modules":prior["modules_sha256"],"registry":prior["registry_sha256"],"toolchain":toolchain},
        sort_keys=True).encode()).hexdigest()
    return prior

def compilation_domain(selection,source,mode):
    C.need(mode in ("compile","verify"),"Exact coherent job mode")
    return {"schema":"p196.public-full.fresh-compilation-domain.v1",
            "selection":C.pin(C.encoded(selection)),"source":source,
            "partition":36 if mode=="compile" else 37,
            "modules":selection["mandatory_fresh_modules"] if mode=="compile" else []}

def compile_command(selection):
    return ["lake","build",*selection["mandatory_fresh_modules"]]

def validate_calls(rows,context,selection,source,runtime_key,pins):
    wanted=set(selection["mandatory_fresh_modules"]);seen=set()
    same(context["compilation_domain"],compilation_domain(selection,source,"compile"),"Exact current242 native compilation domain")
    same(context["lean"]["native_identity"],runtime_key["compiler_native"],"One selected compiler binary")
    C.need(context["private_restore"] is False and type(context["inherited_replay_credit"]) is int
           and context["inherited_replay_credit"]==0,"No inherited native credit")
    C.need(isinstance(rows,list) and len(rows)==242,"Exactly242 actual native compilation calls")
    for row in rows:
        C.successful(row);m=row["metadata"];module=m.get("compilation_module")
        C.need(module in wanted and module not in seen and m.get("kind")=="lean","One actual compiler owner per new module")
        same(m.get("context"),C.pin(C.encoded(context)),"Current immutable native context")
        same(m.get("native"),runtime_key["compiler_native"],"Literal selected native compiler")
        same(m.get("compilation_source_before"),pins[module],"Current compiler source preimage")
        same(m.get("compilation_source_after"),pins[module],"Current compiler source unchanged")
        C.need(type(m.get("per_module_wall_seconds")) is int and m["per_module_wall_seconds"]==1200
               and type(m.get("per_module_address_space")) is int and m["per_module_address_space"]==8589934592
               and m.get("object_before") is None and m.get("object_after") is None,
               "Literal compile limits and no replay promotion")
        seen.add(module)
    same(seen,wanted,"Complete unique242 compiler calls")
    return True

def read_call_evidence(evidence,runtime,repo,toolchain,expected_compile_modules=None):
    evidence=Path(evidence)
    _,budget=bounded_json(evidence/"calls.json",1048576)
    _,index=bounded_json(evidence/"native-call-index.json")
    C.need(type(budget.get("count")) is int and 0<=budget["count"]<=32768
           and type(budget.get("bytes")) is int and 0<=budget["bytes"]<=1073741824
           and type(budget.get("reserved")) is int and budget["reserved"]==0,"Complete native-call budget")
    directories=sorted((evidence/"calls").iterdir())
    C.need(len(directories)==budget["count"],"Every original native call is retained")
    listing=[];replays={};compiled=[];total=0
    for number,directory in enumerate(directories,1):
        C.need(directory.is_dir() and not directory.is_symlink() and directory.name=="call-%05d"%number
               and set(p.name for p in directory.iterdir())=={"receipt.json","stdout.log","stderr.log"},
               "Exact ordinary complete native call layout")
        raw,row=bounded_json(directory/"receipt.json",1048576);C.successful(row)
        for stream in ("stdout","stderr"):
            p={k:row["streams"][stream][k] for k in ("bytes","sha256","git_blob")}
            identity(p,"Complete original stream identity");C.match(directory/(stream+".log"),p,16777216)
            total+=p["bytes"]
        m=row["metadata"];native=runtime["checker_native"] if m["kind"]=="checker" else runtime["runtime_key"]["compiler_native"]
        same(m["native"],native,"Every original call uses its exact source-bound native binary")
        if m["kind"]=="checker" and m["original_arguments"][0].startswith("P196."):
            module=m["original_arguments"][0]
            same(m["object_before"],m["object_after"],"Literal original replay object and trace")
            same(m["object_after"],C.replay_object(repo,module,toolchain),"Recomputed exact current old object and trace")
            replays.setdefault(module,[]).append(row)
        if m.get("compilation_module") is not None:compiled.append(row)
        listing.append({"path":"calls/"+directory.name+"/receipt.json","identity":C.pin(raw),
                        "kind":m["kind"],"returncode":row["returncode"]})
    same(index,{"calls":listing,"count":len(listing),"stream_bytes":total},"Whole exact native-call index")
    C.need(total==budget["bytes"] and total<=1073741824,"Complete native stream accounting")
    if expected_compile_modules is not None:
        same(sorted(r["metadata"]["compilation_module"] for r in compiled),sorted(expected_compile_modules),
             "Exact complete original compilation membership")
    return replays,compiled

def validate_capture(native,report,repo):
    native=Path(native);capture=report["phases"]["build"]["complete_streams"]
    raw,observed=bounded_json(native/"native-build-capture.json")
    same(observed,capture,"Original whole build capture equals report")
    C.need(capture.get("complete") is True and capture.get("overflow") is False
           and capture.get("errors")==[] and capture.get("argv_exact") is True
           and capture.get("argv")==["lake","build"] and capture.get("cwd")==str(Path(repo)/"lean")
           and capture.get("process_started") is True and type(capture.get("returncode")) is int
           and capture["returncode"]==0,"Literal complete no-rebuild full Lake command")
    total=0
    for name in ("stdout","stderr"):
        row=capture["streams"][name]
        C.need(row["path"]=="native-build."+name,"Exact original native stream path")
        pin={k:row[k] for k in ("bytes","sha256","git_blob")}
        C.match(native/row["path"],pin,16777216);total+=pin["bytes"]
    C.need(type(capture["retained_bytes"]) is int and capture["retained_bytes"]==total
           and total<=16777216 and capture["maximum_combined_bytes"]==16777216,
           "Unchanged16MiB full build-stream envelope")
    return C.pin(raw)

def validate_old_success(root,old_source,old_key,old_config,old_controls,old_Root,
                         selected_provider,current_runtime_key,repo,restored):
    """Original report, source, provider and runtime stay in their genuine old domain."""
    root=Path(root)
    C.need(set(p.name for p in root.iterdir())=={"p196-public-evidence","p196-public-runtime",
             "public-resumed-delivery.json","coherent-old-ledger.json"},"Exact same-run successful verifier upload")
    evidence=root/"p196-public-evidence"
    _,census=bounded_json(root/"p196-public-runtime/diagnostic-census.json")
    files=ordinary_census(evidence)
    same(census.get("files"),files,"Every complete original old verifier diagnostic byte")
    C.need(census.get("schema")=="p196.public-full.complete-diagnostics.v1"
           and census.get("native_scope")=="PASSED_FIXED_PUBLIC_FULL_NATIVE_GATE"
           and census.get("Root_acceptance") is None
           and type(census.get("file_count")) is int and census["file_count"]==len(files)
           and type(census.get("total_bytes")) is int and census["total_bytes"]==sum(p["bytes"] for p in files.values()),
           "Complete original diagnostic counts")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution.get("schema")=="p196.public-full.completed-run8-execution.v1"
           and execution.get("status")=="PASSED_FIXED_PUBLIC_FULL_NATIVE_GATE"
           and execution.get("mode")=="verify" and execution.get("partition") is None
           and execution.get("final_cleanup")=={"killed":[],"remaining":{}}
           and type(execution.get("elapsed_seconds")) in (int,float) and 0<=execution["elapsed_seconds"]<=20880,
           "Actual completed old7526 final gate")
    same_provider(execution["provider"],selected_provider,"verify")
    same(execution["snapshot"],old_config["snapshot"],"Original successful source is never relabeled")
    same(execution["Root_input"],old_Root,"Original successful Root input is never relabeled")
    same(execution["continuation_controls"],old_controls,"Original exact controls manifest")
    C.need(execution.get("Root_acceptance") is None and execution.get("final_repository_acceptance") is False
           and type(execution.get("inherited_kernel_replay_credit")) is int
           and execution["inherited_kernel_replay_credit"]==0
           and execution.get("exact_current_workflow_suffix_artifacts_only") is True
           and type(execution.get("validated_prior_compilation_modules")) is int
           and execution["validated_prior_compilation_modules"]==1239
           and type(execution.get("fresh_current_compilation_modules")) is int
           and execution["fresh_current_compilation_modules"]==6287,"Old qualified gate supplies no current acceptance")
    for name in ("inputs-before.json","inputs-after.json"):
        _,value=bounded_json(evidence/name)
        same(value,{"source":old_key,"files":old_source["files"],**({"unchanged":True} if name=="inputs-after.json" else {})},"Whole original native source "+name)
    _,runtime=bounded_json(evidence/"runtime-preparation.json")
    same(runtime["runtime_key"],current_runtime_key,"Complete compiler, Lake, shared and official library equality")
    same(runtime["context"],C.pin(C.encoded(runtime["context_body"])),"Whole original runtime context")
    for phase in execution["phases"]:
        C.need(phase["status"]=="PASSED" and re.fullmatch(r"phases/[0-9]{3,}-[A-Za-z0-9_-]+/receipt.json",phase["receipt"]),
               "Exact original phase receipt path and outcome")
        C.match(evidence/phase["receipt"],phase["identity"],1048576)
        _,record=bounded_json(evidence/phase["receipt"],1048576);C.successful(record)
        for name in ("stdout","stderr"):
            p={k:record["streams"][name][k] for k in ("bytes","sha256","git_blob")}
            C.match((evidence/phase["receipt"]).parent/(name+".log"),p,67108864)
    _,original_union=bounded_json(evidence/"public-object-union.json",1073741824)
    same(original_union,restored,"Literal original and newly checked R.restore_current outputs")
    report_raw,report=bounded_json(evidence/"native/final-verification.json")
    same(C.pin(report_raw),execution["full_verifier"],"Whole successful original full-verifier report")
    ledger_raw,ledger=bounded_json(root/"coherent-old-ledger.json")
    same(C.pin(ledger_raw),execution["fresh_replay_ledger"],"Complete original7526 replay ledger bytes")
    same(ledger,report["phases"]["kernel_replay"]["accepted_module_keys"],"Whole original replay-key correspondence")
    replays,compiled=read_call_evidence(evidence,runtime,repo,old_config["toolchain"],[])
    accepted=V.accept(report,old_source,old_config,replays,runtime)
    same(accepted,execution["accepted_full_scope"],"Unchanged full old verifier acceptance predicate")
    _,literals=bounded_json(evidence/"literal-audits.json")
    audits=V.literals(literals["audits"],old_config["audits"])
    same(audits,execution["literal_audits"],"All five literal old audit gates")
    validate_capture(evidence/"native",report,repo)
    return {"schema":"p196.coherent7768.literal-old7526-admission.v1",
            "provider":execution["provider"],"source":old_key,"Root_input":old_Root,
            "controls":old_controls,"execution":C.file_pin(evidence/"execution.json"),
            "full_verifier":C.pin(report_raw),"fresh_replay_ledger":C.pin(ledger_raw),
            "diagnostic_census":C.file_pin(root/"p196-public-runtime/diagnostic-census.json"),
            "runtime_key":runtime["runtime_key"],"original_checker_native":runtime["checker_native"],
            "original_context":runtime["context"],"restored_prefix":C.pin(C.encoded(restored)),
            "accepted_old_scope":accepted,"literal_audits":audits,
            "original_replays_rechecked_against_actual_objects":7526,"current_replay_credit":0,
            "old_object_sources_unchanged":True,"Root_current_acceptance":None}

def retained_old_files(files,selection):
    old=set(selection["old_modules"])
    modules=old|set(selection["mandatory_fresh_modules"])
    return {n:r for n,r in files.items() if P.output_module(n,modules) in old}

def validate_journal_copy(directory,old_configuration,held,restore,expected_barrier,old_Root):
    """Reapply the literal historical-counter barrier to four complete original records."""
    directory=Path(directory)
    expected={"completed-custody.json","diagnostic-first.json","original-journal.json","execution.json"}
    same(set(p.name for p in directory.iterdir()),expected,"Complete compact original journal-copy domain")
    raw_c,custody=bounded_json(directory/"completed-custody.json")
    raw_f,first=bounded_json(directory/"diagnostic-first.json")
    raw_j,journal=bounded_json(directory/"original-journal.json")
    raw_e,execution=bounded_json(directory/"execution.json")
    same(C.pin(raw_e),old_configuration["execution_pins"]["prefix"],"Whole original native8 prefix execution")
    same(custody["Root_input"],old_Root,"Original current acquisition remains under its actual Root input")
    barrier=restore.journal_closure(custody,first,raw_j,journal,execution,old_configuration,held)
    same(barrier,expected_barrier,"Literal complete runtime journal barrier rechecked without requests")
    return {"files":{p.name:C.file_pin(p) for p in sorted(directory.iterdir())},"barrier":barrier,
            "original_endpoint_requests_by_this_consumer":0,"current_replay_credit":0}

def retain_journal_copy(products,delivery,evidence,configuration):
    product=Path(products)/delivery["bridge"]["artifact_name"]
    C.need(product.is_absolute() and product.resolve()==product and product.is_dir()
           and not product.is_symlink(),"Ordinary exact source journal product")
    prior_product=next(a for a in configuration["original"]["artifacts"] if a["kind"]=="product")
    paths={"completed-custody.json":product/"proof/completed-custody.json",
           "diagnostic-first.json":product/"proof/diagnostic-first.json",
           "original-journal.json":product/"run8_products"/prior_product["name"]/"proof/completed-custody.json",
           "execution.json":product/"proof/diagnostics/prefix/p196-public-evidence/execution.json"}
    target=Path(evidence)/"original-prefix-journal"
    C.need(not target.exists() and not target.is_symlink(),"Fresh compact historical journal directory")
    target.mkdir(mode=0o700)
    for name,source in paths.items():
        C.need(source.resolve().is_relative_to(product) and source.resolve()==source
               and all(not p.is_symlink() for p in source.parents if p.is_relative_to(product)),
               "Original journal path has no redirected ancestor")
        raw,_=bounded_json(source)
        with (target/name).open("xb") as stream:stream.write(raw);stream.flush();os.fsync(stream.fileno())
        same(C.file_pin(target/name),C.pin(raw),"Complete original journal copy "+name)
    return target

def validate_types(evidence,selection,execution):
    evidence=Path(evidence)
    raw,body=bounded_json(evidence/"public-types-and-axioms.json")
    same(C.pin(raw),execution["public_type_and_axiom_queries"],"Whole current1031 query evidence")
    records=body.get("records")
    C.need(isinstance(records,list) and len(records)==242,"Exactly242 current query modules")
    total=0
    for index,(record,row) in enumerate(zip(records,selection["new_sources"])):
        query=type_audit(row)
        for name,want in (("module",row["module"]),("source",row["source"]),
                          ("query",C.pin(query)),("query_complete_utf8",query.decode("utf-8")),
                          ("public_names",row["public_declarations"])):
            same(record[name],want,"Literal current type query "+name)
        name="public-types-%03d"%index
        phases=[p for p in execution["phases"] if p["name"]==name]
        C.need(len(phases)==1,"Unique actual query phase")
        phase=phases[0];receipt=evidence/phase["receipt"]
        C.match(receipt,phase["identity"],1048576)
        _,observed=bounded_json(receipt,1048576);same(observed,record["phase"],"Whole query phase body")
        C.successful(observed)
        C.need(len(observed["argv"])==4 and observed["argv"][:3]==["lake","env","lean"]
               and Path(observed["argv"][3]).name=="Types%03d.lean"%index,"Exact query command")
        streams=[]
        for stream in ("stdout","stderr"):
            pin={k:observed["streams"][stream][k] for k in ("bytes","sha256","git_blob")}
            path=receipt.parent/(stream+".log");C.match(path,pin,67108864);streams.append(path.read_bytes())
        same(C.observe_axioms(b"".join(streams),row["public_declarations"]),record["observed_axioms"],
             "Complete actual public type and allowed-axiom streams")
        total+=len(record["public_names"])
    C.need(total==1031,"Every1031 current public query retained")
    return {"modules":242,"public_queries":1031,"whole_report":C.pin(raw),"inherited_type_credit":0}

def validate_compile_evidence(root,manifest,selection,source,provider,Root_input,controls):
    root=Path(root)
    same(set(p.name for p in root.iterdir()),{"p196-public-evidence","p196-public-runtime","coherent-delivery.json"},
         "Exact successful same-run compile evidence artifact")
    evidence=root/"p196-public-evidence"
    _,census=bounded_json(root/"p196-public-runtime/diagnostic-census.json")
    files=ordinary_census(evidence)
    same(census.get("files"),files,"All complete coherent compilation evidence bytes")
    C.need(census.get("schema")=="p196.public-full.complete-diagnostics.v1"
           and census.get("native_scope")=="PASSED_COHERENT_242_COMPILE_ONLY"
           and census.get("Root_acceptance") is None
           and census.get("file_count")==len(files)
           and census.get("total_bytes")==sum(p["bytes"] for p in files.values()),"Complete compile evidence census")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution.get("schema")=="p196.coherent7768.execution.v1"
           and execution.get("status")=="PASSED_COHERENT_242_COMPILE_ONLY"
           and execution.get("mode")=="compile" and execution.get("partition") is None
           and execution.get("final_cleanup")=={"killed":[],"remaining":{}}
           and type(execution.get("elapsed_seconds")) in (int,float) and 0<=execution["elapsed_seconds"]<=20880,
           "Successful bounded current242 producer")
    same_provider(execution["provider"],provider,"coherent_compile")
    for name,want in (("source",source),("Root_input",Root_input),("coherent_controls",controls),
                      ("coherent_product_manifest",C.pin(C.encoded(manifest)))):
        same(execution[name],want,"Exact compile producer "+name)
    C.need(execution.get("inherited_replay_credit")==0 and type(execution["inherited_replay_credit"]) is int
           and execution.get("Root_acceptance") is None and execution.get("final_repository_acceptance") is False,
           "No current kernel acceptance from compilation")
    for phase in execution["phases"]:
        C.need(phase["status"]=="PASSED" and re.fullmatch(r"phases/[0-9]{3,}-[A-Za-z0-9_-]+/receipt.json",phase["receipt"]),
               "Exact complete successful producer phases")
        receipt=evidence/phase["receipt"];C.match(receipt,phase["identity"],1048576)
        _,row=bounded_json(receipt,1048576);C.successful(row)
        for name in ("stdout","stderr"):
            p={k:row["streams"][name][k] for k in ("bytes","sha256","git_blob")}
            C.match(receipt.parent/(name+".log"),p,67108864)
    for name,want in manifest["complete_evidence_files"].items():
        C.need(name in files,"Every prepublication evidence record retained")
        if name!="execution.json":same(files[name],want,"Literal prepublication proof "+name)
    same(set(manifest["complete_evidence_files"])-{"execution.json"},set(files)-{"execution.json"},
         "Only final execution receipt may advance after product creation")
    for name in ("inputs-before.json","inputs-after.json"):
        _,row=bounded_json(evidence/name)
        same(row,{"source":source,"files":bounded_json(PACKAGE/"current-inventory.json")[1],
                  **({"unchanged":True} if name=="inputs-after.json" else {})},"Exact current source before and after")
    return execution,validate_types(evidence,selection,execution)

def retain_old_unchanged(before,after,selection):
    same(retained_old_files(after,selection),before,"Every old .olean, .trace and generated product remains literally unchanged")
    return True

def object_rows(repo,selection,toolchain):
    return {m:C.replay_object(repo,m,toolchain)
            for m in sorted([*selection["old_modules"],*selection["mandatory_fresh_modules"]])}

def type_audit(row):
    names=row["public_declarations"]
    C.need(MODULE.fullmatch(row["module"]) and len(names)==len(set(names))
           and all(NAME.fullmatch(n) for n in names),"Exact complete public type query domain")
    header=("import "+row["module"]+"\nset_option pp.all true\nset_option pp.universes true\n"
            "set_option format.width 1000000\n")
    return (header+"".join("#check @"+name+"\n#print axioms "+name+"\n" for name in names)).encode("utf-8")

def emit_product(build,destination,selection,source,runtime,provider,phase,calls,objects,
                 old_files,old_admission,Root_input,controls,evidence_identities):
    C.successful(phase)
    same(phase["argv"],compile_command(selection),"Exact full242 fresh build command")
    validate_calls(calls,runtime["context_body"],selection,source,runtime["runtime_key"],
                   {r["module"]:r["source"] for r in selection["new_sources"]})
    modules=set(selection["old_modules"])|set(selection["mandatory_fresh_modules"])
    files=P.census(build,modules,CAPS);retain_old_unchanged(old_files,files,selection)
    C.need(set(objects)==modules and len(objects)==7768,"Whole current object and replay-key domain")
    destination=Path(destination)
    C.need(not destination.exists() and not destination.is_symlink(),"New same-run coherent product")
    destination.mkdir(mode=0o700);payload=destination/"payload";payload.mkdir(mode=0o700)
    for name,row in files.items():
        target=payload/name;target.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        try:os.link(Path(build)/name,target)
        except OSError:shutil.copyfile(Path(build)/name,target)
        C.match(target,row["identity"],CAPS["max_file_bytes"])
    file_index=write_parts(destination,"inventory",files)
    object_index=write_parts(destination,"objects",objects)
    manifest={"schema":"p196.coherent7768.same-run-products.v1","status":"COMPLETE_CURRENT_7768_OBJECT_FAMILY",
              "selection":C.pin(C.encoded(selection)),"source":source,"runtime_key":runtime["runtime_key"],
              "provider":provider,"Root_input":Root_input,"controls":controls,
              "old_source":selection["old_source"],"old_admission":old_admission,
              "old_files":C.pin(C.encoded(old_files)),"inventory_index":file_index,"objects_index":object_index,
              "modules":sorted(modules),"fresh_modules":selection["mandatory_fresh_modules"],
              "compile_command":phase,"compiled_calls":calls,"native_context":runtime["context_body"],
              "complete_evidence_files":evidence_identities,
              "inherited_replay_credit":0,"kernel_replay_acceptance":False,"Root_acceptance":None}
    C.need(len(C.encoded(manifest))<=MANIFEST_CAP,"Unchanged16MiB complete product manifest bound")
    C.atomic(destination/"manifest.json",manifest,initial=True)
    same(P.census(payload,modules,CAPS),files,"Whole coherent product payload readback")
    return C.pin(C.encoded(manifest))

def restore_product(directory,destination,repo,selection,source,runtime_key,provider,
                    Root_input,controls,evidence):
    directory=Path(directory);destination=Path(destination)
    C.need(directory.is_dir() and not directory.is_symlink()
           and set(p.name for p in directory.iterdir())=={"manifest.json","payload","inventory","objects"},
           "Exact complete coherent product layout")
    raw,manifest=bounded_json(directory/"manifest.json")
    C.need(raw==C.encoded(manifest)
           and manifest.get("schema")=="p196.coherent7768.same-run-products.v1"
           and manifest.get("status")=="COMPLETE_CURRENT_7768_OBJECT_FAMILY",
           "Complete deterministic same-run product manifest")
    for field,want in (("selection",C.pin(C.encoded(selection))),("source",source),
                       ("runtime_key",runtime_key),("Root_input",Root_input),("controls",controls),
                       ("old_source",selection["old_source"]),("fresh_modules",selection["mandatory_fresh_modules"])):
        same(manifest.get(field),want,"Exact current coherent product "+field)
    same_provider(manifest["provider"],provider,"coherent_compile")
    C.need(type(manifest.get("inherited_replay_credit")) is int and manifest["inherited_replay_credit"]==0
           and manifest.get("kernel_replay_acceptance") is False and manifest.get("Root_acceptance") is None,
           "Compile result grants no official replay credit")
    C.successful(manifest["compile_command"])
    same(manifest["compile_command"]["argv"],compile_command(selection),"Exact same-runtime dependent build command")
    validate_calls(manifest["compiled_calls"],manifest["native_context"],selection,source,runtime_key,
                   {r["module"]:r["source"] for r in selection["new_sources"]})
    C.match(directory/"inventory/index.json",manifest["inventory_index"],1048576)
    C.match(directory/"objects/index.json",manifest["objects_index"],1048576)
    files=read_parts(directory/"inventory");objects=read_parts(directory/"objects")
    modules=set(selection["old_modules"])|set(selection["mandatory_fresh_modules"])
    same(manifest["modules"],sorted(modules),"Every7768 current module exactly once")
    same(P.census(directory/"payload",modules,CAPS),files,"Complete delivered actual coherent objects")
    C.need(set(objects)==modules,"Complete delivered .olean/.trace/replay-key records")
    same(C.pin(C.encoded(retained_old_files(files,selection))),manifest["old_files"],"Every inherited old product byte remains exact")
    C.need(not destination.exists() and not destination.is_symlink(),"Fresh owned current verification build")
    destination.mkdir(mode=0o700,parents=True)
    for name,row in files.items():
        target=destination/name;target.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        os.replace(directory/"payload"/name,target);os.chmod(target,0o644)
        C.match(target,row["identity"],CAPS["max_file_bytes"])
    same(P.census(destination,modules,CAPS),files,"Complete restored coherent object family")
    same(object_rows(repo,selection,runtime_key["toolchain"]),objects,"Every actual current object, trace and recomputed replay key")
    C.atomic(Path(evidence)/"coherent-product-manifest.json",manifest,initial=True)
    return manifest,files,objects
