#!/usr/bin/env python3
"""Clean same-run compilation evidence; no historical object or replay authority."""
from pathlib import Path, PurePosixPath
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
 "public_schedule.py":{"bytes":19988,"sha256":"68935d4317446116e077b6f34363079ed33e60f2ba604eb99c9377249aee48f6","git_blob":"6a19215153583de096230e270489ca82c6d2795b"}}

def shared(name):
    path=SHARED/name
    if SHARED.is_symlink() or SHARED.resolve().parent!=PACKAGE.parent or path.is_symlink():
        raise ValueError("Exact ordinary public shared source")
    raw=path.read_bytes();actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
      "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=SHARED_PINS[name]:raise ValueError("Whole literal shared source: "+name)
    spec=importlib.util.spec_from_file_location("clean_"+name[:-3],path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    if path.read_bytes()!=raw:raise ValueError("Shared source changed during import")
    return value

C=shared("public_common.py");P=shared("public_products.py");S=shared("public_schedule.py")
COUNTS={"modules":7768,"selected_inputs":8477,"lean_leaves":8467,"registry_fragments":694,
        "query_modules":242,"public_queries":1031,"compilation_batches":36,
        "common_batches":32,"downstream_batches":4,"literal_audits":5}
RESOURCE={"address_space_bytes":8589934592,"cpu_seconds_per_native_call":1200,
          "wall_seconds_per_native_call":1200,"stack_bytes":67108864,"lean_threads":1,
          "replay_jobs":1,"replay_batch_size":1,"replay_chunk_size":1,"inherited_replay_keys":0,
          "job_wall_seconds":20880,"setup_wall_seconds":900,"verifier_wall_seconds":18480}
CAPS={"max_files":65536,"max_file_bytes":2147483648,"max_total_bytes":68719476736}
NAME=re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")
PROVIDER_KEYS=("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_REF","GITHUB_RUN_ID",
               "GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW","GITHUB_EVENT_NAME")

def same(a,b,label):
    C.need(C.encoded(a)==C.encoded(b),label)

def pin_shape(value):
    C.need(isinstance(value,dict) and set(value)=={"bytes","git_blob","sha256"}
           and type(value["bytes"]) is int and value["bytes"]>=0
           and isinstance(value["git_blob"],str) and re.fullmatch(r"[0-9a-f]{40}",value["git_blob"])
           and isinstance(value["sha256"],str) and re.fullmatch(r"[0-9a-f]{64}",value["sha256"]),
           "Complete measured whole identity")

def safe_relative(name):
    C.need(isinstance(name,str) and name and PurePosixPath(name).as_posix()==name
           and not PurePosixPath(name).is_absolute() and "\\" not in name
           and all(p not in ("",".","..") for p in name.split("/")),"Exact ordinary relative path")
    return name

def commit_parents(raw):
    C.need(type(raw) is bytes and b"\n\n" in raw,"Complete literal commit header")
    result=[]
    for line in raw.split(b"\n\n",1)[0].splitlines():
        if line.startswith(b"parent "):
            value=line[7:].decode("ascii")
            C.need(re.fullmatch(r"[0-9a-f]{40}",value) is not None,"Exact native parent header")
            result.append(value)
    return result

def bounded_json(path,cap=16777216):
    st=C.regular(path);C.need(st.st_size<=cap,"Bounded JSON before reading")
    raw=Path(path).read_bytes();C.need(len(raw)<=cap,"Complete bounded JSON")
    value=C.strict(raw);C.need(raw==C.encoded(value),"Canonical whole JSON bytes")
    return raw,value

def type_audit(row):
    names=row["public_declarations"]
    C.need(C.MODULE.fullmatch(row["module"]) and isinstance(names,list) and names and len(names)==len(set(names))
           and all(isinstance(n,str) and NAME.fullmatch(n) for n in names),"Exact complete public type query domain")
    header=("import "+row["module"]+"\nset_option pp.all true\nset_option pp.universes true\n"
            "set_option format.width 1000000\n")
    return (header+"".join("#check @"+name+"\n#print axioms "+name+"\n" for name in names)).encode("utf-8")

def query_rows(queries,schedule,index):
    S.part(schedule,index)
    return [(i,row) for i,row in enumerate(queries) if schedule["module_owners"][row["module"]]==index]

def object_rows(repo,modules,toolchain):
    return {m:C.replay_object(repo,m,toolchain) for m in sorted(modules)}

def source_selection(config,files,queries,original):
    C.need(config.get("schema")=="p196.clean7768.configuration.v1"
           and config.get("mode")=="CLEAN_ALL_CURRENT_MODULES","Separate clean source mode")
    same(config["counts"],COUNTS,"Exact complete current domain")
    same(config["resource_policy"],RESOURCE,"All original per-process and job limits")
    same(config["resource_policy"],original["resource_policy"],"Literal original resource policy")
    same(config["object_bounds"],original["public_handoff"],"Literal complete product bounds")
    C.need(config["Root_grant"] is None and config["native_acceptance"] is False
           and all(type(config[k]) is int and config[k]==0 for k in
                   ("historical_endpoint_requests","historical_object_reuse","inherited_replay_credit")),
           "No historical acquisition or inherited acceptance")
    descriptor=config["source"]
    C.need(set(descriptor)=={"commit","tree","lean_tree","P196_tree","files"}
           and all(isinstance(descriptor[k],str) and re.fullmatch(r"[0-9a-f]{40}",descriptor[k])
                   for k in ("commit","tree","lean_tree","P196_tree"))
           and type(descriptor["files"]) is int and descriptor["files"]>0,"Complete explicit current source")
    same(C.pin(C.encoded(files)),config["current_inventory"],"Whole selected native inventory")
    same(C.pin(C.encoded(queries)),config["queries"],"Whole selected public query rows")
    C.need(isinstance(files,dict) and len(files)==8477,"All8477 current inputs")
    for name,row in files.items():
        safe_relative(name);C.need(set(row)=={"mode","identity"} and row["mode"]=="100644","Ordinary exact native input")
        pin_shape(row["identity"])
    modules=S.module_pins(files)
    C.need(len(modules)==7768 and all(C.MODULE.fullmatch(m) for m in modules)
           and sum(n.startswith("lean/") for n in files)==8467
           and sum(n.startswith("lean/registry.d/") and n.endswith(".json") for n in files)==694,
           "Complete Lean, module and registry cardinalities")
    for name,pin in original["native_files"].items():same(files[name]["identity"],pin,"Literal native validator "+name)
    for audit in original["audits"]:same(files[audit["path"]]["identity"],audit["identity"],"Literal five-audit source")
    C.need(len(original["audits"])==5 and isinstance(queries,list) and len(queries)==242,"Exact audit/query module domain")
    seen=set();names=set()
    for row in queries:
        module=row["module"];C.need(module in modules and module not in seen,"One query owner per selected module")
        C.need(row["path"]=="lean/"+module.replace(".","/")+".lean","Canonical query source path")
        same(row["source"],modules[module],"Current complete query source bytes")
        type_audit(row)
        C.need(not (names&set(row["public_declarations"])),"Unique added public declaration queries")
        names.update(row["public_declarations"]);seen.add(module)
    C.need(len(names)==1031,"Every1031 public query")
    return {"modules":modules,"query_modules":sorted(seen),"public_queries":len(names),
            "historical_endpoint_requests":0,"inherited_object_credit":0,"inherited_replay_credit":0}

def root_authority(root,config,manifest_pin,config_pin,provider):
    fields={"schema","mode","repository","branch","workflow","workflow_path","run_number","attempt",
            "ci_parent","ci_tree","ci_files","source","configuration","controls","fresh_compilations","fresh_replays",
            "public_queries","literal_audits","historical_endpoint_requests","historical_object_reuse",
            "inherited_replay_credit","final_repository_acceptance"}
    C.need(isinstance(root,dict) and set(root)==fields and root["schema"]=="p196.clean7768.Root-input.v1"
           and root["mode"]=="CLEAN_ALL_CURRENT_MODULES","Genuine separately pinned clean Root input")
    C.need(isinstance(root["ci_parent"],str) and re.fullmatch(r"[0-9a-f]{40}",root["ci_parent"]),"Exact selected CI parent")
    C.need(isinstance(root["ci_tree"],str) and re.fullmatch(r"[0-9a-f]{40}",root["ci_tree"])
           and type(root["ci_files"]) is int and root["ci_files"]>0,"Complete selected CI tree/count")
    same(root["source"],config["source"],"Root exact current source")
    same(root["configuration"],config_pin,"Root whole clean configuration")
    same(root["controls"],manifest_pin,"Root whole clean controls")
    C.need(root["repository"]==config["repository"]==provider["GITHUB_REPOSITORY"]
           and root["branch"]==config["branch"] and provider["GITHUB_REF"]=="refs/heads/"+root["branch"]
           and root["workflow"]==provider["GITHUB_WORKFLOW"]
           and root["workflow_path"]==".github/workflows/p196-clean-current7768.yml"
           and provider["GITHUB_EVENT_NAME"]=="push","Exact clean workflow provider")
    for key,env in (("run_number","GITHUB_RUN_NUMBER"),("attempt","GITHUB_RUN_ATTEMPT")):
        C.need(type(root[key]) is int and root[key]>0 and str(root[key])==os.environ.get(env),"Exact selected clean run identity")
    for key,want in (("fresh_compilations",7768),("fresh_replays",7768),("public_queries",1031),("literal_audits",5),
                     ("historical_endpoint_requests",0),("historical_object_reuse",0),("inherited_replay_credit",0)):
        C.need(type(root[key]) is int and root[key]==want,"Exact clean authority: "+key)
    C.need(root["final_repository_acceptance"] is False,"Runtime selection grants no final repository acceptance")
    return root

def ordinary_census(directory,cap=1073741824):
    directory=Path(directory);C.need(directory.is_dir() and not directory.is_symlink(),"Ordinary complete evidence root")
    rows={};total=0
    for path in sorted(directory.rglob("*")):
        st=path.lstat();C.need(not stat.S_ISLNK(st.st_mode),"No evidence symlink")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"No special evidence file")
        name=safe_relative(path.relative_to(directory).as_posix());identity=C.file_pin(path,cap)
        total+=identity["bytes"];C.need(total<=cap and len(rows)<100000,"Whole evidence count/byte cap")
        rows[name]=identity
    return rows

def complete_native_calls(evidence,runtime):
    evidence=Path(evidence);_,state=bounded_json(evidence/"calls.json",1048576)
    _,index=bounded_json(evidence/"native-call-index.json",16777216)
    folders=sorted((evidence/"calls").iterdir());rows=[];compiled=[];all_calls=[];total=0
    C.need(type(state["count"]) is int and state["count"]==len(folders)<=32768
           and type(state["reserved"]) is int and state["reserved"]==0,"Complete closed current native-call journal")
    for directory in folders:
        C.need(directory.is_dir() and not directory.is_symlink() and re.fullmatch(r"call-[0-9]{5}",directory.name)
               and set(p.name for p in directory.iterdir())=={"receipt.json","stdout.log","stderr.log"},"Every complete native call")
        _,row=bounded_json(directory/"receipt.json",1048576);C.successful(row);m=row["metadata"]
        C.need(m["kind"]=="lean","Compilation-only producers contain no replay or audit call")
        same(m["native"],runtime["runtime_key"]["compiler_native"],"One exact official native compiler")
        same(m["context"],runtime["context"],"Every producer call uses the complete current context")
        C.need(m["object_before"] is None and m["object_after"] is None,"No inherited or producer replay credit")
        for stream in ("stdout","stderr"):
            identity={k:row["streams"][stream][k] for k in ("bytes","sha256","git_blob")}
            C.match(directory/(stream+".log"),identity,16777216);total+=identity["bytes"]
        rows.append({"path":directory.relative_to(evidence).as_posix()+"/receipt.json",
                     "identity":C.file_pin(directory/"receipt.json",1048576),"kind":m["kind"],"returncode":row["returncode"]})
        all_calls.append(row)
        if m.get("compilation_module") is not None:compiled.append(row)
    C.need(type(state["bytes"]) is int and state["bytes"]==total<=1073741824,"Closed complete native stream accounting")
    same(index,{"calls":rows,"count":len(rows),"stream_bytes":total},"Whole native-call index independently reconstructed")
    return compiled,all_calls

def validate_queries(evidence,queries,schedule,index,execution,runtime,all_calls):
    evidence=Path(evidence);raw,body=bounded_json(evidence/"public-types-and-axioms.json")
    same(C.pin(raw),execution["public_type_and_axiom_queries"],"Whole current-batch public query proof")
    expected=query_rows(queries,schedule,index);records=body["records"]
    C.need(body["schema"]=="p196.clean7768.public-queries.v1" and type(body["partition"]) is int and body["partition"]==index
           and isinstance(records,list) and len(records)==len(expected),"Exact current-batch query domain")
    total=0
    for record,(ordinal,row) in zip(records,expected):
        for key,want in (("index",ordinal),("module",row["module"]),("source",row["source"]),
                         ("query",C.pin(type_audit(row))),("public_names",row["public_declarations"])):
            same(record[key],want,"Whole current public query "+key)
        querypath=evidence/"query-sources"/("Types%03d.lean"%ordinal)
        C.need(querypath.read_bytes()==type_audit(row),"Literal whole #check and #print axioms source")
        matches=[p for p in execution["phases"] if p["name"]=="public-types-%03d"%ordinal]
        C.need(len(matches)==1,"One actual complete query phase")
        phase=matches[0];safe_relative(phase["receipt"]);receipt=evidence/phase["receipt"]
        C.match(receipt,phase["identity"],1048576);_,observed=bounded_json(receipt,1048576)
        same(observed,record["phase"],"Whole query phase receipt");C.successful(observed)
        C.need(len(observed["argv"])==4 and observed["argv"][:3]==["lake","env","lean"]
               and Path(observed["argv"][3]).name=="Types%03d.lean"%ordinal,"Literal strict query invocation")
        streams=[]
        for stream in ("stdout","stderr"):
            identity={k:observed["streams"][stream][k] for k in ("bytes","sha256","git_blob")}
            path=receipt.parent/(stream+".log");C.match(path,identity,67108864);streams.append(path.read_bytes())
        same(C.observe_axioms(b"".join(streams),row["public_declarations"]),record["observed_axioms"],
             "Every complete current query output and permitted axiom")
        matching=[c for c in all_calls if c["metadata"]["original_arguments"]==[observed["argv"][3]]]
        C.need(len(matching)==1 and matching[0]["metadata"]["compilation_module"] is None,
               "One bounded native query call without P196 recompilation")
        C.successful(matching[0]);same(matching[0]["metadata"]["context"],runtime["context"],"Current native query context")
        total+=len(record["public_names"])
    C.need(type(body["modules"]) is int and body["modules"]==len(expected)
           and type(body["public_queries"]) is int and body["public_queries"]==total,"Exact current query accounting")
    return {"modules":len(expected),"public_queries":total,"report":C.pin(raw),"inherited_query_credit":0}

def payload_objects(payload,modules,toolchain):
    result={}
    for module in sorted(modules):
        stem=Path(payload)/"lib/lean"/Path(*module.split("."))
        obj=stem.with_suffix(".olean");trace=stem.with_suffix(".trace")
        o=C.file_pin(obj);t=C.file_pin(trace);h=hashlib.sha256(toolchain.encode())
        for path in (obj,trace):
            with path.open("rb") as stream:
                for block in iter(lambda:stream.read(1048576),b""):h.update(block)
        C.need(C.file_pin(obj)==o and C.file_pin(trace)==t,"Product object unchanged while hashing its replay key")
        result[module]={"module":module,"olean":o,"trace":t,"replay_key":h.hexdigest()}
    return result

def validate_evidence(directory,manifest,queries,schedule,index,source,runtime_key,provider,
                      root_pin,controls_pin,configuration_pin,files,toolchain):
    clean=manifest.get("clean_proof")
    fields={"schema","configuration","controls","Root_input","evidence","objects",
            "original_endpoint_requests","historical_object_reuse","inherited_replay_credit"}
    C.need(isinstance(clean,dict) and set(clean)==fields
           and clean["schema"]=="p196.clean7768.same-run-compile-proof.v1","Explicit clean product proof")
    for name,pin in (("configuration",configuration_pin),("controls",controls_pin),("Root_input",root_pin)):
        same(clean[name],pin,"Current clean product "+name)
    C.need(all(type(clean[k]) is int and clean[k]==0 for k in
               ("original_endpoint_requests","historical_object_reuse","inherited_replay_credit")),
           "Clean producers grant no historical or replay credit")
    evidence=Path(directory)/"evidence";census=ordinary_census(evidence)
    same(census,clean["evidence"],"Every complete original current producer evidence body")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution["schema"]=="p196.clean7768.execution.v1" and execution["status"]=="PASSED_CLEAN_BATCH_ONLY"
           and execution["mode"]=="compile" and type(execution["partition"]) is int and execution["partition"]==index
           and execution["final_cleanup"]=={"killed":[],"remaining":{}}
           and isinstance(execution["elapsed_seconds"],(int,float)) and 0<=execution["elapsed_seconds"]<=20880,
           "Successful complete bounded fresh producer")
    for key in PROVIDER_KEYS:C.need(execution["provider"][key]==provider[key],"Same clean producer provider "+key)
    C.need(execution["provider"]["GITHUB_JOB"]==S.job(index),"Actual exact clean producer job")
    for key,want in (("source",source),("Root_input",root_pin),("clean_controls",controls_pin),
                     ("historical_endpoint_requests",0),("historical_object_reuse",0),("inherited_replay_credit",0),
                     ("fresh_compiled_modules",len(S.part(schedule,index)["targets"]))):
        same(execution[key],want,"Complete clean producer execution "+key)
    seen_phases=set()
    for phase in execution["phases"]:
        C.need(phase["receipt"] not in seen_phases and phase["status"]=="PASSED","All producer phases passed exactly once")
        seen_phases.add(phase["receipt"]);safe_relative(phase["receipt"])
        C.need(re.fullmatch(r"phases/[0-9]{3}-[a-z0-9-]+/receipt\.json",phase["receipt"]),"Exact phase receipt path")
        receipt=evidence/phase["receipt"];C.match(receipt,phase["identity"],1048576)
        _,row=bounded_json(receipt,1048576);C.successful(row)
        for stream in ("stdout","stderr"):
            C.match(receipt.parent/(stream+".log"),{k:row["streams"][stream][k] for k in ("bytes","sha256","git_blob")},67108864)
    build=[p for p in execution["phases"] if p["name"]=="public-shared-compile"]
    C.need(len(build)==1,"One actual fresh scheduled build phase")
    same(bounded_json(evidence/build[0]["receipt"],1048576)[1],manifest["compile_command"],
         "Whole original compiler phase equals the product manifest")
    C.match(evidence/"source-rules.json",execution["source_rules"],16777216)
    _,rules=bounded_json(evidence/"source-rules.json")
    C.need(rules["status"]=="passed" and rules["mode"]=="rules-only" and rules["errors"]==[]
           and rules["source_tree_sha256"]==source["source_tree_sha256"]
           and rules["source_modules_sha256"]=={m:p["sha256"] for m,p in S.module_pins(files).items()}
           and all(rules["phases"][k]["status"]=="not-run" for k in ("build","kernel_replay","axioms")),
           "Complete literal producer source preflight grants no native acceptance")
    for name in ("inputs-before.json","inputs-after.json"):
        _,row=bounded_json(evidence/name)
        same(row["source"],source,"Producer exact source before and after")
        same(row["files"],files,"Every selected native input unchanged")
    C.need(bounded_json(evidence/"inputs-after.json")[1]["unchanged"] is True,"Actual after-input observation")
    for name in ("clean-controls-before.json","clean-controls-after.json"):
        _,row=bounded_json(evidence/name)
        same(row["controls"],controls_pin,"Complete current control check")
        same(row["Root_input"],root_pin,"Complete genuine source selection check")
        same(C.pin(C.encoded({"schema":"p196.clean7768.control-files.v1","files":row["files"]})),controls_pin,
             "All measured control bodies reconstruct the exact selected manifest")
    _,runtime=bounded_json(evidence/"runtime-preparation.json")
    same(runtime["runtime_key"],runtime_key,"Same current official runtime family")
    same(C.pin(C.encoded(runtime["context_body"])),runtime["context"],"Whole native context")
    same(runtime["context_body"],manifest["native_context"],"Whole producer compilation context")
    calls,all_calls=complete_native_calls(evidence,runtime)
    same(calls,manifest["compiled_calls"],"All original compilation calls, no abbreviated manifest projection")
    S.validate_calls(calls,runtime["context_body"],schedule,index,source,runtime_key,S.module_pins(files))
    types=validate_queries(evidence,queries,schedule,index,execution,runtime,all_calls)
    objects=payload_objects(Path(directory)/"payload",S.part(schedule,index)["targets"],toolchain)
    same(objects,clean["objects"],"Every delivered object, trace and replay key")
    _,recorded=bounded_json(evidence/"current-owned-objects.json")
    same(recorded,objects,"Producer before-query and after-query object family")
    return {"execution":C.file_pin(evidence/"execution.json"),"evidence":C.pin(C.encoded(census)),
            "queries":types,"objects":objects,"original_endpoint_requests":0,"inherited_replay_credit":0}

def validate_prefix(products,schedule,index,source,runtime_key,provider,caps,delivered,
                    root_pin,controls_pin,configuration_pin,files,queries,toolchain):
    """Read every complete selected product and proof before any restoration exists."""
    products=Path(products);required=S.predecessors(index)
    delivered=S.delivery(C.encoded(delivered),schedule,index,provider)
    C.need(products.is_dir() and not products.is_symlink(),"Ordinary new-run delivery root")
    C.need(set(p.name for p in products.iterdir())=={r["artifact_name"] for r in delivered["parts"]},
           "Complete exact same-run artifact folders")
    manifests={};rows_by_part={};objects={};validated=[];query_count=0;query_modules=0
    for number,artifact in zip(required,delivered["parts"]):
        part=S.part(schedule,number);directory=products/artifact["artifact_name"]
        C.need(directory.is_dir() and not directory.is_symlink()
               and set(p.name for p in directory.iterdir())=={"manifest.json","payload","evidence"},"Exact clean product/proof layout")
        raw,value=bounded_json(directory/"manifest.json",S.MANIFEST_CAP)
        C.need(value.get("schema")=="p196.public-full.same-run-shared-products.v1"
               and value.get("status")=="COMPLETE_CURRENT_SHARED_COMPILATION_BATCH"
               and type(value.get("partition")) is int and value["partition"]==number,"Completed exact fresh batch")
        for key,want in (("selection",C.pin(C.encoded(schedule))),("source",source),("runtime_key",runtime_key),("targets",part["targets"])):
            same(value.get(key),want,"Same current product "+key)
        for key in PROVIDER_KEYS:C.need(value["provider"][key]==provider[key],"No cross-run product "+key)
        C.need(value["provider"]["GITHUB_JOB"]==S.job(number),"Exact successful producer job")
        C.need(value["kernel_replay_acceptance"] is False and value["private_cache"] is False
               and type(value["inherited_replay_keys"]) is int and value["inherited_replay_keys"]==0,
               "No historical, private or replay product credit")
        same(value["predecessor_manifests"],{str(i):manifests[i] for i in part["predecessors"]},"Complete prior manifest lineage")
        prior=S.prefix_rows(rows_by_part,part["predecessors"])
        same(value["prerequisite_inventory"],C.pin(C.encoded(prior)),"Exact prerequisite product bytes")
        C.successful(value["compile_command"])
        same(value["compile_command"]["argv"],S.command(schedule,number),"Literal scheduled compilation command")
        S.validate_calls(value["compiled_calls"],value["native_context"],schedule,number,source,runtime_key,S.module_pins(files))
        observed=P.census(directory/"payload",set(part["targets"]),caps)
        same(observed,value["files"],"Complete current product payload")
        C.need(type(value["file_count"]) is int and value["file_count"]==len(observed)
               and type(value["total_bytes"]) is int and value["total_bytes"]==sum(r["identity"]["bytes"] for r in observed.values()),
               "Exact complete product count and bytes")
        proof=validate_evidence(directory,value,queries,schedule,number,source,runtime_key,provider,
                                root_pin,controls_pin,configuration_pin,files,toolchain)
        C.need(not (set(objects)&set(proof["objects"])),"Every fresh module has exactly one object owner")
        objects.update(proof["objects"]);query_count+=proof["queries"]["public_queries"];query_modules+=proof["queries"]["modules"]
        manifests[number]=C.pin(raw);rows_by_part[number]=observed
        validated.append({"partition":number,"artifact":artifact,"manifest":C.pin(raw),
                          "evidence":proof["evidence"],"execution":proof["execution"],"queries":proof["queries"]})
    modules=set().union(*(set(S.part(schedule,i)["targets"]) for i in required)) if required else set()
    C.need(set(objects)==modules,"All current prerequisite object identities")
    if index==S.BATCHES:
        C.need(len(modules)==7768 and query_count==1031 and query_modules==242,
               "Every7768 fresh compilation and every1031 query complete before final restoration")
    return {"schema":"p196.clean7768.prerequisite-barrier.v1","status":"COMPLETE_BEFORE_RESTORE",
            "source":source,"schedule":C.pin(C.encoded(schedule)),"Root_input":root_pin,"controls":controls_pin,
            "providers":validated,"objects":objects,"modules":sorted(modules),
            "public_queries":query_count,"query_modules":query_modules,
            "historical_endpoint_requests":0,"historical_object_reuse":0,"inherited_replay_credit":0}

def restore(products,destination,view,schedule,index,source,runtime_key,provider,caps,evidence,
            delivered,root_pin,controls_pin,configuration_pin,files,queries,toolchain):
    destination=Path(destination);view=Path(view);evidence=Path(evidence)
    C.need(not destination.exists() and not destination.is_symlink(),"Absent clean build destination before complete validation")
    C.need(not view.exists() and not view.is_symlink(),"Fresh owned validation view")
    barrier=validate_prefix(products,schedule,index,source,runtime_key,provider,caps,delivered,
                            root_pin,controls_pin,configuration_pin,files,queries,toolchain)
    C.atomic(evidence/"clean-prerequisite-barrier.json",barrier,initial=True)
    # Every input has passed before even the disposable restore view is created.
    view.mkdir(mode=0o700)
    for row in barrier["providers"]:
        source_dir=Path(products)/row["artifact"]["artifact_name"];target=view/source_dir.name
        target.mkdir(mode=0o700);shutil.copyfile(source_dir/"manifest.json",target/"manifest.json")
        C.match(target/"manifest.json",row["manifest"],S.MANIFEST_CAP)
        (target/"payload").mkdir(mode=0o700)
        _,manifest=bounded_json(target/"manifest.json",S.MANIFEST_CAP)
        for name,entry in manifest["files"].items():
            safe_relative(name);out=target/"payload"/name;out.parent.mkdir(parents=True,exist_ok=True)
            original=source_dir/"payload"/name
            try:os.link(original,out)
            except OSError:shutil.copyfile(original,out)
            C.match(out,entry["identity"],caps["max_file_bytes"])
    prefix=S.restore(view,destination,schedule,index,source,runtime_key,provider,caps,evidence,delivered,S.module_pins(files))
    same(payload_objects(destination,prefix["modules"],toolchain),barrier["objects"],
         "Every restored object, trace and replay key equals the validated new-run producer")
    return prefix,barrier

def seal_product(product,evidence,root_pin,controls_pin,configuration_pin,objects):
    """Append complete own-job evidence after successful cleanup; no recursive prefix copy."""
    product=Path(product);evidence=Path(evidence);_,value=bounded_json(product/"manifest.json",S.MANIFEST_CAP)
    C.need("clean_proof" not in value and not (product/"evidence").exists(),"One first clean product seal")
    _,execution=bounded_json(evidence/"execution.json")
    C.need(execution["status"]=="PASSED_CLEAN_BATCH_ONLY" and execution["final_cleanup"]=={"killed":[],"remaining":{}},
           "Only fully finished successful producer may emit an admissible clean product")
    census=ordinary_census(evidence);(product/"evidence").mkdir(mode=0o700)
    for name,pin in census.items():
        out=product/"evidence"/name;out.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(evidence/name,out);C.match(out,pin,1073741824)
    same(ordinary_census(product/"evidence"),census,"Whole current proof readback")
    value["clean_proof"]={"schema":"p196.clean7768.same-run-compile-proof.v1","configuration":configuration_pin,
      "controls":controls_pin,"Root_input":root_pin,"evidence":census,"objects":objects,
      "original_endpoint_requests":0,"historical_object_reuse":0,"inherited_replay_credit":0}
    C.need(len(C.encoded(value))<=S.MANIFEST_CAP,"Complete clean manifest cap")
    return C.atomic(product/"manifest.json",value)
