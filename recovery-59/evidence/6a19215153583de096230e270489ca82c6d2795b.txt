#!/usr/bin/env python3
"""Same-candidate, same-run closed-prefix compilation; no replay acceptance."""
from pathlib import Path
import hashlib
import heapq
import importlib.util
import os
import re
import shutil
import stat

PINS = {
    "public_common.py": {"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"},
    "public_products.py": {"bytes":12038,"sha256":"72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a","git_blob":"207950cdae8129a5ef8e5e6d2ca7dca24f953a1e"},
}
COMMON_BATCHES = 32
DOWNSTREAM_GROUPS = 4
BATCHES = COMMON_BATCHES + DOWNSTREAM_GROUPS
MANIFEST_CAP = 16777216
def load(name):
    path=Path(__file__).with_name(name); raw=path.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if actual!=PINS[name]: raise ValueError("Literal public dependency: "+name)
    spec=importlib.util.spec_from_file_location(name[:-3],path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
C=load("public_common.py");P=load("public_products.py")

def same(a,b,label):
    C.need(C.encoded(a)==C.encoded(b),label)

def job(index):
    C.need(type(index) is int and 0<=index<BATCHES,"Exact shared-batch index")
    return ("common%02d"%index) if index<COMMON_BATCHES else ("tail%d"%(index-COMMON_BATCHES))

def predecessors(index):
    C.need(type(index) is int and 0<=index<=BATCHES,"Exact current prefix")
    return list(range(index if index<COMMON_BATCHES else COMMON_BATCHES)) if index<BATCHES else list(range(BATCHES))

def artifact_name(provider,index):
    job(index)
    return "p196-public-shared-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]+"-%02d"%index

def plan(modules,graph,weights):
    C.need(isinstance(modules,set) and modules and len(modules)<=100000
           and all(isinstance(n,str) and C.MODULE.fullmatch(n) for n in modules),
           "Complete finite canonical P196 module domain")
    old=P.plan(modules,graph,weights)
    multiplicity={n:0 for n in modules}
    for part in old["partitions"]:
        for n in part["closure"]:multiplicity[n]+=1
    shared={n for n in modules if multiplicity[n]>1}
    C.need(all(set(graph[n])<=shared for n in shared),"Common prerequisite domain is dependency-closed")
    degree={n:len(graph[n]) for n in shared}; children={n:[] for n in shared}
    for n in shared:
        for dep in graph[n]:children[dep].append(n)
    ready=[(-weights[n],n) for n in shared if degree[n]==0];heapq.heapify(ready);ordered=[]
    while ready:
        _,n=heapq.heappop(ready);ordered.append(n)
        for child in sorted(children[n]):
            degree[child]-=1
            if degree[child]==0:heapq.heappush(ready,(-weights[child],child))
    C.need(len(ordered)==len(shared),"Complete common topological order")
    parts=[]
    for index in range(COMMON_BATCHES):
        a=len(ordered)*index//COMMON_BATCHES;b=len(ordered)*(index+1)//COMMON_BATCHES
        own=ordered[a:b]
        parts.append({"index":index,"kind":"common","job":job(index),"targets":sorted(own),
                      "topological_targets":own,"predecessors":predecessors(index),
                      "new_source_bytes":sum(weights[n] for n in own)})
    for number,prior in enumerate(old["partitions"]):
        index=COMMON_BATCHES+number;own=sorted(set(prior["closure"])-shared)
        parts.append({"index":index,"kind":"downstream","job":job(index),"targets":own,
                      "topological_targets":None,"predecessors":predecessors(index),
                      "original_partition":number,"new_source_bytes":sum(weights[n] for n in own)})
    owners={}; prefix_proofs=[]
    for part in parts:
        index=part["index"];prior=set().union(*(set(parts[i]["targets"]) for i in part["predecessors"])) if part["predecessors"] else set()
        own=set(part["targets"])
        C.need(not (own&prior),"Assigned modules never overlap their prerequisites")
        C.need(all(set(graph[n])<=prior|own for n in own),"Every fresh module has a complete earlier or local dependency")
        if part["kind"]=="common":
            done=set(prior)
            for n in part["topological_targets"]:
                C.need(set(graph[n])<=done,"Common batch preserves exact topological dependency order");done.add(n)
        for n in own:C.need(n not in owners,"One compilation owner per current module");owners[n]=index
        prefix_proofs.append({"index":index,"prerequisite_modules":len(prior),"fresh_modules":len(own),
                              "closed_source_bytes":sum(weights[n] for n in prior|own),"dependency_closed":True})
    C.need(set(owners)==modules and len(parts)==BATCHES,"Complete disjoint compilation cover")
    C.need(sum(len(p["targets"]) for p in parts)==len(modules),"No duplicated compilation membership")
    return {"schema":"p196.public-full.closed-prefix-schedule.v1","status":"SOURCE_PLAN_NO_NATIVE_ACCEPTANCE",
            "module_count":len(modules),"graph_sha256":hashlib.sha256(C.encoded(graph)).hexdigest(),
            "literal_four_plan":C.pin(C.encoded(old)),"common_batches":COMMON_BATCHES,
            "common_modules":len(shared),"exclusive_modules":len(modules)-len(shared),
            "common_topological_order":ordered,"parts":parts,"module_owners":dict(sorted(owners.items())),
            "proofs":prefix_proofs,"scheduled_compilation_memberships":len(modules),
            "duplicated_compilation_memberships":0,
            "largest_common_new_modules":max(len(p["targets"]) for p in parts[:COMMON_BATCHES]),
            "largest_downstream_new_modules":max(len(p["targets"]) for p in parts[COMMON_BATCHES:]),
            "native_acceptance":False,"inherited_replay_credit":0,"elapsed_success":None}

def part(selection,index):
    job(index)
    C.need(selection.get("schema")=="p196.public-full.closed-prefix-schedule.v1"
           and type(selection.get("common_batches")) is int and selection["common_batches"]==COMMON_BATCHES
           and len(selection.get("parts",[]))==BATCHES,"Exact closed-prefix schedule")
    row=selection["parts"][index]
    C.need(type(row["index"]) is int and row["index"]==index and row["job"]==job(index)
           and row["predecessors"]==predecessors(index)
           and row["targets"]==sorted(set(row["targets"]))
           and all(C.MODULE.fullmatch(n) for n in row["targets"]),"Exact current owned module batch")
    return row

def module_pins(files):
    return {n[5:-5].replace("/","."):r["identity"] for n,r in files.items()
            if n.startswith("lean/P196/") and n.endswith(".lean")}

def domain(selection,index,source):
    own=[] if index==BATCHES else part(selection,index)["targets"]
    return {"schema":"p196.public-full.fresh-compilation-domain.v1","selection":C.pin(C.encoded(selection)),
            "source":source,"partition":None if index==BATCHES else index,"modules":own}

def command(selection,index):
    own=part(selection,index)["targets"]
    return ["lake","build",*own] if own else ["/usr/bin/true"]

def delivery(raw,selection,index,provider):
    C.need(type(raw) is bytes and len(raw)<=65536,"Finite exact shared-artifact delivery")
    value=C.strict(raw);required=predecessors(index)
    C.need(set(value)=={"schema","repository","head","run_id","attempt","parts"}
           and value["schema"]=="p196.public-full.shared-artifact-delivery.v1","Typed shared-artifact delivery")
    for key,env in [("repository","GITHUB_REPOSITORY"),("head","GITHUB_SHA"),("run_id","GITHUB_RUN_ID"),("attempt","GITHUB_RUN_ATTEMPT")]:
        C.need(type(value[key]) is str and value[key]==provider[env],"Same-run artifact provider: "+key)
    C.need(isinstance(value["parts"],list) and len(value["parts"])==len(required),"Exact predecessor artifact domain")
    ids=set()
    for want,row in zip(required,value["parts"]):
        C.need(isinstance(row,dict) and set(row)=={"partition","producer_job","artifact_id","artifact_digest","artifact_name"},
               "Exact artifact record fields")
        C.need(type(row["partition"]) is int and row["partition"]==want and row["producer_job"]==job(want)
               and isinstance(row["artifact_id"],str) and re.fullmatch("[1-9][0-9]*",row["artifact_id"])
               and isinstance(row["artifact_digest"],str) and re.fullmatch("[0-9a-f]{64}",row["artifact_digest"])
               and row["artifact_name"]==artifact_name(provider,want) and row["artifact_id"] not in ids,
               "Unique exact current producer artifact")
        ids.add(row["artifact_id"])
        if want<len(selection["parts"]):part(selection,want)
    return value

def validate_calls(calls,context,selection,index,source,runtime_key,pins):
    own=set(part(selection,index)["targets"])
    same(context.get("compilation_domain"),domain(selection,index,source),"Exact compiler source domain")
    C.need(context.get("schema")=="p196.public-full.native-context.v1" and context.get("private_restore") is False
           and type(context.get("inherited_replay_credit")) is int and context["inherited_replay_credit"]==0,
           "No private or inherited compilation authority")
    same(context["lean"]["native_identity"],runtime_key["compiler_native"],"Exact current compiler in context")
    C.need(isinstance(calls,list) and len(calls)==len(own),"Every owned module compiled exactly once")
    seen=set();context_pin=C.pin(C.encoded(context))
    for row in calls:
        C.successful(row);m=row["metadata"];name=m.get("compilation_module")
        C.need(type(name) is str and name in own and name not in seen and m["kind"]=="lean",
               "No prior-prefix or duplicate compilation call")
        same(m["context"],context_pin,"Native call exact immutable context")
        same(m["native"],runtime_key["compiler_native"],"Native call official compiler identity")
        same(m["compilation_source_before"],pins[name],"Native call whole current source before")
        same(m["compilation_source_after"],pins[name],"Native call whole current source after")
        C.need(type(m["per_module_wall_seconds"]) is int and m["per_module_wall_seconds"]==1200
               and type(m["per_module_address_space"]) is int and m["per_module_address_space"]==8589934592,
               "Unchanged per-module time and memory")
        seen.add(name)
    C.need(seen==own,"Complete exact current compilation call domain")

def prefix_rows(by_part,indices):
    rows={}
    for index in indices:
        C.need(index in by_part,"Every earlier product is present")
        for name,row in by_part[index].items():
            C.need(name not in rows,"No duplicate compiled product owner");rows[name]=row
    return dict(sorted(rows.items()))

def restore(products,destination,selection,index,source,runtime_key,provider,caps,evidence,delivered,pins):
    products=Path(products);destination=Path(destination);evidence=Path(evidence)
    required=predecessors(index)
    delivered=delivery(C.encoded(delivered),selection,index,provider)
    C.need(not destination.exists() and not destination.is_symlink(),"Fresh owned build destination")
    C.need(products.is_dir() and not products.is_symlink(),"Ordinary same-run delivery root")
    expected={row["artifact_name"] for row in delivered["parts"]}
    C.need(set(p.name for p in products.iterdir())==expected,"Complete exact downloaded artifact folders")
    destination.mkdir(mode=0o700,parents=True); manifests={}; rows_by_part={}; received=[]
    for number,artifact in zip(required,delivered["parts"]):
        row=part(selection,number);directory=products/artifact["artifact_name"]
        C.need(directory.is_dir() and not directory.is_symlink()
               and set(p.name for p in directory.iterdir())=={"manifest.json","payload"},"Exact shared product layout")
        C.regular(directory/"manifest.json");raw=(directory/"manifest.json").read_bytes()
        C.need(len(raw)<=MANIFEST_CAP,"Bounded complete product manifest")
        value=C.strict(raw)
        C.need(value.get("schema")=="p196.public-full.same-run-shared-products.v1"
               and value.get("status")=="COMPLETE_CURRENT_SHARED_COMPILATION_BATCH"
               and type(value.get("partition")) is int and value["partition"]==number,"Completed exact producer batch")
        for key,expected_value in [("selection",C.pin(C.encoded(selection))),("source",source),
                                   ("runtime_key",runtime_key),("targets",row["targets"])]:
            same(value.get(key),expected_value,"Exact shared product "+key)
        for key in ("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW"):
            C.need(type(value["provider"].get(key)) is str and value["provider"][key]==provider[key],
                   "No cross-run or cross-source product: "+key)
        C.need(value["provider"].get("GITHUB_JOB")==job(number),"Exact producer job identity")
        C.need(value.get("kernel_replay_acceptance") is False and value.get("private_cache") is False
               and type(value.get("inherited_replay_keys")) is int and value["inherited_replay_keys"]==0,
               "No compilation-to-replay promotion")
        expected_parents={str(i):manifests[i] for i in row["predecessors"]}
        same(value["predecessor_manifests"],expected_parents,"Exact complete earlier manifest lineage")
        prior=prefix_rows(rows_by_part,row["predecessors"])
        same(value["prerequisite_inventory"],C.pin(C.encoded(prior)),"Exact prerequisite product bytes")
        C.successful(value["compile_command"])
        same(value["compile_command"]["argv"],command(selection,number),"Exact finite batch command")
        validate_calls(value["compiled_calls"],value["native_context"],selection,number,source,runtime_key,pins)
        observed=P.census(directory/"payload",set(row["targets"]),caps)
        same(observed,value["files"],"Every delivered current product byte")
        C.need(type(value.get("file_count")) is int and value["file_count"]==len(observed)
               and type(value.get("total_bytes")) is int and value["total_bytes"]==sum(r["identity"]["bytes"] for r in observed.values()),
               "Complete shared product count and byte census")
        for name,entry in observed.items():
            target=destination/name;target.parent.mkdir(parents=True,exist_ok=True)
            C.need(not target.exists() and not target.is_symlink(),"One physical output per compiler owner")
            os.replace(directory/"payload"/name,target);os.chmod(target,0o644)
            C.match(target,entry["identity"],caps["max_file_bytes"])
        with (evidence/("shared-batch-%02d-manifest.json"%number)).open("xb") as stream:
            stream.write(raw);stream.flush();os.fsync(stream.fileno())
        manifests[number]=C.pin(raw);rows_by_part[number]=observed
        received.append({"partition":number,"artifact":artifact,"manifest":C.pin(raw),
                         "file_count":len(observed),"total_bytes":value["total_bytes"]})
    combined=prefix_rows(rows_by_part,required)
    modules=set().union(*(set(part(selection,i)["targets"]) for i in required)) if required else set()
    same(P.census(destination,modules,caps),combined,"Complete exact restored prefix and no extra objects")
    return {"schema":"p196.public-full.complete-shared-prefix.v1","received":received,
            "manifests":{str(i):manifests[i] for i in required},"files":combined,"modules":sorted(modules),
            "compilation_owners":{n:selection["module_owners"][n] for n in sorted(modules)},
            "inverse":"The immutable delta manifest for each unique module owner reconstructs every producer byte and path. All same-run original artifacts remain separate.",
            "kernel_replay_acceptance":False,"inherited_replay_keys":0,"Root_acceptance":None}

def emit(build,destination,selection,index,source,runtime_key,provider,phase,caps,prefix,calls,context,pins):
    own=part(selection,index)["targets"];C.successful(phase)
    same(phase["argv"],command(selection,index),"Exact owned compiler command")
    validate_calls(calls,context,selection,index,source,runtime_key,pins)
    prior=set(prefix["modules"]);C.need(not (prior&set(own)),"No previously compiled ownership")
    all_rows=P.census(build,prior|set(own),caps)
    same({n:r for n,r in all_rows.items() if P.output_module(n,prior|set(own)) in prior},prefix["files"],
         "Imported prerequisite bytes remain completely unchanged")
    rows={n:r for n,r in all_rows.items() if P.output_module(n,prior|set(own)) in set(own)}
    destination=Path(destination);destination.mkdir(mode=0o700,parents=False,exist_ok=False)
    payload=destination/"payload";payload.mkdir(mode=0o700)
    for name,row in rows.items():
        target=payload/name;target.parent.mkdir(parents=True,exist_ok=True)
        try:os.link(Path(build)/name,target)
        except OSError:shutil.copyfile(Path(build)/name,target)
        C.match(target,row["identity"],caps["max_file_bytes"])
    same(P.census(payload,set(own),caps),rows,"Whole disjoint current-product readback")
    result={"schema":"p196.public-full.same-run-shared-products.v1",
            "status":"COMPLETE_CURRENT_SHARED_COMPILATION_BATCH","partition":index,
            "selection":C.pin(C.encoded(selection)),"source":source,"runtime_key":runtime_key,
            "provider":provider,"targets":own,"predecessor_manifests":prefix["manifests"],
            "prerequisite_inventory":C.pin(C.encoded(prefix["files"])),"files":rows,
            "file_count":len(rows),"total_bytes":sum(r["identity"]["bytes"] for r in rows.values()),
            "compile_command":phase,"compiled_calls":calls,"native_context":context,
            "kernel_replay_acceptance":False,"private_cache":False,"inherited_replay_keys":0}
    C.need(len(C.encoded(result))<=MANIFEST_CAP,"Complete bounded shared product manifest")
    C.atomic(destination/"manifest.json",result,initial=True)
    return result

def preserve_partial(build,destination,selection,index,source,runtime_key,provider,caps):
    """Retain all interrupted local bytes as data; restore rejects this schema."""
    job(index);build=Path(build);destination=Path(destination)
    C.need(build.is_dir() and not build.is_symlink(),"Owned partial public build")
    destination.mkdir(mode=0o700,parents=False,exist_ok=False)
    payload=destination/"payload";payload.mkdir(mode=0o700);rows={};total=0
    for original in sorted(build.rglob("*")):
        st=original.lstat();C.need(not stat.S_ISLNK(st.st_mode),"No partial-output symlinks")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"Ordinary partial output only")
        name=original.relative_to(build).as_posix()
        C.need(not name.startswith("/") and all(p not in ("",".","..") for p in name.split("/")),"Exact partial path")
        identity=C.file_pin(original,caps["max_file_bytes"]);total+=identity["bytes"]
        C.need(total<=caps["max_total_bytes"] and len(rows)<caps["max_files"],"Partial preservation bound")
        target=payload/name;target.parent.mkdir(parents=True,exist_ok=True)
        try:os.link(original,target)
        except OSError:shutil.copyfile(original,target)
        C.match(target,identity,caps["max_file_bytes"]);rows[name]={"mode":"100644","identity":identity}
    value={"schema":"p196.public-full.unaccepted-shared-partial.v1","status":"PARTIAL_DATA_ONLY_NO_NATIVE_ACCEPTANCE",
           "partition":index,"selection":C.pin(C.encoded(selection)),"source":source,"runtime_key":runtime_key,
           "provider":provider,"files":rows,"file_count":len(rows),"total_bytes":total,
           "kernel_replay_acceptance":False,"private_cache":False,"inherited_replay_keys":0,
           "future_use_requires_separate_complete_source_review":True}
    C.atomic(destination/"manifest.json",value,initial=True);return value
