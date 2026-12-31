#!/usr/bin/env python3
"""Read-only current public source graph and scheduling measurements; no native execution."""
from pathlib import Path, PurePosixPath
import argparse
import collections
import hashlib
import heapq
import importlib.util
import json
import math
import os
import re
import signal
import stat
import sys
import time
import traceback

PACKAGE=Path(__file__).resolve().parent
LIBRARY_PINS={"public_common.py":{"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"},"public_products.py":{"bytes":12038,"sha256":"72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a","git_blob":"207950cdae8129a5ef8e5e6d2ca7dca24f953a1e"},"lean_source.py":{"bytes":2359,"sha256":"95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764","git_blob":"e5be91155c1263d12742047dee17bfc1a831b411"},"public_schedule.py":{"bytes":19988,"sha256":"68935d4317446116e077b6f34363079ed33e60f2ba604eb99c9377249aee48f6","git_blob":"6a19215153583de096230e270489ca82c6d2795b"}}
PARTITION_COUNTS=(4,8,16,32)
MAX_MODULES=8192
MAX_EDGES=524288
INPUT_FILE_CAP=67108864
INPUT_TOTAL_CAP=536870912
OUTPUT_FILE_CAP=67108864
OUTPUT_TOTAL_CAP=268435456
OUTPUT_FILE_COUNT=256
WHOLE_WALL_SECONDS=1500
OWNED_CASE_COUNT=38

def byte_pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def exact_module(name,expected):
    path=PACKAGE/(name+".py")
    if not path.is_file() or path.is_symlink():
        raise ValueError("Ordinary selected Python library")
    raw=path.read_bytes()
    if byte_pin(raw)!=expected:
        raise ValueError("Whole selected Python library identity")
    spec=importlib.util.spec_from_file_location("graph_probe_"+name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

C=exact_module("public_common",LIBRARY_PINS["public_common.py"])
P=exact_module("public_products",LIBRARY_PINS["public_products.py"])
L=exact_module("lean_source",LIBRARY_PINS["lean_source.py"])
S=exact_module("public_schedule",LIBRARY_PINS["public_schedule.py"])

def balanced_plan(modules,graph,weights,partition_count):
    C.need(type(partition_count) is int and partition_count in (4,8,16,32),"Exact measured partition domain")
    C.need(set(graph)==set(weights)==set(modules),"Complete current import graph")
    C.need(all(type(v) is int and v>=0 for v in weights.values()),"Finite source weights")
    indegree={name:len(set(graph[name])) for name in modules};reverse={name:[] for name in modules}
    for name,deps in graph.items():
        C.need(len(deps)==len(set(deps)) and set(deps)<=set(modules),"Exact local dependency domain")
        for dep in deps:reverse[dep].append(name)
    ready=sorted(n for n in modules if indegree[n]==0);seen=[]
    while ready:
        name=ready.pop();seen.append(name)
        for child in reverse[name]:
            indegree[child]-=1
            if indegree[child]==0:ready.append(child)
    C.need(len(seen)==len(modules),"Acyclic complete P196 imports")
    targets=[[] for _ in range(partition_count)];totals=[0]*partition_count
    for name in sorted(modules,key=lambda n:(-weights[n],n)):
        index=min(range(partition_count),key=lambda i:(totals[i],i))
        targets[index].append(name);totals[index]+=max(1,weights[name])
    parts=[]
    for index,owned in enumerate(targets):
        closure=set(owned);pending=list(owned)
        while pending:
            for dep in graph[pending.pop()]:
                if dep not in closure:closure.add(dep);pending.append(dep)
        parts.append({"partition":index,"targets":sorted(owned),"closure":sorted(closure),
                      "target_source_bytes":sum(weights[n] for n in owned),
                      "closed_source_bytes":sum(weights[n] for n in closure)})
    C.need(set().union(*(set(p["targets"]) for p in parts))==set(modules)
           and sum(len(p["targets"]) for p in parts)==len(modules),"Disjoint target cover")
    return {"schema":("p196.public-full.four-compilation-closures.v1" if partition_count==4 else "p196.public-graph-probe.compilation-closures-model.v1"),"module_count":len(modules),
            "graph_sha256":hashlib.sha256(C.encoded(graph)).hexdigest(),"partitions":parts,
            "native_acceptance":False,"inherited_replay_credit":0}

def safe_source_name(name):
    C.need(isinstance(name,str),"Text public source path")
    path=PurePosixPath(name)
    C.need(path.as_posix()==name and not path.is_absolute()
           and all(p not in ("",".","..") for p in path.parts)
           and not any(ord(c)<32 or c=="\\" for c in name),"Safe public source path")
    C.need(name.startswith("lean/") or name=="tools/lean_source.py","Exact public input domain")
    return name

def parse_tree(raw):
    C.need(type(raw) is bytes and len(raw)<=16777216 and raw.endswith(b"\0"),"Complete bounded Git tree stream")
    rows={}
    for item in raw.split(b"\0")[:-1]:
        metadata,name_raw=item.split(b"\t",1)
        mode,kind,sha,size=metadata.decode("ascii").split()
        name=safe_source_name(name_raw.decode("utf-8"))
        C.need(mode=="100644" and kind=="blob" and re.fullmatch("[0-9a-f]{40}",sha)
               and re.fullmatch("(0|[1-9][0-9]*)",size) and int(size)<=INPUT_FILE_CAP
               and name not in rows,"Ordinary unique typed public input")
        rows[name]={"mode":mode,"git_blob":sha,"bytes":int(size)}
        C.need(len(rows)<=MAX_MODULES+1024,"Finite public input count")
    C.need(rows and sum(r["bytes"] for r in rows.values())<=INPUT_TOTAL_CAP,"Finite complete input bytes")
    return rows

def dependency_masks(modules,graph,weights):
    C.need(len(modules)<=MAX_MODULES and sum(map(len,graph.values()))<=MAX_EDGES,"Finite graph domain")
    P.plan(modules,graph,weights)
    names=sorted(modules);indices={name:i for i,name in enumerate(names)}
    remaining={n:len(graph[n]) for n in names};reverse={n:[] for n in names}
    for n in names:
        for dep in graph[n]:reverse[dep].append(n)
    ready=[n for n in names if remaining[n]==0];heapq.heapify(ready)
    masks={};depths={};order=[]
    while ready:
        n=heapq.heappop(ready);mask=1<<indices[n]
        for dep in graph[n]:mask|=masks[dep]
        masks[n]=mask;depths[n]=1+max((depths[d] for d in graph[n]),default=0);order.append(n)
        for child in sorted(reverse[n]):
            remaining[child]-=1
            if remaining[child]==0:heapq.heappush(ready,child)
    C.need(len(order)==len(names),"Complete topological mask census")
    return names,masks,depths,order,reverse

def mask_weight(mask,names,weights):
    total=0
    while mask:
        bit=mask&-mask;total+=weights[names[bit.bit_length()-1]];mask-=bit
    return total

def partition_metrics(plan,modules,weights):
    C.need(sum(len(row["targets"]) for row in plan["partitions"])==len(modules)
           and set().union(*(set(row["targets"]) for row in plan["partitions"]))==set(modules),
           "Exact target cover for scheduling metric")
    counts=collections.Counter(n for row in plan["partitions"] for n in row["closure"])
    C.need(set(counts)==set(modules),"Every input appears in its own closure")
    rows=[{"partition":r["partition"],"targets":len(r["targets"]),"closed_modules":len(r["closure"]),
           "target_source_bytes":r["target_source_bytes"],"closed_source_bytes":r["closed_source_bytes"]}
          for r in plan["partitions"]]
    return {"partitions":rows,"partition_count":len(rows),"unique_modules":len(modules),
            "scheduled_module_memberships":sum(counts.values()),
            "duplicate_module_memberships":sum(counts.values())-len(modules),
            "scheduled_source_bytes":sum(weights[n]*count for n,count in counts.items()),
            "duplicate_source_bytes":sum(weights[n]*(count-1) for n,count in counts.items()),
            "unique_source_bytes":sum(weights.values()),
            "largest_closed_modules":max(r["closed_modules"] for r in rows),
            "largest_closed_source_bytes":max(r["closed_source_bytes"] for r in rows),
            "multiplicity_histogram":{str(k):sum(v==k for v in counts.values()) for k in sorted(set(counts.values()))},
            "module_multiplicity":{n:counts[n] for n in sorted(counts)},
            "wall_seconds_prediction":None,"compile_success":None,"native_acceptance":False}

def changed_dependents(graph,changed):
    C.need(set(changed)<=set(graph),"Exact changed-module domain")
    reverse={n:[] for n in graph}
    for n,deps in graph.items():
        for dep in deps:reverse[dep].append(n)
    affected=set(changed);pending=list(changed)
    while pending:
        for child in reverse[pending.pop()]:
            if child not in affected:affected.add(child);pending.append(child)
    return sorted(affected)

def original_weights(selection,files,weights,expected_count):
    C.need(type(expected_count) is int and expected_count>0
           and type(selection.get("files")) is list and len(selection["files"])==expected_count,
           "Exact source-repair domain")
    result=dict(weights);seen=set()
    for row in selection["files"]:
        path=safe_source_name(row["path"])
        C.need(path.startswith("lean/P196/") and path.endswith(".lean") and path not in seen
               and row["mode"]=="100644","Exact distinct repaired source path")
        seen.add(path);module=path[5:-5].replace("/",".")
        C.need(module in weights and files[path]["identity"]==row["after"],
               "Current repaired source whole identity")
        for key in ("before","after"):
            value=row[key]
            C.need(set(value)=={"bytes","sha256","git_blob"} and type(value["bytes"]) is int
                   and 0<=value["bytes"]<=INPUT_FILE_CAP and re.fullmatch("[0-9a-f]{64}",value["sha256"])
                   and re.fullmatch("[0-9a-f]{40}",value["git_blob"]),"Typed whole repair identity")
        C.need(weights[module]==row["after"]["bytes"],"Current source-byte weight")
        result[module]=row["before"]["bytes"]
    return result,sorted(path[5:-5].replace("/",".") for path in seen)

CONSOLIDATION_MODULE="P196.Bands.Regeneration.EighteenRunBirths.BaseBirths_compile_01"
CANONICAL_MODULE="P196.Nondecimal.GeneralBase.OverflowBirths.BaseBirths"
CONSOLIDATION_PATH="lean/"+CONSOLIDATION_MODULE.replace(".","/")+".lean"
CANONICAL_PATH="lean/"+CANONICAL_MODULE.replace(".","/")+".lean"
CONSOLIDATION_REGISTRY="lean/registry.d/bands/regeneration/eighteen-run-births/RunBirthsReviewPending.json"

def strict_identity(value):
    C.need(type(value) is dict and set(value)=={"bytes","sha256","git_blob"}
           and type(value["bytes"]) is int and 0<=value["bytes"]<=INPUT_FILE_CAP
           and type(value["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",value["sha256"])
           and type(value["git_blob"]) is str and re.fullmatch("[0-9a-f]{40}",value["git_blob"]),
           "Strict complete source identity")
    return value

def native_lean_tree(files):
    C.need(type(files) is dict and 0<len(files)<=MAX_MODULES+1024,"Finite complete Lean inverse domain")
    root={};total=0;leaves=0
    for name,row in sorted(files.items()):
        safe_source_name(name)
        C.need(type(row) is dict and set(row)=={"mode","identity"} and row["mode"]=="100644",
               "Ordinary typed Lean inverse leaf")
        identity=strict_identity(row["identity"]);total+=identity["bytes"]
        C.need(total<=INPUT_TOTAL_CAP,"Finite whole source inverse bytes")
        if name=="tools/lean_source.py":continue
        parts=name[5:].split("/");node=root
        for component in parts[:-1]:
            C.need(component not in node or type(node[component]) is dict,"No inverse file-directory collision")
            node=node.setdefault(component,{})
        C.need(parts[-1] not in node,"Unique complete inverse leaf")
        node[parts[-1]]=("100644",identity["git_blob"]);leaves+=1
    C.need(leaves>0,"Nonempty complete Lean inverse")
    def digest(node):
        entries=[]
        for name,value in sorted(node.items(),key=lambda item:(item[0]+("/" if type(item[1]) is dict else "")).encode("utf-8")):
            mode,sha=("40000",digest(value)) if type(value) is dict else value
            entries.append(mode.encode("ascii")+b" "+name.encode("utf-8")+b"\0"+bytes.fromhex(sha))
        raw=b"".join(entries)
        return hashlib.sha1(b"tree "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()
    return digest(root)

def consolidation_baseline(selection,files,graph,weights,baseline,current):
    C.need(type(selection) is dict
           and selection.get("schema")=="p196.public-native.BaseBirths-consolidation.selection.v1",
           "Exact typed two-file consolidation")
    for snapshot in (baseline,current):
        C.need(type(snapshot) is dict and set(snapshot)=={"commit","tree","lean_tree"}
               and all(type(v) is str and re.fullmatch("[0-9a-f]{40}",v) for v in snapshot.values()),
               "Exact typed source snapshot")
    C.need(C.encoded(selection.get("original_source_snapshot"))==C.encoded(baseline),
           "Exact selected baseline source snapshot")
    C.need(type(graph) is dict and type(weights) is dict and set(graph)==set(weights)
           and type(selection.get("current_module_count")) is int
           and selection["current_module_count"]==len(graph),"Complete current consolidation graph domain")
    P.plan(set(graph),graph,weights)
    operations=selection.get("operations")
    C.need(type(operations) is list and len(operations)==2
           and [r.get("path") for r in operations if type(r) is dict]
               ==[CONSOLIDATION_PATH,CONSOLIDATION_REGISTRY],"Exact ordered source and registry modifications")
    previous=dict(files)
    for row in operations:
        path=safe_source_name(row["path"])
        C.need(row.get("operation")=="M" and path in files,"Existing selected modification only")
        for side in ("before","after"):
            value=row.get(side)
            C.need(type(value) is dict and set(value)=={"mode","bytes","sha256","git_blob"}
                   and value["mode"]=="100644","Exact selected ordinary modification tuple")
            strict_identity({k:value[k] for k in ("bytes","sha256","git_blob")})
        expected={"mode":row["after"]["mode"],"identity":{k:row["after"][k] for k in ("bytes","sha256","git_blob")}}
        C.need(C.encoded(files[path])==C.encoded(expected),"Complete current selected afterimage")
        previous[path]={"mode":row["before"]["mode"],"identity":{k:row["before"][k] for k in ("bytes","sha256","git_blob")}}
    canonical=selection.get("canonical_implementation")
    C.need(type(canonical) is dict and set(canonical)=={"path","identity","changed"}
           and canonical["path"]==CANONICAL_PATH and canonical["changed"] is False,
           "Literal canonical implementation selection")
    strict_identity(canonical["identity"])
    C.need(C.encoded(files.get(CANONICAL_PATH))==C.encoded({"mode":"100644","identity":canonical["identity"]})
           and C.encoded(previous[CONSOLIDATION_PATH]["identity"])==C.encoded(canonical["identity"]),
           "Whole old compatibility definitions remain literal in canonical source")
    delta=selection.get("semantic_graph_delta")
    C.need(type(delta) is dict and delta.get("module")==CONSOLIDATION_MODULE
           and delta.get("before_P196_imports")==[]
           and delta.get("after_P196_imports")==[CANONICAL_MODULE]
           and delta.get("canonical_P196_imports")==[]
           and delta.get("all_other_import_bodies_changed") is False,
           "Exact one-edge import change")
    C.need(graph.get(CONSOLIDATION_MODULE)==[CANONICAL_MODULE]
           and graph.get(CANONICAL_MODULE)==[],"Current parsed imports equal the selected edge")
    for label,expected in (("old_source_bytes",operations[0]["before"]["bytes"]),
                           ("new_source_bytes",operations[0]["after"]["bytes"])):
        C.need(type(delta.get(label)) is int and delta[label]==expected,"Exact selected graph byte weight")
    C.need(weights[CONSOLIDATION_MODULE]==operations[0]["after"]["bytes"]
           and weights[CANONICAL_MODULE]==canonical["identity"]["bytes"],"Exact current parsed source weights")
    current_tree=native_lean_tree(files);baseline_tree=native_lean_tree(previous)
    C.need(current_tree==current["lean_tree"] and baseline_tree==baseline["lean_tree"],
           "Whole current and exact two-file inverse Lean trees")
    before_graph={name:list(deps) for name,deps in graph.items()}
    before_graph[CONSOLIDATION_MODULE]=[]
    before_weights=dict(weights);before_weights[CONSOLIDATION_MODULE]=operations[0]["before"]["bytes"]
    P.plan(set(before_graph),before_graph,before_weights)
    inverse={"schema":"p196.public-graph-probe.two-file-source-inverse.v1",
             "baseline":baseline,"current":current,"files":previous,
             "operations":operations,"canonical_implementation":canonical,
             "baseline_lean_tree":baseline_tree,"current_lean_tree":current_tree,
             "changed_module":CONSOLIDATION_MODULE,"graph_edge_delta":delta,
             "complete_selected_input_inverse":True,"native_acceptance":False}
    return before_graph,before_weights,[CONSOLIDATION_MODULE],inverse

WIDTH_FIVE_MODULE="P196.Nondecimal.GeneralBase.NormalizationSharpness.WidthFive"
WIDTH_FIVE_PATH="lean/"+WIDTH_FIVE_MODULE.replace(".","/")+".lean"
WIDTH_FIVE_IMPORTS=["P196.Nondecimal.GeneralBase.NumericSemantics.BaseDigits"]
WIDTH_FIVE_ANCHOR="theorem witness_columns (b z : Nat) (hb : 1 < b) (hz : z ≤ b - 2)\n    (heven : (b + z) % 2 = 0) :\n    ∀ i, i < 5 → columnSum (witnessDigits b z) 5 i = pairWord b z i := by\n"
WIDTH_FIVE_INSERTION="  have _ := witness_canonical b z hb hz\n"

def strict_source_baseline(selection,files,graph,weights,baseline,current,current_body):
    C.need(type(selection) is dict and set(selection)=={"schema","prior_consolidation","intermediate_snapshot","current_snapshot","patch"}
           and selection["schema"]=="p196.public-native.WidthFive-source-use.selection.v1",
           "Exact typed WidthFive continuation")
    for snapshot in (baseline,current,selection["intermediate_snapshot"],selection["current_snapshot"]):
        C.need(type(snapshot) is dict and set(snapshot)=={"commit","tree","lean_tree"}
               and all(type(v) is str and re.fullmatch("[0-9a-f]{40}",v) for v in snapshot.values()),
               "Exact typed WidthFive snapshot")
    C.need(C.encoded(selection["current_snapshot"])==C.encoded(current),"Exact selected current WidthFive snapshot")
    row=selection["patch"]
    C.need(type(row) is dict and set(row)=={"operation","path","before","after","byte_offset","anchor_utf8","insertion_utf8"}
           and row["operation"]=="M" and row["path"]==WIDTH_FIVE_PATH,
           "Exact single WidthFive source modification")
    for side in ("before","after"):
        value=row[side]
        C.need(type(value) is dict and set(value)=={"mode","bytes","sha256","git_blob"} and value["mode"]=="100644",
               "Exact ordinary WidthFive source tuple")
        strict_identity({key:value[key] for key in ("bytes","sha256","git_blob")})
    old_pin={key:row["before"][key] for key in ("bytes","sha256","git_blob")}
    new_pin={key:row["after"][key] for key in ("bytes","sha256","git_blob")}
    C.need(type(current_body) is bytes and len(current_body)<=INPUT_FILE_CAP
           and C.pin(current_body)==new_pin
           and C.encoded(files.get(WIDTH_FIVE_PATH))==C.encoded({"mode":"100644","identity":new_pin}),
           "Whole current WidthFive source bytes")
    C.need(type(row["anchor_utf8"]) is str and row["anchor_utf8"]==WIDTH_FIVE_ANCHOR
           and type(row["insertion_utf8"]) is str and row["insertion_utf8"]==WIDTH_FIVE_INSERTION,
           "Only the exact anonymous proved-witness insertion")
    anchor=WIDTH_FIVE_ANCHOR.encode("utf-8");insert=WIDTH_FIVE_INSERTION.encode("utf-8");offset=row["byte_offset"]
    C.need(type(offset) is int and 0<=offset<=len(current_body)-len(insert)
           and len(insert)==40 and row["after"]["bytes"]==row["before"]["bytes"]+40,
           "Exact finite WidthFive byte splice")
    C.need(current_body.count(anchor)==1 and offset==current_body.index(anchor)+len(anchor)
           and current_body[offset:offset+len(insert)]==insert,
           "Exact public statement and selected local proof line")
    original=current_body[:offset]+current_body[offset+len(insert):]
    C.need(C.pin(original)==old_pin and original[:offset]+insert+original[offset:]==current_body,
           "Complete original WidthFive body inverse")
    parsed_before=sorted(set(d for d in L.imports(original.decode("utf-8")) if d=="P196" or d.startswith("P196.")))
    parsed_after=sorted(set(d for d in L.imports(current_body.decode("utf-8")) if d=="P196" or d.startswith("P196.")))
    C.need(parsed_before==parsed_after==WIDTH_FIVE_IMPORTS
           and graph.get(WIDTH_FIVE_MODULE)==WIDTH_FIVE_IMPORTS,
           "Literal WidthFive import edge")
    C.need(type(weights.get(WIDTH_FIVE_MODULE)) is int
           and weights[WIDTH_FIVE_MODULE]==new_pin["bytes"],"Exact current WidthFive byte weight")
    current_tree=native_lean_tree(files)
    C.need(current_tree==current["lean_tree"],"Complete current WidthFive Lean tree")
    previous=dict(files);previous[WIDTH_FIVE_PATH]={"mode":"100644","identity":old_pin}
    intermediate=selection["intermediate_snapshot"]
    C.need(native_lean_tree(previous)==intermediate["lean_tree"],"Whole one-source inverse to prior consolidation tree")
    previous_weights=dict(weights);previous_weights[WIDTH_FIVE_MODULE]=old_pin["bytes"]
    before_graph,before_weights,changed,prior_inverse=consolidation_baseline(
        selection["prior_consolidation"],previous,graph,previous_weights,baseline,intermediate)
    changed=sorted(changed+[WIDTH_FIVE_MODULE])
    C.need(len(changed)==len(set(changed))==2,"Exact two changed module identities")
    prior_details={key:value for key,value in prior_inverse.items() if key!="files"}
    inverse={"schema":"p196.public-graph-probe.WidthFive-plus-consolidation-inverse.v1",
             "baseline":baseline,"intermediate":intermediate,"current":current,
             "files":prior_inverse["files"],"prior_consolidation_inverse":prior_details,
             "source_patch":row,"baseline_lean_tree":prior_inverse["baseline_lean_tree"],
             "intermediate_lean_tree":intermediate["lean_tree"],"current_lean_tree":current_tree,
             "changed_modules":changed,"complete_selected_input_inverse":True,
             "whole_source_byte_inverse":True,"inherited_replay_credit":0,"native_acceptance":False}
    return before_graph,before_weights,changed,inverse

def evidence_census(root):
    rows={};total=0
    for path in sorted(root.rglob("*")):
        st=path.lstat()
        C.need(not stat.S_ISLNK(st.st_mode),"No evidence symlink")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"Ordinary complete evidence")
        name=path.relative_to(root).as_posix()
        if name=="evidence-census.json":continue
        value=C.file_pin(path,OUTPUT_FILE_CAP);total+=value["bytes"]
        C.need(len(rows)<OUTPUT_FILE_COUNT and total<=OUTPUT_TOTAL_CAP,"Finite evidence census")
        rows[name]=value
    return {"schema":"p196.public-graph-probe.evidence-census.v1","files":rows,
            "file_count":len(rows),"total_bytes":total,"self_index_excluded":"evidence-census.json",
            "native_acceptance":False}

def write_evidence(root,name,value,initial=False):
    path=PurePosixPath(name)
    C.need(path.as_posix()==name and len(path.parts)==1 and not path.is_absolute()
           and name.endswith(".json") and not any(ord(c)<32 for c in name),"Exact evidence JSON basename")
    raw=C.encoded(value)
    C.need(len(raw)<=OUTPUT_FILE_CAP,"Finite evidence JSON before writing")
    total=0;count=0
    for existing in root.rglob("*"):
        st=existing.lstat()
        C.need(not stat.S_ISLNK(st.st_mode),"No evidence publication symlink")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"Ordinary evidence publication file")
        if existing!=root/name:total+=st.st_size;count+=1
    C.need(total+len(raw)<=OUTPUT_TOTAL_CAP and count<OUTPUT_FILE_COUNT,"Finite complete evidence before writing")
    expected=C.atomic(root/name,value,initial=initial)
    C.match(root/name,expected,OUTPUT_FILE_CAP)
    return expected

def diagnostic_summary(root,record,config):
    value={"schema":"p196.public-graph-probe.bounded-stdout.v1","status":record["status"],
           "snapshot":config["snapshot"],"execution":C.file_pin(root/"execution.json",OUTPUT_FILE_CAP),
           "measurement":None,"graph":None,"partition_models":{},"largest_individual_closure_by_count":None,
           "largest_individual_closure_by_bytes":None,"current_source_affected_modules":None,"diagnostics":{},
           "native_executed":False,"native_acceptance":False,"inherited_replay_credit":0,
           "private_restore":False,"original_Actions_endpoint_requests":0,"remote_ref_writes":False,
           "future_schedule_acceptance":None,"wall_seconds_prediction":None,
           "preserved_future_requirements":config["preserved_future_requirements"],
           "qualification":"Exact graph measurements only. All future compilation, fresh official replay and five audits remain required."}
    if record.get("measurement") is not None:
        path=root/"scheduling-measurement.json";C.match(path,record["measurement"],OUTPUT_FILE_CAP)
        measured=C.strict(path.read_bytes())
        value["measurement"]=record["measurement"];value["graph"]=measured["graph"]
        for key in ("baseline_four_plan","baseline_snapshot","baseline_input_inverse","current_shared_plan","shared_schedule_summary"):
            value[key]=measured[key]
        value["current_four_plan"]=measured["current_four_plan"]
        for count,row in measured["partition_models"].items():
            value["partition_models"][count]={"whole_plan":row["whole_plan"],
                "metrics":{k:v for k,v in row["metrics"].items() if k!="module_multiplicity"}}
        for key in ("largest_individual_closure_by_count","largest_individual_closure_by_bytes","current_source_affected_modules"):
            value[key]=measured[key]
    for name in ("probe-error.json","postcheck-error.json","owned-cases.json"):
        path=root/name
        if path.exists():
            identity=C.file_pin(path,OUTPUT_FILE_CAP)
            entry={"whole_identity":identity,"complete_details_in_stdout":identity["bytes"]<=196608}
            if entry["complete_details_in_stdout"]:entry["complete_value"]=C.strict(path.read_bytes())
            else:entry["qualification"]="Whole exact diagnostic exceeds the stdout sub-bound; complete bytes remain in the artifact."
            value["diagnostics"][name]=entry
    C.need(len(C.encoded(value))<=1048576,"Complete bounded stdout diagnostic")
    return value

class Runtime:
    def __init__(self,args):
        self.started=time.monotonic();self.sequence=0;self.before=None;self.rows=None
        self.repo=Path(args.repo).resolve();self.evidence=Path(args.evidence).resolve()
        self.temp=Path(os.environ["RUNNER_TEMP"]).resolve()
        self.provider={k:os.environ.get(k) for k in ("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_REF",
                       "GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_EVENT_NAME","GITHUB_JOB")}
        C.need(os.environ.get("GITHUB_ACTIONS")=="true"
               and self.provider["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
               and self.provider["GITHUB_REF"]=="refs/heads/organization/synthetic-migration-fixtures-01"
               and self.provider["GITHUB_EVENT_NAME"]=="push"
               and self.provider["GITHUB_JOB"]=="graph"
               and re.fullmatch("[0-9a-f]{40}",self.provider["GITHUB_SHA"] or "")
               and all(re.fullmatch("[1-9][0-9]*",self.provider[k] or "")
                       for k in ("GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT")),"Exact read-only public CI provider")
        workspace=Path(os.environ["GITHUB_WORKSPACE"]).resolve()
        C.need(self.repo.is_dir() and self.repo.is_relative_to(workspace) and self.repo!=workspace
               and not self.repo.is_symlink(),"Isolated public checkout")
        C.need(self.evidence.is_relative_to(self.temp) and not self.evidence.is_relative_to(workspace),
               "External owned graph evidence")
        self.evidence.mkdir(mode=0o700,parents=False,exist_ok=False)
        (self.evidence/"phases").mkdir(mode=0o700)
        self.owned=self.temp/"p196-public-graph-owned"
        self.owned.mkdir(mode=0o700,parents=False,exist_ok=False)
        for name in ("home","tmp"):(self.owned/name).mkdir(mode=0o700)
        self.env=C.clean_environment(self.owned/"home",self.owned/"tmp","/usr/local/bin:/usr/bin:/bin")
        C.enable_reaping()
        raw=(PACKAGE/"control_manifest.json").read_bytes()
        C.need(len(raw)<=65536 and hashlib.sha256(raw).hexdigest()==args.manifest_sha256,
               "Exact full control manifest")
        self.manifest=C.strict(raw)
        C.need(self.manifest["schema"]=="p196.public-graph-probe.controls.v1"
               and set(self.manifest["files"])=={"public_common.py","public_products.py","lean_source.py",
                   "repair_selection.json","probe_input.json","public_graph_probe.py","test_public_graph_probe.py",
                   "public_schedule.py"},
               "Exact eight-control domain")
        self.controls=self.control_rows()
        C.need(self.controls==self.manifest["files"],"All whole current controls")
        write_evidence(self.evidence,"controls-before.json",{"manifest":C.pin(raw),"files":self.controls},initial=True)
        self.config=C.strict((PACKAGE/"probe_input.json").read_bytes())
        C.need(self.config["schema"]=="p196.public-graph-probe.WidthFive-input.v1"
               and self.config["partition_counts"]==list(PARTITION_COUNTS)
               and self.config["expected_modules"]==7492
               and self.config["expected_lean_files"]==8182
               and self.config["expected_selected_files"]==8183
               and self.config["private_restore"] is False
               and self.config["native_execution"] is False
               and self.config["remote_ref_writes"] is False,"Exact read-only graph scope")
        self.selection=C.strict((PACKAGE/"repair_selection.json").read_bytes())
        C.need(C.pin((PACKAGE/"repair_selection.json").read_bytes())==self.config["repair_selection"],
               "Exact complete WidthFive and prior-consolidation selector")
        self.record={"schema":"p196.public-graph-probe.execution.v1","status":"FAILED_OR_INCOMPLETE",
                     "provider":self.provider,"snapshot":self.config["snapshot"],"started_at":C.now(),"phases":[],
                     "native_executed":False,"private_restore":False,"remote_ref_writes":False,
                     "original_Actions_endpoint_requests":0,"native_acceptance":False,
                     "future_schedule_acceptance":None,"inherited_replay_credit":0}
        write_evidence(self.evidence,"execution.json",self.record,initial=True)

    def control_rows(self):
        return {name:C.file_pin(PACKAGE/name,1048576) for name in self.manifest["files"]}

    def remaining(self):
        value=WHOLE_WALL_SECONDS-(time.monotonic()-self.started)
        C.need(value>0,"Complete probe wall budget")
        return value

    def command(self,argv,cwd,seconds,name,cap=16777216):
        self.sequence+=1;directory=self.evidence/"phases"/("%03d-%s"%(self.sequence,name))
        row=C.run(argv,cwd,self.env,directory,min(seconds,self.remaining()),
                  cpu=max(120,math.ceil(seconds)),address=8589934592,log_cap=cap)
        self.record["phases"].append({"name":name,"receipt":str(directory.relative_to(self.evidence))+"/receipt.json",
                                      "identity":C.file_pin(directory/"receipt.json",1048576),"status":row["status"]})
        write_evidence(self.evidence,"execution.json",self.record);C.successful(row)
        return (directory/"stdout.log").read_bytes()

    def git(self,*arguments):
        return self.command(["git","--no-replace-objects","-c","core.fsmonitor=false","-c","core.hooksPath=/dev/null",
                             "-C",str(self.repo),*arguments],self.owned,90,"git")

    def fixtures(self):
        self.command([sys.executable,"-I","-B",str(PACKAGE/"test_public_graph_probe.py"),
                      "--out",str(self.evidence/"owned-cases.json")],PACKAGE,120,"owned-cases")
        value=C.strict((self.evidence/"owned-cases.json").read_bytes())
        C.need(value["schema"]=="p196.public-graph-probe.owned-fixtures.v1" and value["status"]=="PASSED"
               and type(value["ran"]) is int and value["ran"]==value["expected"]==OWNED_CASE_COUNT
               and len(set(value["methods"]))==OWNED_CASE_COUNT
               and not value["failures"] and not value["errors"] and not value["skipped"],
               "All38 current owned cases before current-source analysis")

    def inventory(self):
        files={}
        for name,row in self.rows.items():
            path=self.repo/name
            C.need(not any(p.is_symlink() for p in path.parents if p.is_relative_to(self.repo)),
                   "No source symlink ancestor")
            value=C.file_pin(path,INPUT_FILE_CAP)
            C.need(value["git_blob"]==row["git_blob"] and value["bytes"]==row["bytes"],"Whole tracked public source")
            files[name]={"mode":row["mode"],"identity":value}
        actual=set()
        for path in (self.repo/"lean").rglob("*"):
            st=path.lstat();C.need(not stat.S_ISLNK(st.st_mode),"No Lean symlink")
            if stat.S_ISDIR(st.st_mode):continue
            C.need(stat.S_ISREG(st.st_mode),"No special Lean input")
            actual.add(path.relative_to(self.repo).as_posix())
        C.need(actual=={n for n in files if n.startswith("lean/")},"Exact materialized Lean leaf domain")
        return files

    def preflight(self):
        snapshot=self.config["snapshot"]
        for expression,key in (("HEAD^{commit}","commit"),("HEAD^{tree}","tree"),("HEAD:lean","lean_tree")):
            C.need(self.git("rev-parse",expression).decode().strip()==snapshot[key],"Exact current public source root")
        C.need(self.git("status","--porcelain=v1","-z","--untracked-files=all")==b"","Clean selected public checkout")
        self.rows=parse_tree(self.git("ls-tree","-r","-l","-z","--full-tree","HEAD","--","lean","tools/lean_source.py"))
        C.need(len(self.rows)==self.config["expected_selected_files"]
               and sum(n.startswith("lean/") for n in self.rows)==self.config["expected_lean_files"],
               "Complete8183 selected source leaves")
        self.before=self.inventory()
        C.need(self.before["tools/lean_source.py"]["identity"]==LIBRARY_PINS["lean_source.py"],
               "Literal maintained lexical library in current source")
        write_evidence(self.evidence,"inputs-before.json",{"snapshot":snapshot,"files":self.before},initial=True)

    def analyze(self):
        modules={name[5:-5].replace("/",".") for name in self.before
                 if name.startswith("lean/P196/") and name.endswith(".lean")}
        C.need(len(modules)==self.config["expected_modules"]
               and all(len(name)<=512 and C.MODULE.fullmatch(name) for name in modules),"Complete7492 current module domain")
        graph={};weights={}
        for module in sorted(modules):
            name="lean/"+module.replace(".","/")+".lean";raw=(self.repo/name).read_bytes()
            C.need(C.pin(raw)==self.before[name]["identity"],"Whole source while parsing imports")
            graph[module]=sorted(set(d for d in L.imports(raw.decode("utf-8"))
                                     if d=="P196" or d.startswith("P196.")))
            weights[module]=len(raw)
        before_graph,before_weights,changed,inverse=strict_source_baseline(
            self.selection,self.before,graph,weights,self.config["baseline_snapshot"],self.config["snapshot"],
            (self.repo/WIDTH_FIVE_PATH).read_bytes())
        C.need(hashlib.sha256(C.encoded(before_graph)).hexdigest()==self.config["baseline_graph_sha256"],
               "Exact baseline graph after only the selected edge inverse")
        original=P.plan(modules,before_graph,before_weights)
        C.need(C.pin(C.encoded(original))==self.config["baseline_four_plan"],
               "Complete 012e baseline four-plan reconstruction")
        write_evidence(self.evidence,"baseline-input-inverse.json",inverse,initial=True)
        write_evidence(self.evidence,"baseline-four-plan.json",original,initial=True)
        current=P.plan(modules,graph,weights)
        write_evidence(self.evidence,"current-four-plan.json",current,initial=True)
        shared=S.plan(modules,graph,weights)
        C.need(shared["literal_four_plan"]==C.pin(C.encoded(current))
               and shared["module_count"]==len(modules)
               and shared["scheduled_compilation_memberships"]==len(modules)
               and shared["duplicated_compilation_memberships"]==0,
               "Literal maintained shared planner and complete unique current cover")
        write_evidence(self.evidence,"current-shared-plan.json",shared,initial=True)
        shared_summary={k:shared[k] for k in ("module_count","graph_sha256","literal_four_plan","common_batches",
            "common_modules","exclusive_modules","scheduled_compilation_memberships",
            "duplicated_compilation_memberships","largest_common_new_modules","largest_downstream_new_modules",
            "native_acceptance","inherited_replay_credit","elapsed_success")}
        shared_summary["parts"]=[{"index":r["index"],"job":r["job"],"kind":r["kind"],
            "fresh_modules":len(r["targets"]),"new_source_bytes":r["new_source_bytes"],
            "predecessors":r["predecessors"],"closure":shared["proofs"][r["index"]]} for r in shared["parts"]]
        graph_record={"schema":"p196.public-graph-probe.complete-current-graph.v1",
                      "snapshot":self.config["snapshot"],"module_count":len(modules),"graph":graph,"weights":weights,
                      "graph_sha256":hashlib.sha256(C.encoded(graph)).hexdigest(),
                      "inputs":C.file_pin(self.evidence/"inputs-before.json",OUTPUT_FILE_CAP),
                      "planner":LIBRARY_PINS["public_products.py"],"lexical":LIBRARY_PINS["lean_source.py"],
                      "native_acceptance":False}
        write_evidence(self.evidence,"complete-current-graph.json",graph_record,initial=True)
        measured={}
        for count in PARTITION_COUNTS:
            value=balanced_plan(modules,graph,weights,count)
            if count==4:C.need(C.encoded(value)==C.encoded(current),"Literal planner four-way compatibility")
            name="partition-model-%02d.json"%count
            write_evidence(self.evidence,name,value,initial=True)
            measured[str(count)]={"whole_plan":C.file_pin(self.evidence/name,OUTPUT_FILE_CAP),
                                  "metrics":partition_metrics(value,modules,weights)}
        names,masks,depths,order,reverse=dependency_masks(modules,graph,weights)
        single=[{"module":n,"closed_modules":masks[n].bit_count(),
                 "closed_source_bytes":mask_weight(masks[n],names,weights),
                 "longest_dependency_levels":depths[n],"direct_dependents":len(reverse[n])} for n in names]
        write_evidence(self.evidence,"single-module-closures.json",{
            "schema":"p196.public-graph-probe.single-closure-measurements.v1","rows":single,
            "topological_order":order,"depth_histogram":dict(sorted(collections.Counter(depths.values()).items())),
            "qualification":"Source-byte and graph metrics only; no elapsed-time prediction or compilation acceptance.",
            "native_acceptance":False},initial=True)
        affected=changed_dependents(graph,changed)
        write_evidence(self.evidence,"changed-source-impact.json",{
            "schema":"p196.public-graph-probe.current-consolidation-impact.v1","selection":self.config["repair_selection"],
            "changed_modules":changed,"transitive_affected_modules":affected,"affected_count":len(affected),
            "inherited_compile_or_replay_credit":0,
            "qualification":"Every final selected module still requires official fresh same-object replay."},initial=True)
        result={"schema":"p196.public-graph-probe.scheduling-measurement.v1","status":"COMPLETE_GRAPH_MEASUREMENT_ONLY",
                "snapshot":self.config["snapshot"],"input_files":len(self.before),"module_count":len(modules),
                "graph":C.file_pin(self.evidence/"complete-current-graph.json",OUTPUT_FILE_CAP),
                "current_four_plan":C.file_pin(self.evidence/"current-four-plan.json",OUTPUT_FILE_CAP),
                "baseline_four_plan":C.file_pin(self.evidence/"baseline-four-plan.json",OUTPUT_FILE_CAP),
                "baseline_snapshot":self.config["baseline_snapshot"],
                "baseline_input_inverse":C.file_pin(self.evidence/"baseline-input-inverse.json",OUTPUT_FILE_CAP),
                "current_shared_plan":C.file_pin(self.evidence/"current-shared-plan.json",OUTPUT_FILE_CAP),
                "shared_schedule_summary":shared_summary,
                "partition_models":measured,
                "largest_individual_closure_by_count":max(single,key=lambda r:(r["closed_modules"],r["module"])),
                "largest_individual_closure_by_bytes":max(single,key=lambda r:(r["closed_source_bytes"],r["module"])),
                "single_module_census":C.file_pin(self.evidence/"single-module-closures.json",OUTPUT_FILE_CAP),
                "current_source_affected_modules":len(affected),
                "observed_original_timeout_seconds":18480,"original_partitions_1_2_3_last_children":"UNKNOWN",
                "finite_schedule_selected":None,"wall_seconds_prediction":None,
                "native_acceptance":False,"inherited_replay_credit":0,
                "preserved_future_requirements":self.config["preserved_future_requirements"],
                "qualification":"The finer plans are measurements, not activated compiler schedules. Any new partition/product interface requires separate review."}
        write_evidence(self.evidence,"scheduling-measurement.json",result,initial=True)
        self.record["measurement"]=C.file_pin(self.evidence/"scheduling-measurement.json",OUTPUT_FILE_CAP)

    def finish(self,error):
        if error is not None:
            write_evidence(self.evidence,"probe-error.json",{"type":type(error).__name__,"message":str(error),
                     "traceback":"".join(traceback.format_exception(type(error),error,error.__traceback__))},initial=True)
        try:
            if self.before is not None:
                after=self.inventory();C.need(after==self.before,"Complete original source bytes remain literal")
                write_evidence(self.evidence,"inputs-after.json",{"snapshot":self.config["snapshot"],"files":after},initial=True)
                C.need(self.git("status","--porcelain=v1","-z","--untracked-files=all")==b"","No tracked or untracked changes")
                for expression,key in (("HEAD^{commit}","commit"),("HEAD^{tree}","tree"),("HEAD:lean","lean_tree")):
                    C.need(self.git("rev-parse",expression).decode().strip()==self.config["snapshot"][key],
                           "Current source commit/root unchanged")
            after_controls=self.control_rows();C.need(after_controls==self.controls,"All controls remain literal")
            write_evidence(self.evidence,"controls-after.json",{"files":after_controls},initial=True)
            cleanup=C.cleanup_owned();self.record["cleanup"]=cleanup
            C.need(cleanup=={"killed":[],"remaining":{}},"Empty owned-process cleanup")
        except BaseException as failure:
            if error is None:error=failure
            write_evidence(self.evidence,"postcheck-error.json",{"type":type(failure).__name__,"message":str(failure),
                     "traceback":"".join(traceback.format_exception(type(failure),failure,failure.__traceback__))},initial=True)
        self.record["status"]="PASSED_READ_ONLY_GRAPH_MEASUREMENT" if error is None else "FAILED_OR_INCOMPLETE"
        self.record["finished_at"]=C.now();self.record["duration_seconds"]=round(time.monotonic()-self.started,6)
        self.record["source_unchanged"]=error is None and self.before is not None
        write_evidence(self.evidence,"execution.json",self.record)
        summary=None
        try:
            summary=diagnostic_summary(self.evidence,self.record,self.config)
            summary_pin=write_evidence(self.evidence,"stdout-summary.json",summary,initial=True)
            write_evidence(self.evidence,"evidence-census.json",evidence_census(self.evidence),initial=True)
        except BaseException as failure:
            self.record["status"]="FAILED_OR_INCOMPLETE";self.record["evidence_census_error"]=str(failure)
            write_evidence(self.evidence,"execution.json",self.record);error=error or failure
            summary={"schema":"p196.public-graph-probe.bounded-stdout.v1","status":"FAILED_OR_INCOMPLETE",
                     "error_type":type(failure).__name__,"error_message_identity":C.pin(str(failure).encode("utf-8")),
                     "error_message":str(failure) if len(str(failure).encode("utf-8"))<=65536 else None,
                     "execution":C.file_pin(self.evidence/"execution.json",OUTPUT_FILE_CAP),
                     "native_executed":False,"native_acceptance":False,"future_schedule_acceptance":None}
            summary_pin=None
        publication={"summary":summary,"summary_identity":summary_pin}
        C.need(len(C.encoded(publication))<=1049600,"Finite full stdout publication")
        print(C.encoded(publication).decode("ascii"),end="")
        return 0 if error is None else 1

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--repo",required=True);parser.add_argument("--evidence",required=True)
    parser.add_argument("--manifest-sha256",required=True)
    args=parser.parse_args();runtime=None;error=None
    def deadline(signum,frame):raise TimeoutError("Whole read-only graph probe wall limit")
    signal.signal(signal.SIGALRM,deadline);signal.alarm(WHOLE_WALL_SECONDS)
    C.limits(cpu=WHOLE_WALL_SECONDS,address=8589934592)()
    try:
        runtime=Runtime(args);runtime.fixtures();runtime.preflight();runtime.analyze()
    except BaseException as failure:
        error=failure
        if runtime is None:traceback.print_exc()
    if runtime is None:return 1
    code=runtime.finish(error);signal.alarm(0);return code

if __name__=="__main__":
    raise SystemExit(main())
