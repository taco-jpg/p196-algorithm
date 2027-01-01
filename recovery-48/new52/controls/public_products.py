#!/usr/bin/env python3
"""Only same-run public generated objects; no protected cache or proof ledger."""
from pathlib import Path,PurePosixPath
import hashlib
import importlib.util
import json
import os
import shutil
import stat
COMMON_PIN={"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"}
def common():
    path=Path(__file__).with_name("public_common.py");raw=path.read_bytes()
    got={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if got!=COMMON_PIN:raise ValueError("Exact public utility source")
    spec=importlib.util.spec_from_file_location("public_common",path);mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod);return mod
C=common()
def plan(modules,graph,weights):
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
    targets=[[] for _ in range(4)];totals=[0]*4
    for name in sorted(modules,key=lambda n:(-weights[n],n)):
        index=min(range(4),key=lambda i:(totals[i],i))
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
    return {"schema":"p196.public-full.four-compilation-closures.v1","module_count":len(modules),
            "graph_sha256":hashlib.sha256(C.encoded(graph)).hexdigest(),"partitions":parts,
            "native_acceptance":False,"inherited_replay_credit":0}
def output_module(name,modules):
    path=PurePosixPath(name)
    C.need(path.as_posix()==name and not path.is_absolute() and all(p not in ("",".","..") for p in path.parts),"Safe generated path")
    suffixes={"lib/lean/":(".olean.hash",".ilean.hash",".olean",".ilean",".trace"),
              "ir/":(".c.hash",".bc.hash",".c",".bc")}
    for prefix,extensions in suffixes.items():
        if name.startswith(prefix):
            for extension in extensions:
                if name.endswith(extension):
                    module=name[len(prefix):-len(extension)].replace("/",".")
                    C.need(module in modules,"Generated output outside exact closure")
                    return module
    raise ValueError("No control, executable, replay ledger or unknown artifact")
def census(directory,modules,caps):
    directory=Path(directory);C.need(directory.is_dir() and not directory.is_symlink(),"Ordinary generated root")
    result={};total=0
    for path in sorted(directory.rglob("*")):
        st=path.lstat();C.need(not stat.S_ISLNK(st.st_mode),"No generated symlink")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"No special generated object")
        relative=path.relative_to(directory).as_posix();output_module(relative,modules)
        identity=C.file_pin(path,caps["max_file_bytes"]);total+=identity["bytes"]
        C.need(total<=caps["max_total_bytes"] and len(result)<caps["max_files"],"Finite generated census")
        result[relative]={"mode":"100644","identity":identity}
    for module in modules:
        prefix="lib/lean/"+module.replace(".","/")
        C.need(prefix+".olean" in result and prefix+".trace" in result,"Every module object and trace")
    return result
def emit(build,destination,selection,index,source,runtime_key,provider,phase,caps):
    C.successful(phase);C.need(type(index) is int and 0<=index<4,"Exact public partition")
    part=selection["partitions"][index];rows=census(build,set(part["closure"]),caps)
    destination=Path(destination);destination.mkdir(mode=0o700,parents=False,exist_ok=False)
    payload=destination/"payload";payload.mkdir(mode=0o700)
    for name,row in rows.items():
        target=payload/name;target.parent.mkdir(parents=True,exist_ok=True)
        try:os.link(Path(build)/name,target)
        except OSError:shutil.copyfile(Path(build)/name,target)
        C.match(target,row["identity"],caps["max_file_bytes"])
    manifest={"schema":"p196.public-full.same-run-generated-objects.v1",
              "status":"COMPLETE_CURRENT_PUBLIC_COMPILE_PARTITION","partition":index,
              "selection":C.pin(C.encoded(selection)),"source":source,"runtime_key":runtime_key,
              "provider":provider,"targets":part["targets"],"closure":part["closure"],
              "files":rows,"file_count":len(rows),"total_bytes":sum(r["identity"]["bytes"] for r in rows.values()),
              "compile_command":phase,"kernel_replay_acceptance":False,"private_cache":False,"inherited_replay_keys":0}
    C.atomic(destination/"manifest.json",manifest,initial=True)
    C.need(census(payload,set(part["closure"]),caps)==rows,"Complete public readback")
    return manifest
def merge(products,destination,selection,source,runtime_key,provider,caps,evidence):
    products=Path(products);destination=Path(destination);evidence=Path(evidence)
    C.need(not destination.exists() and not destination.is_symlink(),"Fresh public build destination")
    C.need(set(p.name for p in products.iterdir())=={"0","1","2","3"},"Exactly four public handoffs")
    destination.mkdir(mode=0o700,parents=True);received=[];combined={};owners={}
    for index in range(4):
        directory=products/str(index)
        C.need(directory.is_dir() and not directory.is_symlink() and set(p.name for p in directory.iterdir())=={"manifest.json","payload"},"Exact artifact layout")
        raw=(directory/"manifest.json").read_bytes();C.need(len(raw)<=16777216,"Finite manifest")
        value=C.strict(raw);part=selection["partitions"][index]
        C.need(value.get("schema")=="p196.public-full.same-run-generated-objects.v1"
               and value.get("status")=="COMPLETE_CURRENT_PUBLIC_COMPILE_PARTITION"
               and type(value.get("partition")) is int and value["partition"]==index
               and value.get("selection")==C.pin(C.encoded(selection)) and value.get("source")==source
               and value.get("runtime_key")==runtime_key and value.get("targets")==part["targets"]
               and value.get("closure")==part["closure"],"Exact current public selection")
        for key in ("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_WORKFLOW"):
            C.need(value["provider"].get(key)==provider.get(key),"No prior-run object transfer")
        C.need(value["provider"].get("GITHUB_JOB")=="compile"+str(index),"Exact producer job")
        C.need(value.get("kernel_replay_acceptance") is False and value.get("private_cache") is False
               and type(value.get("inherited_replay_keys")) is int and value["inherited_replay_keys"]==0,"No inherited replay credit")
        C.successful(value["compile_command"])
        C.need(value["compile_command"]["argv"]==["lake","build",*part["targets"]],"Exact public build command")
        observed=census(directory/"payload",set(part["closure"]),caps)
        C.need(observed==value["files"] and type(value.get("file_count")) is int and value["file_count"]==len(observed)
               and type(value.get("total_bytes")) is int and value["total_bytes"]==sum(x["identity"]["bytes"] for x in observed.values()),"Complete downloaded public bytes")
        with (evidence/("public-part-%d-manifest.json"%index)).open("xb") as stream:
            stream.write(raw);stream.flush();os.fsync(stream.fileno())
        for name,row in observed.items():
            target=destination/name;original=directory/"payload"/name
            if name in combined:
                C.need(combined[name]==row,"Independent duplicate outputs differ")
                C.match(target,row["identity"],caps["max_file_bytes"])
                original.unlink()
            else:
                target.parent.mkdir(parents=True,exist_ok=True);os.replace(original,target);os.chmod(target,0o644)
                C.match(target,row["identity"],caps["max_file_bytes"]);combined[name]=row
            owners.setdefault(name,[]).append(index)
        received.append({"partition":index,"manifest":C.pin(raw),"file_count":len(observed),"total_bytes":value["total_bytes"],"same_run":True})
    expected=set().union(*(set(p["closure"]) for p in selection["partitions"]))
    C.need(census(destination,expected,caps)==combined,"Complete byte-identical union")
    return {"schema":"p196.public-full.same-run-public-object-union.v1","parts":received,
            "files":combined,"original_part_owners":owners,"modules":sorted(expected),
            "inverse":"Each preserved source manifest and owner list reconstructs every producer byte/path identity; original same-run artifacts remain immutable.",
            "native_replay_credit":0,"protected_cache_selected":False,"Root_acceptance":None}

def preserve_partial(build,destination,selection,index,source,runtime_key,provider,caps):
    """Preserve interrupted public outputs as data only; merge never admits this schema."""
    build=Path(build);destination=Path(destination)
    C.need(build.is_dir() and not build.is_symlink() and type(index) is int and 0<=index<4,
           "Owned partial public build")
    destination.mkdir(mode=0o700,parents=False,exist_ok=False)
    payload=destination/"payload";payload.mkdir(mode=0o700)
    rows={};total=0
    for original in sorted(build.rglob("*")):
        st=original.lstat();C.need(not stat.S_ISLNK(st.st_mode),"No partial-output symlinks")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"Ordinary partial output only")
        name=original.relative_to(build).as_posix();path=PurePosixPath(name)
        C.need(path.as_posix()==name and not path.is_absolute() and all(p not in ("",".","..") for p in path.parts),
               "Exact partial path")
        identity=C.file_pin(original,caps["max_file_bytes"]);total+=identity["bytes"]
        C.need(total<=caps["max_total_bytes"] and len(rows)<caps["max_files"],"Partial preservation bound")
        target=payload/name;target.parent.mkdir(parents=True,exist_ok=True)
        try:os.link(original,target)
        except OSError:shutil.copyfile(original,target)
        C.match(target,identity,caps["max_file_bytes"])
        rows[name]={"mode":"100644","identity":identity}
    result={"schema":"p196.public-full.unaccepted-partial-public-objects.v1",
            "status":"PARTIAL_DATA_ONLY_NO_NATIVE_ACCEPTANCE","partition":index,
            "selection":C.pin(C.encoded(selection)),"source":source,"runtime_key":runtime_key,
            "provider":provider,"files":rows,"file_count":len(rows),"total_bytes":total,
            "kernel_replay_acceptance":False,"private_cache":False,"inherited_replay_keys":0,
            "future_use_requires_separate_complete_source_review":True}
    C.atomic(destination/"manifest.json",result,initial=True)
    return result
