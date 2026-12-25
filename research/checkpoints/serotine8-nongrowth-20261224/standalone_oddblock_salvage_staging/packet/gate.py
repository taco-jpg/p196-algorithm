#!/usr/bin/env python3
"""Original2/3 salvage: reuse both strict/replayed objects; one fresh full imported audit."""
import argparse,hashlib,importlib.util,io,json,os,re,sys,tarfile
from pathlib import Path,PurePosixPath
sys.dont_write_bytecode=True
def require(ok,why):
    if not ok: raise ValueError(why)
def identity(raw):
    return {"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
def digest(path):
    with Path(path).open("rb") as f: return hashlib.file_digest(f,"sha256").hexdigest()
def exact(path,pin):
    path=Path(path).absolute()
    require(path.is_file() and not any(x.is_symlink() for x in [path,*path.parents]),"Ordinary input required")
    raw=path.read_bytes()
    require(identity(raw)=={k:pin[k] for k in ("sha256","bytes")},"Input identity: "+str(path))
    if "git_blob" in pin: require(blob(raw)==pin["git_blob"],"Git blob identity")
    return raw
def save(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    temp=path.with_name(path.name+".tmp")
    temp.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n")
    temp.replace(path)
def install(path,raw):
    require(not path.exists() and not path.is_symlink(),"Fresh destination required")
    path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(raw)
def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec);sys.modules[name]=mod
    spec.loader.exec_module(mod);return mod

def unpack(path,pin,inventory,dest):
    raw=exact(path,pin);expected={r["path"]:r for r in inventory};seen=set();total=0
    require(len(expected)==len(inventory),"Duplicate inventory")
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:gz") as archive:
        for entry in archive:
            name=entry.name;rel=PurePosixPath(name)
            require(entry.isfile() and not rel.is_absolute() and ".." not in rel.parts and str(rel)==name,"Unsafe archive entry")
            require(name in expected and name not in seen,"Unexpected archive member")
            total+=entry.size;require(total<256*1024**2,"Extraction limit")
            data=archive.extractfile(entry).read()
            require(identity(data)=={k:expected[name][k] for k in ("sha256","bytes")},"Archive member identity")
            install(dest/rel,data);seen.add(name)
    require(seen==set(expected),"Incomplete archive")
    return {"sha256":pin["sha256"],"members":len(seen),"bytes":total}
def select_three_type_audit(raw):
    witness_import=b"import P196.Direct196Nongrowth.Original1110OddBlockWitness\n"
    witness_start=b"\nexample :\n    Canonical 910101010101010101010109"
    witness_print=b"#print axioms Direct196Nongrowth.original1110_central22_nonimage_witness\n"
    require(raw.count(witness_import)==1 and raw.count(witness_start)==1 and raw.count(witness_print)==1,
            "Exact original witness audit components")
    require(raw.endswith(witness_print),"Original witness is the final audit example")
    # The complete first three example bodies remain byte-for-byte original.
    # Original descriptive comments and the final harmless open command remain.
    return raw[:raw.index(witness_start)].replace(witness_import,b"",1)

def validate_partial(c,manifest,dest,h):
    reuse=c["partial_target_reuse"]
    require(manifest["status"]=="PARTIAL_STRICT_COMPILE_OFFICIAL_REPLAY_PASS_EXPANDED_AUDIT_PENDING","Partial evidence is not prior cohort acceptance")
    require(manifest["module_count"]==2 and manifest["pending_endpoint_count"]==3 and manifest["expanded_audit_passed"] is False and manifest["cohort_accepted"] is False,"Original partial scope")
    for k in ("original_run","original_job","original_artifact_id","original_source_commit","original_artifact_sha256","original_control_sha256"):
        require(manifest[k]==reuse[k],"Original partial provenance: "+k)
    original_control=json.loads((dest/"original_receipts/evidence/control.json").read_text())
    require(digest(dest/"original_receipts/evidence/control.json")==reuse["original_control_sha256"],"Original partial controller")
    for k in ("toolchain","checker_commit","runtime","runtime_hydration","limits"):
        require(original_control[k]==c[k],"Original partial runtime and resource identity")
    require(original_control["audit"]["sha256"]==c["original_full_audit"]["sha256"]==manifest["full_unchanged_audit_sha256"],"Preserve original four-type audit provenance")
    original_audit=exact(dest/"ImportedExpandedAudit.lean",c["original_full_audit"])
    require(identity(select_three_type_audit(original_audit))=={k:c["audit"][k] for k in ("sha256","bytes")},
            "Selected full three types are the exact original subset")
    original_result=json.loads((dest/"original_receipts/evidence/result.json").read_text())
    require(original_result["status"]=="FAILED_NO_COHORT_ACCEPTANCE" and original_result["native_processes"]==5,"Preserve original timeout outcome")
    require(len(original_result["completed"])==2 and len(original_result["records"])==4,"Original partial records")
    require(original_result["old_compiles"]==original_result["old_replays"]==0,"Original dependency credit")
    rows=manifest["bindings"];require(len(rows)==2,"Exactly two reused targets")
    completed=[];records=[]
    for index,(row,target) in enumerate(zip(rows,c["targets"][:2])):
        require(row["module"]==target["module"]==original_result["completed"][index]["module"],"Reused module order")
        require(row["endpoints"]==target["endpoints"] and row["imports"]==target["imports"],"Reused intended endpoints and imports")
        require(row["source_sha256"]==target["sha256"] and row["source_bytes"]==target["bytes"],"Reused source identity")
        require(row["object_sha256"]==original_result["completed"][index]["object_sha256"],"Original completed object binding")
        require(row["status"]=="STRICT_COMPILE_OFFICIAL_REPLAY_PASS_EXPANDED_AUDIT_PENDING" and row["trace_path"] is None,"Partial status and absent trace")
        exact(dest/row["source_path"],{"sha256":row["source_sha256"],"bytes":row["source_bytes"]})
        exact(dest/row["object_path"],{"sha256":row["object_sha256"],"bytes":row["object_bytes"]})
        for name in ("compile","replay"):
            stage=row["stages"][name]
            raw=exact(dest/stage["receipt_path"],stage);record=json.loads(raw)
            log=(dest/stage["log_path"]).read_bytes()
            require(identity(log)["sha256"]==stage["log_sha256"]==record["log_sha256"],"Original raw log identity")
            require(record["stage"]==name and record["status"]=="PASS" and record["exit_code"]==0,"Original successful stage only")
            require(record["source_sha256"]==row["source_sha256"] and record["object_sha256"]==row["object_sha256"] and record["object_bytes"]==row["object_bytes"],"Original stage source/object binding")
            require(record["audit_source_sha256"]==c["original_full_audit"]["sha256"] and record["limits"]==h.LIMITS and record["LEAN_NUM_THREADS"]=="1","Original strict stage controls")
            require(record["dependency_reuse_sha256"]==digest(dest/"original_receipts/evidence/dependency-reuse.json"),"Original dependencies receipt")
            command=record["command"]
            if name=="compile":
                require(command[0]=="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean" and command[1:4]==["-DwarningAsError=true","-j1","-o"] and len(command)==6,"Original strict compiler invocation")
                h.parse_axioms(log.decode(),row["endpoints"])
            else:
                require(command==["/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker","-v",row["module"]],"Original official checker invocation")
                require(record["input_object_sha256"]==row["object_sha256"],"Original same-object official replay")
            require({"module":row["module"],**record}==original_result["records"][2*index+(name=="replay")],"Original result record identity")
            records.append({"module":row["module"],**record})
        completed.append({"module":row["module"],"source_sha256":row["source_sha256"],"object_sha256":row["object_sha256"],"object_bytes":row["object_bytes"],"endpoints":row["endpoints"],"execution_origin":"REUSED_ORIGINAL_STRICT_COMPILE_AND_OFFICIAL_REPLAY","original_source_commit":reuse["original_source_commit"],"original_run":reuse["original_run"],"status":"ORIGINAL_STRICT_REPLAY_PASS_EXPANDED_AUDIT_PENDING"})
    return completed,records

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for flag in ("packet","original32-archive","output"):p.add_argument("--"+flag,type=Path,required=True)
    p.add_argument("--expected-control",required=True)
    p.add_argument("--runtime-root",type=Path,default=Path("/workspace/scratch/ffba608bf883/native_runtime"))
    mode=p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--prepare-only",action="store_true");mode.add_argument("--execute",action="store_true")
    a=p.parse_args();packet=a.packet.absolute();control_path=packet/"control.json"
    require(not control_path.is_symlink(),"Control symlink")
    require(digest(control_path)==a.expected_control,"Control hash")
    c=json.loads(control_path.read_text())
    require(c["schema"]=="p196-oddblock-two-product-salvage-standalone-gate-v1","Control schema")
    require(c["new_module_count"]==len(c["targets"])==2 and c["new_endpoint_count"]==3,"Scope2/3")
    require(c["fresh_module_count"]==0 and c["partial_reused_module_count"]==2 and c["planned_native_processes"]==1 and c["fresh_compiles"]==0 and c["fresh_replays"]==0,"Exactly one audit; no fresh compile or replay")
    require([t["execution_mode"] for t in c["targets"]]==["REUSE_ORIGINAL_PARTIAL","REUSE_ORIGINAL_PARTIAL"],"Fixed original partial reuse order")
    require(c["old_compilations_allowed"] is False and c["old_replays_allowed"] is False,"No old native work")
    require(not any(x.is_symlink() for x in packet.rglob("*")),"No packet symlinks")
    actual={x.relative_to(packet).as_posix() for x in packet.rglob("*") if x.is_file()}
    require(actual==set(c["packet_files"])|{"control.json"},"Exact packet members")
    snapshots={str(control_path):a.expected_control}
    for path,pin in c["packet_files"].items():snapshots[str(packet/path)]=identity(exact(packet/path,pin))["sha256"]
    require(digest(__file__)==c["packet_files"]["gate.py"]["sha256"],"Driver identity")
    h=load("p196_oddblock_salvage_accepted_helper",packet/"helpers/successor_gate.py")
    policy=load("p196_oddblock_salvage_source_policy",packet/"helpers/lean_source.py")
    require(h.MEMORY==8*1024**3 and h.SECONDS==1200 and h.ALLOWED=={"propext","Classical.choice","Quot.sound"},"Unchanged resources/axioms")
    dm=json.loads((packet/"dependency_manifest.json").read_text())
    rows=dm["module_bindings"];old={r["module"]:r for r in rows}
    require(len(old)==len(rows)==c["original_module_count"]==86,"Original pool86")
    require(dm["old_compilations_allowed"] is False and dm["old_replays_allowed"] is False,"Immutable original pool")
    available=set(old);all_endpoints=[]
    for target in c["targets"]:
        require(target["module"] not in available,"Duplicate target")
        h.validate_source(exact(packet/target["source_path"],target),policy,target["imports"])
        require(all(x in available or x in ("Std","Init") for x in target["imports"]),"Import closure/topological order")
        available.add(target["module"]);all_endpoints.extend(target["endpoints"])
    audit_bytes=exact(packet/c["audit"]["path"],c["audit"])
    original_audit_bytes=exact(packet/c["original_full_audit"]["path"],c["original_full_audit"])
    require(select_three_type_audit(original_audit_bytes)==audit_bytes,"Only original witness import/example/print removed")
    h.validate_source(audit_bytes,policy,[t["module"] for t in c["targets"]])
    require(len(all_endpoints)==len(set(all_endpoints))==3,"Exactly three distinct endpoints")
    clean=policy.strip(audit_bytes.decode())
    require(re.findall(r"(?m)^#print axioms ([A-Za-z0-9_.]+)\s*$",clean)==all_endpoints==c["audit"]["endpoints"],"Exact audit endpoint list")
    require(len(re.findall(r"(?m)^example\b",clean))==3,"Three unchanged expanded intended-type applications")
    out=a.output.absolute()
    require(not out.exists() and not any(p.is_symlink() for p in [out,*out.parents]),"Fresh ordinary output")
    out.mkdir(parents=True);restores=[]
    for arch in c["original_archives"]:
        manifest=json.loads((packet/arch["manifest_path"]).read_text())
        archive=a.original32_archive if arch["kind"]=="accepted32" else packet/arch["archive_path"]
        dest=out/arch["destination"]
        restores.append(unpack(archive,arch["pin"],manifest["archive_members"],dest))
        snapshots[str(archive.absolute())]=arch["pin"]["sha256"]
        for member in manifest["archive_members"]:
            snapshots[str(dest/member["path"])]=member["sha256"]
    pr=c["partial_target_reuse"]
    partial_manifest=json.loads((packet/pr["manifest_path"]).read_text())
    partial_root=out/"partial_reuse"
    partial_restore=unpack(packet/pr["archive_path"],pr["pin"],partial_manifest["archive_members"],partial_root)
    snapshots[str((packet/pr["archive_path"]).absolute())]=pr["pin"]["sha256"]
    for member in partial_manifest["archive_members"]:
        snapshots[str(partial_root/member["path"])]=member["sha256"]
    partial_completed,partial_records=validate_partial(c,partial_manifest,partial_root,h)
    source_object_count=0
    for module,row in old.items():
        for kind in ("source","object"):
            raw=exact(out/row[kind+"_path"],{"sha256":row[kind+"_sha256"],"bytes":row[kind+"_bytes"]})
            snapshots[str(out/row[kind+"_path"])]=row[kind+"_sha256"];source_object_count+=1
            if kind=="source":
                require(policy.imports(raw.decode())==row["imports"]+row["external_imports"] or
                        policy.imports(raw.decode())==row["all_imports"],"Original import identity")
                require(all(x in old or x in ("Std","Init","Lean") for x in policy.imports(raw.decode())),"Original closure: "+module)
        if row.get("trace_path"):
            trace=exact(out/row["trace_path"],{"sha256":row["trace_sha256"],"bytes":row["trace_bytes"]})
            obj=(out/row["object_path"]).read_bytes()
            key=hashlib.sha256(c["toolchain"].strip().encode()+obj+trace).hexdigest()
            require(key==row["computed_original_object_trace_key"],"Original object/trace key")
            if row.get("original_official_accepted_key"):
                require(key==row["original_official_accepted_key"],"Original accepted-key identity")
    require(source_object_count==172,"All86 source/object pairs")
    work=out/"work/new_sources";lib=out/"work/new_lib";work.mkdir(parents=True);lib.mkdir()
    # Lean resolves a shared top-level namespace through one object root.
    # Copy exact accepted objects; never rebuild or manufacture Lake metadata.
    for module,row in old.items():
        path=lib/(module.replace(".","/")+".olean")
        install(path,(out/row["object_path"]).read_bytes())
        require(digest(path)==row["object_sha256"],"Unified original object identity")
        snapshots[str(path)]=row["object_sha256"]
    for row in partial_manifest["bindings"]:
        path=lib/(row["module"].replace(".","/")+".olean")
        install(path,(partial_root/row["object_path"]).read_bytes())
        require(digest(path)==row["object_sha256"],"Original partial object copied byte-exact")
        snapshots[str(path)]=row["object_sha256"]
    for target in c["targets"]:
        path=work/(target["module"].replace(".","/")+".lean")
        install(path,(packet/target["source_path"]).read_bytes());snapshots[str(path)]=target["sha256"]
    audit=out/"ImportedExpandedAudit.lean";install(audit,audit_bytes);snapshots[str(audit)]=c["audit"]["sha256"]
    reuse={"schema":"oddblock-original-object-reuse-v1","module_count":86,
           "source_object_count":172,"old_dependency_compiler_invocations":0,"old_dependency_replays":0,
           "archives":restores,"original_credit_retained":True,
           "dependency_manifest_sha256":digest(packet/"dependency_manifest.json"),
           "source_object_pairs":rows,"new_module_count":2,"new_endpoint_count":3,
           "partial_target_reuse":pr,"partial_module_count":2,"fresh_module_count":0,
           "original_partial_restore":partial_restore,"original_partial_records":partial_records,
           "original_partial_status":"SELECTED_FULL_THREE_TYPE_AUDIT_PENDING","partial_replays_repeated":False}
    save(out/"evidence/dependency-reuse.json",reuse)
    snapshots[str(out/"evidence/dependency-reuse.json")]=digest(out/"evidence/dependency-reuse.json")
    install(out/"evidence/control.json",control_path.read_bytes())
    install(out/"evidence/dependency_manifest.json",(packet/"dependency_manifest.json").read_bytes())
    snapshots[str(out/"evidence/control.json")]=a.expected_control
    snapshots[str(out/"evidence/dependency_manifest.json")]=digest(packet/"dependency_manifest.json")
    selection={"schema":"original-oddblock-three-type-subset-v1",
        "original_full_audit_sha256":c["original_full_audit"]["sha256"],
        "selected_audit_sha256":c["audit"]["sha256"],"retained_endpoints":all_endpoints,
        "retained_complete_types_byte_unchanged":True,
        "excluded_witness_module":"P196.Direct196Nongrowth.Original1110OddBlockWitness",
        "original_full_four_cohort_accepted":False}
    save(out/"evidence/audit-selection.json",selection)
    snapshots[str(out/"evidence/audit-selection.json")]=digest(out/"evidence/audit-selection.json")
    h.check_snapshots(snapshots)
    prepared={"status":"PREPARED_ONLY_NO_NATIVE","original_module_count":86,"source_object_count":172,
              "new_module_count":2,"new_endpoint_count":3,"snapshot_file_count":len(snapshots),
              "native_processes":0,"old_compiles":0,"old_replays":0,"control_sha256":a.expected_control,
              "partial_reused_module_count":2,"fresh_module_count":0,"planned_native_processes":1,
              "fresh_compiles":0,"fresh_replays":0}
    save(out/"evidence/preparation.json",prepared)
    if a.prepare_only:
        print(json.dumps(prepared));return
    records=[];completed=list(partial_completed);result_path=out/"evidence/result.json"
    try:
        require(c["root_review"]["approved"] is True,"Root review must approve this exact packet before native launch")
        require(os.environ.get("GITHUB_ACTIONS")=="true","This packet is prepared for isolated hosted execution only")
        rt=a.runtime_root.absolute()
        runtime=argparse.Namespace(compiler=rt/"runtime/toolchain/bin/lean",
            checker=rt/"runtime/checker/.lake/build/bin/lean4checker",
            runtime_receipt=rt/"export_evidence/export_receipt.json")
        h.validate_runtime(runtime,c)
        for path in [runtime.compiler,runtime.checker,runtime.runtime_receipt,
                     runtime.runtime_receipt.parent/"runtime_manifest.json"]:
            snapshots[str(path)]=digest(path)
        cpus=sorted(os.sched_getaffinity(0));require(bool(cpus),"No eligible CPU")
        os.sched_setaffinity(0,{cpus[0]});require(len(os.sched_getaffinity(0))==1,"One CPU required")
        env=os.environ.copy();env["LEAN_NUM_THREADS"]="1"
        env["PATH"]=str(runtime.compiler.parent)+os.pathsep+env.get("PATH","")
        env["LEAN_PATH"]=str(lib)
        require(lib.is_dir(),"Unified exact original and new object root")
        compiler=str(runtime.compiler);checker=str(runtime.checker)
        target=c["targets"][-1];module=target["module"]
        source=work/(module.replace(".","/")+".lean")
        obj=lib/(module.replace(".","/")+".olean")
        require(digest(source)==target["sha256"] and digest(obj)==completed[-1]["object_sha256"],
                "Audit anchor is the unchanged original product")
        save(out/"evidence/progress.json",{"status":"ORIGINAL_TWO_PRODUCTS_REUSED_FULL_THREE_TYPE_AUDIT_PENDING",
             "completed":completed,"records":[],"native_processes":0,"fresh_compiles":0,"fresh_replays":0,
             "old_compiles":0,"old_replays":0})
        stage_out=out/"cohort_audit";save(stage_out/"evidence/dependency-reuse.json",reuse)
        snapshots[str(stage_out/"evidence/dependency-reuse.json")]=digest(stage_out/"evidence/dependency-reuse.json")
        args=argparse.Namespace(output=stage_out)
        audit_record=h.run_stage("audit",[compiler,"-DwarningAsError=true","-j1",str(audit)],
              work,args,env,source,obj,audit,snapshots)
        records.append(audit_record)
        axioms=h.parse_axioms((stage_out/"evidence/audit.log").read_text(),all_endpoints)
        require(h.NATIVE_PROCESSES==1,"Exactly one fresh full three-type imported audit; original products not recompiled or replayed")
        h.check_snapshots(snapshots);h.validate_runtime(runtime,c)
        for row in completed:row["status"]="STRICT_COMPILE_SAME_OBJECT_REPLAY_EXPANDED_IMPORTED_AUDIT_PASS"
        result={"status":"TWO_SOURCE_THREE_ENDPOINT_ORIGINAL_PRODUCTS_IMPORTED_AUDIT_PASS",
                "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
                "run_attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),"control_sha256":a.expected_control,
                "toolchain":c["toolchain"],"checker_commit":c["checker_commit"],
                "runtime":c["runtime"],"original_module_count":86,"old_compiles":0,"old_replays":0,
                "new_module_count":2,"new_endpoint_count":3,"native_processes":h.NATIVE_PROCESSES,
                "fresh_module_count":0,"fresh_compiles":0,"fresh_replays":0,"fresh_audits":1,
                "partial_reused_module_count":2,"original_partial_records":partial_records,
                "partial_target_reuse":pr,"partial_replays_repeated":False,"partial_bytes_unchanged":True,
                "cpu_affinity":sorted(os.sched_getaffinity(0)),"limits":h.LIMITS,
                "targets":completed,"audit_source_sha256":digest(audit),"axioms":axioms,
                "records":records,"snapshot_file_count":len(snapshots),
                "all_original_bytes_unchanged":True,"all_reused_object_bytes_unchanged_after_audit":True,
                "original_full_audit_sha256":c["original_full_audit"]["sha256"],
                "audit_selection_sha256":digest(out/"evidence/audit-selection.json"),
                "original_full_four_cohort_accepted":False,
                "excluded_witness_module":"P196.Direct196Nongrowth.Original1110OddBlockWitness",
                "canonical_verifier_or_policy_changes":False}
        save(out/"evidence/snapshots.json",snapshots);save(result_path,result)
        print(json.dumps({"status":result["status"],"modules":2,"endpoints":3,"native_processes":h.NATIVE_PROCESSES}))
    except Exception as error:
        save(out/"evidence/snapshots.json",snapshots)
        save(result_path,{"status":"FAILED_NO_COHORT_ACCEPTANCE","error":repr(error),
             "control_sha256":a.expected_control,"completed":completed,"records":records,
             "native_processes":h.NATIVE_PROCESSES,"fresh_compiles":0,"fresh_replays":0,"old_compiles":0,"old_replays":0,
             "original_partial_records":partial_records,"partial_target_reuse":pr,"partial_replays_repeated":False})
        raise
if __name__=="__main__":main()

