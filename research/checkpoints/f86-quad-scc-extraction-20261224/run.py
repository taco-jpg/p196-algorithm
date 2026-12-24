#!/usr/bin/env python3
"""Exact artifact intake and retained-adjacency certificate extraction."""
import base64, hashlib, json, os, resource, shutil, stat, subprocess, sys, time, traceback
from pathlib import Path, PurePosixPath
ROOT = Path(__file__).resolve().parent
SOURCE = Path("research/checkpoints/f86-full684-quad-graph-20261224")
def require(q, message):
    if not q: raise ValueError(message)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def checked(root, name, digest=None, size=None):
    rel = PurePosixPath(name)
    require(rel.parts and not rel.is_absolute() and ".." not in rel.parts, "unsafe path")
    p = root.joinpath(*rel.parts)
    require(p.resolve().is_relative_to(root.resolve()) and not p.is_symlink(), "path escaped")
    require(stat.S_ISREG(p.stat().st_mode), "not a regular file")
    raw = p.read_bytes()
    require(digest is None or sha(raw) == digest, "SHA mismatch " + str(p))
    require(size is None or len(raw) == size, "size mismatch " + str(p))
    return raw
def write(path, obj):
    require(not path.exists(), "existing receipt")
    raw = (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode()
    with path.open("xb") as f:
        f.write(raw); f.flush(); os.fsync(f.fileno())
    return {"path": path.name, "bytes": len(raw), "sha256": sha(raw)}
def emit(name, raw):
    data=base64.b64encode(raw).decode("ascii");width=12288
    total=(len(data)+width-1)//width
    print("P196_RAW_BEGIN "+json.dumps({"path":name,"bytes":len(raw),"sha256":sha(raw),"chunks":total,"encoding":"base64"}),flush=True)
    for i in range(total):
        print("P196_RAW_CHUNK "+json.dumps({"path":name,"index":i,"data":data[i*width:(i+1)*width]}),flush=True)
    print("P196_RAW_END "+json.dumps({"path":name,"chunks":total,"sha256":sha(raw)}),flush=True)
def git(*args): return subprocess.check_output(["git",*args], text=True).strip()
def run_child(command, label, out, timeout):
    started=time.monotonic();log=out/(label+".log");rc=None;error=None
    with log.open("xb") as f:
        try:
            p=subprocess.run(command,stdout=f,stderr=subprocess.STDOUT,timeout=timeout);rc=p.returncode
        except BaseException as e: error=type(e).__name__+": "+str(e)
    result={"command":command,"returncode":rc,"error":error,"elapsed_seconds":time.monotonic()-started,"log_sha256":sha(log.read_bytes()),"log_bytes":log.stat().st_size}
    write(out/(label+".json"),result)
    print("F86_SCC_STAGE "+json.dumps({"stage":label,**result}),flush=True)
    if label=="fixtures": print(log.read_text(errors="replace"),flush=True)
    return rc
def main():
    require(len(sys.argv)==4,"cut, original-directory and work-directory required")
    cut=int(sys.argv[1]);require(cut in (0,1,2),"unknown cut")
    original=Path(sys.argv[2]).resolve();work=Path(sys.argv[3]).resolve()
    require(original.parent==work,"original/work binding")
    out=work/"receipts";out.mkdir();started=time.monotonic();stage="bootstrap"
    try:
        cfg=json.loads((ROOT/"INPUTS.json").read_bytes())
        require(os.environ["GITHUB_REPOSITORY"]==cfg["repository"],"repository")
        require(os.environ["GITHUB_REF"]=="refs/heads/"+cfg["branch"],"branch")
        require(os.environ["GITHUB_RUN_ATTEMPT"]=="1","retry must reconcile original execution")
        head=git("rev-parse","HEAD");require(head==os.environ["GITHUB_SHA"],"checkout")
        require(git("show","-s","--format=%P","HEAD")==cfg["bootstrap_parent"],"parent")
        require(set(git("diff","--name-only",cfg["bootstrap_parent"],head).splitlines())==set(cfg["bootstrap_paths"]),"source scope")
        require(not git("status","--porcelain","--untracked-files=no"),"modified checkout")
        require(sha(Path(__file__).read_bytes())==cfg["controller_sha256"],"controller pin")
        checked(Path("."),cfg["workflow_path"],cfg["workflow_sha256"])
        for p in cfg["source_pins"]: checked(Path("."),p["path"],p["sha256"],p["bytes"])
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
        resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
        require(shutil.disk_usage(work).free>=64*1024**2,"64 MiB output guard")
        pin=cfg["cuts"][str(cut)];input_path=Path(pin["input_path"])
        data=json.loads(checked(Path("."),pin["input_path"],pin["input_sha256"],pin["input_bytes"]))
        require(data["cut"]==cut and data["period"]==684 and data["transition_table_period"]==228,"input domain")
        require(data["state_cells"]==4 and data["source_inspected_cells"]==5 and data["coefficient_bound"]==18,"input shape")
        require(len(data["root_pairs"])*361==pin["roots"],"root count")
        write(out/"INTENT.json",{"status":"READ_ONLY_INTAKE_THEN_RETAINED_ONLY_SCC" if cut==2 else "READ_ONLY_INTAKE",
            "head":head,"cut":cut,"run_id":os.environ["GITHUB_RUN_ID"],"original_run_id":pin["run_id"],
            "artifact":pin["artifact"],"original_transition_evaluations_authorized":False,"Lean_verification_claimed":False})
        stage="inventory";inventory=[];total=0
        for path in sorted(original.rglob("*")):
            require(not path.is_symlink(),"artifact symlink")
            if path.is_dir():continue
            name=path.relative_to(original).as_posix();raw=checked(original,name);total+=len(raw)
            require(len(inventory)<512 and total<=512*1024**2,"artifact size guard")
            inventory.append({"path":name,"sha256":sha(raw),"bytes":len(raw)})
        write(out/"original_members.json",inventory)
        raw_outcome=checked(original,"OUTCOME.json",pin["outcome_sha256"],pin["outcome_bytes"]);outcome=json.loads(raw_outcome)
        progress_raw=checked(original,"PROGRESS.json",pin.get("progress_sha256"),pin.get("progress_bytes"));progress=json.loads(progress_raw)
        for record in [outcome,progress]:
            require(record["commit"]==pin["commit"] and record["base_commit"]==pin["base_commit"],"original commit")
            require(str(record["run_id"])==str(pin["run_id"]) and str(record["run_attempt"])=="1","original run")
            require(record["program_sha256"]==pin["program_sha256"] and record["input_sha256"]==pin["input_sha256"],"original source")
            require(record["status"]==pin["status"] and record["Lean_compiled"] is False and record["P196_resolved"] is False,"original status")
        require(outcome["physical_cap"] is False,"scope")
        require(progress["schema"]==("f86-quad-hosted-progress-v1" if cut==2 else "f86-quad-other-cut-progress-v1"),"progress schema")
        require(progress["state_after"]["done"] is True and progress["state_after"]["actual_row"]==684,"unfinished graph")
        require(progress["new_source_states"]==outcome["distinct_sources"]==pin["sources"],"sources")
        require(progress["local_assignments"]==outcome["local_assignments"]==pin["assignments"],"assignments")
        require(len(progress["chunks"])==outcome["chunks"]==pin["chunks"],"chunks")
        require(not outcome["nonbulk_head_rows"],"unexpected native head result")
        if cut!=2:
            require(outcome["full_root_census_complete"] and outcome["total_roots"]==outcome["processed_roots"]==pin["roots"],"root census")
            require(outcome["all_actual_row_heads_forced_to_bulk"] is True,"head status")
            require(outcome["transitions_reenumerated_per_root_block"] is False,"repeated transitions")
            first=0
            for i,b in enumerate(outcome["root_blocks"]):
                require(b["index"]==i and b["first_root"]==first and b["last_root"]>first,"root block partition")
                require(b["path"]=="root_blocks/block_%03d.json"%i,"root block path")
                obj=json.loads(checked(original,b["path"],b["sha256"],b["bytes"]))
                require(obj["root_block_start"]==first and obj["root_block_end"]==b["last_root"],"root block binding")
                require(obj["initial_root_count"]==b["last_root"]-first and obj["nonbulk_head_rows"]==b["nonbulk_head_rows"]==[],"block coverage")
                first=b["last_root"]
            require(first==pin["roots"],"incomplete blocks")
        stage="retain_chunks";retained=work/"retained";(retained/"chunks").mkdir(parents=True)
        bindings=[];previous=None
        for i,b in enumerate(progress["chunks"]):
            require(b["index"]==i and b["path"]=="chunks/discovery_%03d.json"%i,"chunk index")
            seed=(cut==2 and i<16)
            if seed:
                require(b["storage"]=="immutable_git_seed","seed storage");src=SOURCE
            else:
                src=original;require(b["prior_chunk_sha256"]==previous,"chunk hash chain")
            raw=checked(src,b["path"],b["sha256"],b["bytes"])
            dest=retained/b["path"];require(not dest.exists(),"repeated retained destination")
            shutil.copyfile(src/b["path"],dest)
            require(sha(dest.read_bytes())==b["sha256"],"retained copy readback")
            bindings.append({"index":i,"path":b["path"],"sha256":sha(raw),"bytes":len(raw),"storage":"immutable_git_seed" if seed else "original_artifact"})
            previous=b["sha256"]
        write(out/"retained_chunks.json",bindings)
        witness=checked(original,"witness.json",outcome["witness_sha256"],outcome["witness_bytes"])
        require(json.loads(witness)["actual_closure"] is True,"witness closure")
        selected={"PROGRESS.json":progress_raw,"OUTCOME.json":raw_outcome,"witness.json":witness}
        if cut!=2:selected["ROOT_BLOCK_PROGRESS.json"]=checked(original,"ROOT_BLOCK_PROGRESS.json")
        for name,raw in selected.items():emit(name,raw)
        receipt={"schema":"f86-all-cut-exact-retained-intake-v1","status":"EXACT_RETAINED_INTAKE_PASS",
            "cut":cut,"head":head,"run_id":os.environ["GITHUB_RUN_ID"],"original_run_id":pin["run_id"],
            "original_artifact":pin["artifact"],"original_files":inventory,"original_total_bytes":total,
            "retained_chunks":bindings,"selected_files":{k:{"sha256":sha(v),"bytes":len(v)} for k,v in selected.items()},
            "original_program_executed":False,"original_transition_evaluations":0,"original_root_analysis_calls":0,
            "artifact_zip_digest_is_metadata_and_official_downloader_pin":True,"artifact_zip_independently_hashed":False,
            "every_original_member_retained":True,"chunk_output_path_mapping":"original/chunks/* -> retained/chunks/*",
            "Lean_verified":False,"P196_resolved":False}
        write(out/"READBACK.json",receipt)
        print("F86_SCC_INTAKE_PASS "+json.dumps({"cut":cut,"original_run_id":pin["run_id"],"chunks":len(bindings),"sources":pin["sources"],"selected_files":receipt["selected_files"]}),flush=True)
        if cut==2:
            stage="fixtures";rc=run_child([sys.executable,"-B",str(ROOT/"test_extractor.py")],"fixtures",out,60)
            require(rc==0,"extractor fixture failure")
            stage="extract_retained_adjacency"
            command=[sys.executable,"-B",str(ROOT/"extract_certificate.py"),"--pins",str(ROOT/"extraction_input.json"),
                "--input",str(input_path),"--progress",str(original/"PROGRESS.json"),"--retained-root",str(retained),"--out",str(work/"certificate")]
            rc=run_child(command,"extract",out,1200);require(rc in (0,2),"retained extractor failed")
            cert=work/"certificate"
            for name in ["OUTCOME.json","CERTIFICATE.json","root_components.json","roots.json"]:
                emit("certificate/"+name,checked(cert,name))
            result=json.loads(checked(cert,"OUTCOME.json"));print("F86_SCC_EXTRACTION_RESULT "+json.dumps(result),flush=True)
            write(out/"FINAL.json",{"status":"CANDIDATE_EXTRACTED" if rc==0 else "CANDIDATE_INSUFFICIENT",
                "extractor_returncode":rc,"elapsed_seconds":time.monotonic()-started,"original_transition_evaluations":0,"Lean_verified":False,"P196_resolved":False})
            return rc
        write(out/"FINAL.json",{"status":"READ_ONLY_RECOVERY_COMPLETE","cut":cut,"elapsed_seconds":time.monotonic()-started,"original_transition_evaluations":0,"Lean_verified":False})
        return 0
    except BaseException as e:
        failure={"status":"INTAKE_OR_EXTRACTION_FAILED","stage":stage,"exception":type(e).__name__,"message":str(e),
            "elapsed_seconds":time.monotonic()-started,"original_transition_evaluations":0,"Lean_verified":False}
        try:write(out/"FAILURE.json",failure)
        except BaseException:pass
        traceback.print_exc();return 1
if __name__=="__main__":sys.exit(main())
