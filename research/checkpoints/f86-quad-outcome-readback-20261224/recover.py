#!/usr/bin/env python3
"""Read-only recovery of an exact completed native artifact; no program execution."""
import base64, hashlib, json, os, stat, subprocess, sys, traceback
from pathlib import Path, PurePosixPath
ROOT = Path(__file__).resolve().parent
SOURCE = Path("research/checkpoints/f86-full684-quad-graph-20261224")
def sha(b): return hashlib.sha256(b).hexdigest()
def git(*args): return subprocess.check_output(["git", *args], text=True).strip()
def checked(root, name, digest=None, size=None):
    q=PurePosixPath(name)
    assert q.parts and not q.is_absolute() and ".." not in q.parts
    p=root.joinpath(*q.parts)
    assert p.resolve().is_relative_to(root.resolve()) and not p.is_symlink()
    assert stat.S_ISREG(p.stat().st_mode)
    raw=p.read_bytes()
    assert digest is None or sha(raw)==digest, "SHA mismatch "+name
    assert size is None or len(raw)==size, "length mismatch "+name
    return raw
def write(path, data):
    raw=(json.dumps(data,indent=2,sort_keys=True)+"\n").encode()
    with path.open("xb") as f:
        f.write(raw);f.flush();os.fsync(f.fileno())
def emit(name, raw):
    data=base64.b64encode(raw).decode("ascii");width=12288
    total=(len(data)+width-1)//width
    print("P196_RAW_BEGIN "+json.dumps({"path":name,"bytes":len(raw),"sha256":sha(raw),"chunks":total,"encoding":"base64"}),flush=True)
    for i in range(total):
        print("P196_RAW_CHUNK "+json.dumps({"path":name,"index":i,"data":data[i*width:(i+1)*width]}),flush=True)
    print("P196_RAW_END "+json.dumps({"path":name,"chunks":total,"sha256":sha(raw)}),flush=True)
def main(original, out):
    cfg=json.loads((ROOT/"INPUTS.json").read_bytes())
    assert os.environ["GITHUB_REPOSITORY"]==cfg["repository"]
    assert os.environ["GITHUB_REF"]=="refs/heads/"+cfg["branch"]
    assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"
    head=git("rev-parse","HEAD")
    assert head==os.environ["GITHUB_SHA"]
    assert git("show","-s","--format=%P","HEAD")==cfg["bootstrap_parent"]
    assert set(git("diff","--name-only",cfg["bootstrap_parent"],head).splitlines())==set(cfg["bootstrap_paths"])
    assert not git("status","--porcelain","--untracked-files=no")
    assert sha(Path(__file__).read_bytes())==cfg["reader_sha256"]
    checked(Path("."),cfg["workflow_path"],cfg["workflow_sha256"])
    for p in cfg["source_pins"]:
        checked(Path("."),p["path"],p["sha256"],p["bytes"])
    inventory=[];total=0
    for p in sorted(original.rglob("*")):
        assert not p.is_symlink()
        if p.is_dir(): continue
        name=p.relative_to(original).as_posix();raw=checked(original,name)
        total+=len(raw)
        assert len(inventory)<256 and total<=268435456
        inventory.append({"path":name,"bytes":len(raw),"sha256":sha(raw)})
    write(out/"original_members.json",inventory)
    selected={}
    for name,p in cfg["selected_files"].items():
        selected[name]=checked(original,name,p["sha256"],p["bytes"])
    for name in ["OUTCOME.json","PROGRESS.json","ANALYSIS_STARTED.json"]:
        selected[name]=checked(original,name)
    for name,raw in selected.items():
        json.loads(raw);emit(name,raw)
    result=json.loads(selected["result.json"])
    witness=json.loads(selected["witness.json"])
    outcome=json.loads(selected["OUTCOME.json"])
    progress=json.loads(selected["PROGRESS.json"])
    assert outcome["status"]==progress["status"]=="NATIVE_ANALYSIS_COMPLETE"
    for record in [outcome,progress]:
        assert record["commit"]==cfg["original_commit"]
        assert record["base_commit"]==cfg["original_base"]
        assert str(record["run_id"])==str(cfg["original_run_id"])
        assert str(record["run_attempt"])=="1"
        assert record["program_sha256"]==cfg["program_sha256"]
        assert record["input_sha256"]==cfg["input_sha256"]
        assert record["Lean_compiled"] is False and record["P196_resolved"] is False
    assert outcome["physical_cap"] is False
    for name,p in cfg["selected_files"].items():
        stem=name.removesuffix(".json")
        assert outcome[stem+"_sha256"]==p["sha256"] and outcome[stem+"_bytes"]==p["bytes"]
    assert result["witness"]==witness
    assert outcome["root_states"]==result["root_states"]
    assert outcome["root_count"]==len(result["root_states"])
    assert outcome["nonbulk_head_rows"]==result["nonbulk_head_rows"]
    assert outcome["nonbulk_state_row_count"]==len(result["nonbulk_state_rows"])
    seed=json.loads(checked(Path("."),cfg["seed_progress_path"],cfg["seed_progress_sha256"],cfg["seed_progress_bytes"]))
    entries=progress["chunks"];retained=[];previous=None
    assert len(entries)==outcome["chunks"]==43 and len(seed["chunks"])==16
    for i,e in enumerate(entries):
        assert e["index"]==i
        if i<16:
            old=seed["chunks"][i]
            assert all(e[k]==old[k] for k in ["index","path","sha256","bytes"])
            assert e["storage"]=="immutable_git_seed"
            raw=checked(SOURCE,e["path"],e["sha256"],e["bytes"])
        else:
            assert e["storage"]=="hosted_artifact"
            assert e["path"]=="chunks/discovery_"+str(i).zfill(3)+".json"
            assert e["prior_chunk_sha256"]==previous
            raw=checked(original,e["path"],e["sha256"],e["bytes"])
        retained.append({"index":i,"path":e["path"],"sha256":sha(raw),"bytes":len(raw),"storage":e["storage"]})
        previous=e["sha256"]
    assert progress["state_after"]["done"] is True and progress["state_after"]["actual_row"]==684
    assert progress["new_source_states"]==outcome["distinct_sources"]==1497821
    assert progress["local_assignments"]==outcome["local_assignments"]==56917198
    receipt={"schema":"f86-read-only-quad-native-artifact-recovery-v1",
        "status":"ACTUAL_EXACT_NATIVE_ARTIFACT_READBACK_PASS",
        "reader_commit":head,"reader_run_id":os.environ["GITHUB_RUN_ID"],
        "original_commit":cfg["original_commit"],"original_run_id":cfg["original_run_id"],
        "original_job_id":cfg["original_job_id"],"artifact":cfg["artifact"],
        "compressed_archive_digest_is_metadata_and_official_downloader_pin":True,
        "compressed_archive_independently_hashed_by_this_script":False,
        "all_extracted_member_bytes_hashed":True,"original_files_modified":False,
        "original_files_retained_in_output_artifact":True,"files":inventory,
        "total_original_member_bytes":total,
        "selected_files":{name:{"bytes":len(raw),"sha256":sha(raw)} for name,raw in selected.items()},
        "chunks":retained,"actual_original_outcome":outcome,
        "source_code_executed_from_artifact":False,"native_query_calls":0,
        "solver_calls":0,"Lean_runs":0,"cache_writes":False,"remote_ref_writes":False,
        "native_result_promoted_to_Lean":False,"P196_resolved":False}
    write(out/"READBACK.json",receipt)
    print("P196_QUAD_READBACK_RECORD "+json.dumps(receipt,separators=(",",":")),flush=True)
if __name__=="__main__":
    assert len(sys.argv)==3
    original,out=Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve()
    out.mkdir(parents=True,exist_ok=False)
    try: main(original,out)
    except BaseException as error:
        write(out/"FAILURE.json",{"status":"ACTUAL_READBACK_FAILURE_NO_NEW_MATHEMATICAL_CONCLUSION",
            "error":repr(error),"traceback":traceback.format_exc(),
            "native_query_calls":0,"Lean_runs":0,"P196_resolved":False})
        raise
