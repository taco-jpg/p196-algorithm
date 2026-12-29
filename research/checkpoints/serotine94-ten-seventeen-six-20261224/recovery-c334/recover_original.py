#!/usr/bin/env python3
"""Acquire original artifact18158750809 once; preserve exact files without proof processes."""
import hashlib, json, os, pathlib, shutil, stat, urllib.error, urllib.parse, urllib.request, zipfile

ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
TEMP=pathlib.Path(os.environ["RUNNER_TEMP"]).resolve()
OUT=TEMP/"r94-evidence"
ZIP=TEMP/"r94-original-artifact-18158750809.zip"
LEASE=TEMP/"r94-original-artifact-18158750809-acquisition.json"
SOURCE="c15f261da7977322114821defa530b7782dcd206"
RUN=52551565985
ARTIFACT=18158750809
ZIP_BYTES=36913216
ZIP_SHA="05a05e8531c6774f9203a10aa5ac7294d5e588e898c2110d7f0909d10d36ed39"
PACKET=ROOT/"research/checkpoints/serotine94-ten-seventeen-six-20261224/recovery-c334"
MANIFEST=ROOT/"research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c332-remaining24/gate_manifest.json"

def require(ok,message):
    if not ok:raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode("ascii")+b"\0"+data).hexdigest()

def save(path,obj):
    require(not path.exists(),"Recovery record already exists")
    path.write_text(json.dumps(obj,indent=2,sort_keys=True)+"\n")

def check(data,pin,label):
    require(len(data)==pin["bytes"] and sha(data)==pin["sha256"],"Original bytes: "+label)
    if "blob" in pin:require(git_blob(data)==pin["blob"],"Original Git identity: "+label)

def evidence_path(original):
    marker="/r94-evidence/"
    require(isinstance(original,str) and original.count(marker)==1,"Exact original evidence path")
    rel=original.split(marker,1)[1]
    require(rel and "\\" not in rel and not rel.startswith("/") and all(p not in ("",".","..") for p in rel.split("/")),"Safe original evidence member")
    path=OUT/rel
    require(path.is_file() and not path.is_symlink(),"Original evidence member missing")
    return path

def main():
    require(os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm","Repository")
    require(os.environ["GITHUB_REF_NAME"]=="research/serotine94-ten-seventeen-one-verify-20261224","Branch")
    require(os.environ["GITHUB_EVENT_NAME"]=="push" and os.environ["GITHUB_RUN_ATTEMPT"]=="1","First scoped push only")
    require(not OUT.exists() and not ZIP.exists() and not LEASE.exists(),"Artifact original acquisition already attempted")
    meta=json.loads((PACKET/"original-artifact-metadata.json").read_text())
    require(meta["id"]==ARTIFACT and meta["size_in_bytes"]==ZIP_BYTES and meta["digest"]=="sha256:"+ZIP_SHA,"Exact artifact metadata")
    require(meta["workflow_run"]["id"]==RUN and meta["workflow_run"]["head_sha"]==SOURCE and not meta["expired"],"Original workflow metadata")
    require(meta["archive_download_url"]=="https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/18158750809/zip","Exact artifact endpoint")
    mraw=MANIFEST.read_bytes()
    require(sha(mraw)=="e30e4e22df44de30164835b46eb7f5503db61b352a2d478300ea068719065c67","Original manifest")
    manifest=json.loads(mraw)
    require(manifest["evidence_prefix"]=="research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence/c332-remaining24","Recovered prefix binding")
    save(LEASE,{"artifact_id":ARTIFACT,"original_run":RUN,"status":"ORIGINAL_ACQUISITION_STARTED","attempt":1})

    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self,req,fp,code,msg,headers,newurl):
            return None
    request=urllib.request.Request(meta["archive_download_url"],headers={
      "Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json",
      "X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-original-artifact-recovery"})
    try:
        response=urllib.request.build_opener(NoRedirect()).open(request,timeout=120)
    except urllib.error.HTTPError as error:
        require(error.code in (301,302,303,307,308),"Artifact redirect failed")
        location=error.headers.get("Location")
        require(location and urllib.parse.urlsplit(location).scheme=="https","Secure artifact redirect required")
        error.close()
        # The temporary download request intentionally carries no authorization header.
        response=urllib.request.urlopen(urllib.request.Request(location,headers={"User-Agent":"p196-original-artifact-recovery"}),timeout=120)
    with response, ZIP.open("xb") as output:
        count=0
        while True:
            chunk=response.read(1024*1024)
            if not chunk:break
            count+=len(chunk)
            require(count<=ZIP_BYTES,"Artifact exceeds pinned size")
            output.write(chunk)
    check(ZIP.read_bytes(),{"bytes":ZIP_BYTES,"sha256":ZIP_SHA},"original artifact ZIP")

    OUT.mkdir()
    index={}
    with zipfile.ZipFile(ZIP) as archive:
        members=archive.infolist()
        files=[entry for entry in members if not entry.is_dir()]
        require(len(files)==495 and len({entry.filename for entry in members})==len(members),"Original495 unique members")
        require(sum(entry.file_size for entry in files)<2*1024**3,"Finite extraction size")
        for entry in members:
            rel=entry.filename.rstrip("/")
            require(rel and not rel.startswith("/") and "\\" not in rel and all(x not in ("",".","..") for x in rel.split("/")),"Safe ZIP member")
            require(not stat.S_ISLNK(entry.external_attr>>16),"No ZIP symlink")
            dest=OUT/rel
            require(dest.resolve().is_relative_to(OUT),"ZIP member escape")
            if entry.is_dir():
                dest.mkdir(parents=True,exist_ok=True)
                continue
            dest.parent.mkdir(parents=True,exist_ok=True)
            with archive.open(entry) as source,dest.open("xb") as target:
                shutil.copyfileobj(source,target,1024*1024)
            data=dest.read_bytes()
            require(len(data)==entry.file_size,"Original member size")
            index[rel]={"bytes":len(data),"sha256":sha(data),"crc32":entry.CRC}
    outcomes=json.loads((OUT/"job-outcomes.json").read_text())
    require(str(outcomes["run_id"])==str(RUN) and str(outcomes["attempt"])=="1" and outcomes["source_commit"]==SOURCE,"Original job outcomes")
    require(outcomes["outcomes"]["GATE_OUTCOME"]=="failure" and outcomes["outcomes"]["INTAKE_OUTCOME"]=="success","Original partial failure retained")
    original_intake=json.loads((OUT/"selected-dependency-intake.json").read_text())
    require(original_intake["selected_original_count"]==144 and original_intake["accepted_dependency_rebuilds"]==original_intake["accepted_dependency_replays"]==0,"Original144 restoration")
    accepted=[]
    for target in manifest["targets"][:3]:
        name=target["name"]
        a=json.loads((OUT/("acceptance-"+name+".json")).read_text())
        require(a["status"]=="passed" and a["verification_scope"]=="TARGET_ONLY","Original target status")
        require(a["source_commit"]==SOURCE and str(a["run_id"])==str(RUN) and str(a["attempt"])=="1","Original target provenance")
        require(a["source"]==target["source"] and a["imported_audit_source"]==target["audit"] and a["endpoints"]==target["endpoints"],"Exact original full target")
        require(a["same_object_preserved"] is True and a["accepted_dependency_rebuilds"]==a["accepted_dependency_replays"]==0,"Original same object")
        records={}
        for stage in ("compile-","official-replay-","imported-type-audit-"):
            key=stage+name
            recraw=(OUT/(key+".json")).read_bytes()
            log=(OUT/(key+".log")).read_bytes()
            check(recraw,a["actual_stage_receipts"][key+".json"],key+" receipt")
            check(log,a["actual_stage_receipts"][key+".log"],key+" log")
            record=json.loads(recraw)
            require(record["status"]=="passed" and record["returncode"]==0 and not record.get("timeout",False),"Original successful stage")
            require(record["wall_seconds_limit"]==1200 and record["address_space_bytes"]==8589934592 and record["stack_bytes"]==67108864 and len(record["cpu_affinity"])==1,"Original strict resource limits")
            require(record["log_bytes"]==len(log) and record["log_sha256"]==sha(log),"Original log identity")
            command=record["command"]
            if stage=="official-replay-":
                require(len(command)==2 and command[1]==target["module"],"Original exact official replay")
            else:
                for flag in ("-j1","-s65536","-DwarningAsError=true","-DautoImplicit=false","-DElab.async=false"):
                    require(flag in command,"Original strict compiler flag")
            records[stage]=record
        compile_command=records["compile-"]["command"]
        audit_command=records["imported-type-audit-"]["command"]
        check(evidence_path(compile_command[-1]).read_bytes(),target["source"],name+" source")
        check(evidence_path(compile_command[compile_command.index("-o")+1]).read_bytes(),a["object"],name+" object")
        check(evidence_path(audit_command[-1]).read_bytes(),target["audit"],name+" full imported audit")
        check(evidence_path(audit_command[audit_command.index("-o")+1]).read_bytes(),a["audit_object"],name+" audit object")
        accepted.append(a)
    require(len(list(OUT.glob("acceptance-*.json")))==3,"Exactly three original target acceptances")
    failed=json.loads((OUT/"compile-CanonicalTailZeroZeroForwardFourth.json").read_text())
    require(failed["status"]=="failed" and failed["returncode"]==1,"Original measured compile failure")
    require(not (OUT/"acceptance.json").exists(),"No whole-batch acceptance")
    record={"status":"ORIGINAL_BYTES_RECOVERED_WITHOUT_PROOF_PROCESSES","artifact_id":ARTIFACT,
      "original_run":RUN,"original_attempt":1,"source_commit":SOURCE,"recovery_commit":os.environ["GITHUB_SHA"],
      "recovery_run":int(os.environ["GITHUB_RUN_ID"]),"original_artifact_bytes":ZIP_BYTES,"original_artifact_sha256":ZIP_SHA,
      "original_artifact_acquisitions":1,"original_log_endpoint_calls":0,"new_proof_processes":0,
      "member_count":len(index),"original_member_index":index,"original_job_outcomes":outcomes,
      "original_partial_acceptances":accepted,"measured_modules":3,"measured_endpoints":4,"measured_explicit_inputs":23,
      "remaining_unaccepted_modules":21,"remaining_unaccepted_endpoints":33,"remaining_explicit_inputs":307,
      "qualification":"These are the unchanged original three measured acceptances. Root and independent intake admission remain external. No compilation, checker replay or imported audit is executed during recovery.",
      "p196":"UNRESOLVED"}
    save(OUT/"original-artifact-recovery.json",record)
    print(json.dumps({"status":record["status"],"artifact_id":ARTIFACT,"members":len(index),"measured_modules":3,"new_proof_processes":0}),flush=True)

if __name__=="__main__":
    main()
