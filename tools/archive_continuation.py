#!/usr/bin/env python3
"""Schedule and transport original archive work; the pinned runner alone accepts proofs."""
from __future__ import annotations
import argparse, base64, datetime, hashlib, importlib.util, io, json, os, re, stat, sys, tarfile, types
from pathlib import Path, PurePosixPath
import urllib.error, urllib.parse, urllib.request, zipfile
import archive_k7c003_diagnostic as diagnostic

REPO, REF, CONTRACT = diagnostic.REPOSITORY, diagnostic.CACHE_REF, diagnostic.CONTRACT_COMMIT
BASE_STATUS_BLOB = "b9c798c4413418126e83fb90eeb2d24fb3683044"
BASE_STATUS_SHA = "2c8bcb6d481d4d00e22e27e18d36d20957f2b1bc80d35dffe761ad5e47271ea2"
HISTORY_BLOB = "6df30601022270074cfe36d1dbe3c0a9e6d75e58"
HISTORY_SHA = "4af8275aad2bf8cf5f3bc924c71e32a03f3b60fadf3f541a4b418734245a0179"
SERIAL_RUN, SERIAL_HEAD = 51557017437, "ac055af4e973c7c40e37960a1ad1b89a0d45e928"
SERIAL_FILES = {
    "archive-preparation.json":"370a790053000268540e2bbb9e0be994e35aeea6",
    "receipt.json":"9919e1943b800e44dfe50293567f94c8f6c66c70",
    "verification.json":"5a1f7a8c4f756bee7d9b7df153c88a37e00c015b",
    "verification.log":"9a7d2ae0d119aa1737a4b07bdc5342e8134d4296"}
KNOWN_HEADS = {51531667591:"8f74b0faa15016e999e880152963ba12d4020610",
               51513534539:CONTRACT, SERIAL_RUN:SERIAL_HEAD}
CORE_FILES = {"archive-preparation.json","receipt.json","verification.json","verification.log"}

def require(condition, message):
    if not condition: raise ValueError(message)

def sha(raw): return hashlib.sha256(raw).hexdigest()
def encode(value): return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
def write(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(encode(value))

def output(values):
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"],"a") as stream:
            for key,value in values.items(): print(key+"="+str(value),file=stream)

def api(path):
    request=urllib.request.Request("https://api.github.com/repos/"+REPO+path,
        headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],
                 "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"})
    with urllib.request.urlopen(request,timeout=120) as response: return json.load(response)

def pages(path,field):
    rows,identities=[],set()
    for page in range(1,51):
        value=api(path+("&" if "?" in path else "?")+"per_page=100&page="+str(page))
        batch=value[field]
        require(isinstance(batch,list),"malformed paginated response")
        for row in batch:
            require(row["id"] not in identities,"duplicate paginated identity; retry fresh observation")
            identities.add(row["id"])
        rows.extend(batch)
        if len(batch)<100:
            require(len(rows)>=value.get("total_count",len(rows)),"incomplete pagination")
            return rows
    raise ValueError("pagination exceeded explicit bound")

def git_blob(identity,expected_sha256=None):
    value=api("/git/blobs/"+identity)
    require(value.get("encoding")=="base64","unsupported blob transport")
    raw=base64.b64decode(value["content"])
    actual=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    require(actual==identity and len(raw)==value["size"],"blob identity differs")
    require(expected_sha256 is None or sha(raw)==expected_sha256,"evidence digest differs")
    return raw

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,request,fp,code,msg,headers,newurl): return None

def artifact_members(artifact,run,maximum=20*1024**2):
    require(artifact["workflow_run"]["id"]==run["id"] and artifact["workflow_run"]["head_sha"]==run["head_sha"]
            and not artifact["expired"] and 0<artifact["size_in_bytes"]<=maximum,"artifact source/size/retention differs")
    digest=artifact.get("digest","")
    require(re.fullmatch(r"sha256:[0-9a-f]{64}",digest),"artifact lacks exact digest")
    request=urllib.request.Request("https://api.github.com/repos/"+REPO+"/actions/artifacts/"+str(artifact["id"])+"/zip",
        headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"})
    try: response=urllib.request.build_opener(NoRedirect).open(request,timeout=120)
    except urllib.error.HTTPError as error:
        require(error.code in (301,302,303,307,308),"artifact transport did not redirect")
        target=error.headers["Location"]
        require(urllib.parse.urlparse(target).scheme=="https","artifact storage is not HTTPS")
        response=urllib.request.urlopen(target,timeout=180)  # no authorization forwarded
    with response: raw=response.read(artifact["size_in_bytes"]+1)
    require(len(raw)==artifact["size_in_bytes"] and sha(raw)==digest[7:],"artifact bytes differ")
    members,total={},0
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        require(len(archive.infolist())<20000,"too many artifact members")
        for info in archive.infolist():
            path=PurePosixPath(info.filename)
            require(not path.is_absolute() and ".." not in path.parts and "\\" not in info.filename
                    and path.as_posix()==info.filename and not info.is_dir()
                    and not stat.S_ISLNK(info.external_attr>>16) and info.filename not in members,
                    "unsafe or duplicate artifact member")
            total+=info.file_size
            require(0<=info.file_size<=2*1024**3 and total<=2*1024**3,"artifact expansion bound exceeded")
            members[info.filename]=archive.read(info)
    return members

def canonical(root):
    diagnostic.validate_contract(root)
    sys.path.insert(0,str(root/"tools"))
    spec=importlib.util.spec_from_file_location("p196_continuation_contract",root/"tools/verify_archive.py")
    runner=importlib.util.module_from_spec(spec); spec.loader.exec_module(runner)
    archive=root/"calculation/math_v7.zip"
    return runner,archive,runner.read_bundle(archive)

def selected_packages(known,accepted,jobs,current_run):
    """Job success means await a receipt; it is never acceptance."""
    busy,awaiting=set(),set()
    for run,rows in jobs:
        if run["id"]==current_run: continue
        seen=set()
        for job in rows:
            match=re.fullmatch(r"Verify (K[78]C\d{3})",job["name"])
            package=match.group(1) if match else ("K7C003" if run["id"]==SERIAL_RUN else
                "K8C010" if run["id"]==51513534539 and "K8C010" in job["name"] else None)
            if package is None: continue
            require(package in known and job["run_id"]==run["id"] and job["head_sha"]==run["head_sha"],
                    "live job binding differs")
            seen.add(package)
            if job["status"]!="completed": busy.add(package)
            elif job.get("conclusion")=="success": awaiting.add(package)
        if run["status"]!="completed" and not seen and run["id"] not in (51513534539,SERIAL_RUN):
            busy.update(known-accepted)
    return sorted(known-accepted-busy-awaiting),sorted(busy-accepted),sorted(awaiting-accepted-busy)

def record(files,origin,specs):
    require(CORE_FILES<=set(files),"canonical artifact lacks required files")
    receipt,prep=json.loads(files["receipt.json"]),json.loads(files["archive-preparation.json"])
    chosen=receipt.get("selected_packages",[])
    require(len(chosen)==1 and chosen[0] in specs,"unknown receipt package")
    package=chosen[0]; expected=specs[package]["manifest"]
    require(receipt.get("input_fingerprint")==expected["input_fingerprint"],"receipt contract differs")
    require(all(prep.get(k)==v for k,v in expected.items()),"prepared source identity differs")
    return {"package":package,"receipt":receipt,"files":files,"origin":origin}

def source_origin(run,job_id,artifact_id,files):
    return {"repository":REPO,"ref":"refs/heads/"+run["head_branch"],"contract_commit":CONTRACT,
        "run_id":run["id"],"run_attempt":run["run_attempt"],"head_sha":run["head_sha"],
        "job_id":job_id,"artifact_id":artifact_id,"receipt_sha256":sha(files["receipt.json"]),
        "verification_report_sha256":sha(files["verification.json"]),"status":json.loads(files["receipt.json"])["status"]}

def artifact_attempt(run,name):
    """Rerun artifacts retain their exact producing attempt, not the newest job."""
    match=re.fullmatch(r"archive-package-K[78]C\d{3}-continuation-(\d+)-([1-9]\d*)",name)
    if match:
        require(int(match.group(1))==run["id"] and int(match.group(2))<=run["run_attempt"],
                "artifact name differs from producing run/attempt")
        return int(match.group(2))
    require(run["id"] in (51531667591,51513534539) and
            (re.fullmatch(r"archive-package-K[78]C\d{3}",name) or name=="archive-pilot-K8C010"),
            "unrecognized canonical artifact identity")
    return 1

def collect(root,destination):
    runner,archive,bundle=canonical(root)
    known={stem for _,stem in bundle[1]}
    specs={p:runner.specification(archive,[p],bundle) for p in sorted(known)}
    base=json.loads(git_blob(BASE_STATUS_BLOB,BASE_STATUS_SHA))
    history=git_blob(HISTORY_BLOB,HISTORY_SHA)
    records,seeded=[],set()
    with tarfile.open(fileobj=io.BytesIO(history),mode="r:gz") as tar:
        for package,value in base["packages"].items():
            attempt=value["original_attempt"]
            if not attempt.get("artifact_id"): continue
            files={name:tar.extractfile(attempt["evidence_member_prefix"]+"/"+name).read() for name in CORE_FILES}
            for name,key in (("receipt.json","receipt_sha256"),("verification.json","verification_report_sha256"),
                             ("verification.log","verification_log_sha256")):
                require(sha(files[name])==attempt[key],"retained baseline receipt differs")
            run_id=attempt["run_id"]
            run={"id":run_id,"run_attempt":1,"head_sha":KNOWN_HEADS[run_id],
                 "head_branch":"main" if run_id==51513534539 else REF.removeprefix("refs/heads/")}
            records.append(record(files,source_origin(run,attempt["job_id"],attempt["artifact_id"],files),specs))
            seeded.add(attempt["artifact_id"])
    serial={name:git_blob(identity) for name,identity in SERIAL_FILES.items()}
    run={"id":SERIAL_RUN,"run_attempt":1,"head_sha":SERIAL_HEAD,"head_branch":REF.removeprefix("refs/heads/")}
    records.append(record(serial,source_origin(run,159342615915,17759265905,serial),specs))
    seeded.add(17759265905)
    current=int(os.environ.get("GITHUB_RUN_ID","0"))
    run_list={key:api("/actions/runs/"+str(key)) for key in KNOWN_HEADS}
    for run in pages("/actions/workflows/organization-archive-parallel.yml/runs?branch="+
                     urllib.parse.quote(REF.removeprefix("refs/heads/"),safe=""),"workflow_runs"):
        run_list.setdefault(run["id"],run)
    snapshots,progress,unavailable=[],{},[]
    for run_id,run in sorted(run_list.items()):
        require(run.get("repository",{}).get("full_name")==REPO,"run repository differs")
        if run_id in KNOWN_HEADS: require(run["head_sha"]==KNOWN_HEADS[run_id],"original run head differs")
        jobs=pages("/actions/runs/"+str(run_id)+"/jobs","jobs")
        attempt_jobs={run["run_attempt"]:jobs}
        snapshots.append((run,jobs))
        artifacts=pages("/actions/runs/"+str(run_id)+"/artifacts","artifacts")
        for artifact in artifacts:
            if artifact["id"] in seeded or not (artifact["name"].startswith("archive-package-")
                                                or artifact["name"]=="archive-pilot-K8C010"):
                continue
            if artifact["expired"]:
                unavailable.append({"artifact_id":artifact["id"],"reason":"expired; no acceptance inferred"})
                continue
            files=artifact_members(artifact,run)
            if not CORE_FILES<=set(files):
                unavailable.append({"artifact_id":artifact["id"],"reason":"incomplete canonical attempt; no acceptance inferred",
                                    "missing_files":sorted(CORE_FILES-set(files))})
                continue
            receipt=json.loads(files["receipt.json"]); chosen=receipt.get("selected_packages",[])
            if len(chosen)!=1 or chosen[0] not in specs or receipt.get("input_fingerprint")!=specs[chosen[0]]["manifest"]["input_fingerprint"]:
                unavailable.append({"artifact_id":artifact["id"],"reason":"different canonical proof-input fingerprint"})
                continue
            package=chosen[0]
            attempt=artifact_attempt(run,artifact["name"])
            if attempt not in attempt_jobs:
                attempt_jobs[attempt]=pages("/actions/runs/"+str(run_id)+"/attempts/"+str(attempt)+"/jobs","jobs")
            producing_run=dict(run,run_attempt=attempt)
            matching=[j for j in attempt_jobs[attempt] if j["name"]=="Verify "+package]
            require(len(matching)==1,"package artifact lacks an exact producing job")
            require(matching[0]["run_id"]==run_id and matching[0]["head_sha"]==run["head_sha"],
                    "producing job input binding differs")
            item=record(files,source_origin(producing_run,matching[0]["id"],artifact["id"],files),specs)
            records.append(item)
            if "progress-manifest.json" in files and "progress-preservation.json" in files:
                meta=json.loads(files["progress-preservation.json"])
                manifest=json.loads(files["progress-manifest.json"])
                require(meta["status"]=="source-bound-progress-preserved"
                        and meta["manifest_sha256"]==sha(files["progress-manifest.json"])
                        and manifest["binding"]["input_fingerprint"]==specs[package]["manifest"]["input_fingerprint"],
                        "progress sidecar does not bind package")
                names=[a for a in artifacts if a["name"]=="archive-"+package+"-source-bound-progress-"+
                       str(run_id)+"-"+str(attempt)]
                if len(names)==1 and not names[0]["expired"]:
                    candidate={"artifact":names[0],"run":producing_run,"manifest_sha256":meta["manifest_sha256"]}
                    previous=progress.get(package,{}).get("run",{})
                    if (run_id,attempt)>(previous.get("id",0),previous.get("run_attempt",0)): progress[package]=candidate
    accepted,latest={},{}
    for item in records:
        package,origin=item["package"],item["origin"]
        previous=latest.get(package,{}).get("origin",{})
        if (origin["run_id"],origin["run_attempt"])>(previous.get("run_id",0),previous.get("run_attempt",0)): latest[package]=item
        if item["receipt"]["status"]=="passed": accepted.setdefault(package,item)
    require(set(base["coverage"]["accepted_packages"])|{"K7C003"}<=set(accepted),
            "previous nine accepted receipts were not recovered")
    destination.mkdir(parents=True,exist_ok=False)
    accepted_dir=destination/"accepted"
    for package,item in accepted.items():
        folder=accepted_dir/package; folder.mkdir(parents=True)
        for name in CORE_FILES: (folder/name).write_bytes(item["files"][name])
    aggregate_path=destination/"accepted-receipt-audit.json"
    code=runner.aggregate(archive,accepted_dir,aggregate_path,bundle)
    aggregate=json.loads(aggregate_path.read_bytes())
    missing=sorted(known-set(accepted))
    errors=(["missing or unverified packages: "+", ".join(missing),
             "verified source union does not equal every Lean member of the ZIP"] if missing else [])
    require(aggregate["verified_packages"]==sorted(accepted) and aggregate["errors"]==errors
            and code==(1 if missing else 0),"canonical prior receipt validation failed")
    eligible,busy,awaiting=selected_packages(known,set(accepted),snapshots,current)
    profiles={}
    for package in eligible:
        require(package in latest,"unaccepted package lacks original attempt identity; no unexplained cold work")
        item=latest[package]; original=base["packages"][package]["original_attempt"]
        origin=dict(item["origin"],input_fingerprint=specs[package]["manifest"]["input_fingerprint"])
        fingerprint=origin["input_fingerprint"]
        original_id=original.get("artifact_id") or origin["artifact_id"]
        original_job=original.get("job_id") or origin["job_id"]
        original_run=original.get("run_id") or origin["run_id"]
        profile={"schema":1,"package":package,"contract_commit":CONTRACT,"archive_sha256":diagnostic.ARCHIVE_SHA256,
            "input_fingerprint":fingerprint,"counts":{k:specs[package]["manifest"][k] for k in
                ("archive_lean_members","active_dependency_modules","archive_final_theorems")},
            "original_attempt":{"run_id":original_run,"job_id":original_job,"artifact_id":original_id},
            "original_cache_key":"archive-v1-"+package+"-"+fingerprint+"-"+str(original_run)+"-1",
            "selected_cache_source":origin,
            "selected_cache_key":"archive-v1-"+package+"-"+fingerprint+"-"+str(origin["run_id"])+"-"+
                str(origin["run_attempt"])+("" if origin["run_id"] in (51531667591,51513534539) else "-diagnostic")}
        path=destination/"profiles"/(package+".json")
        write(path,profile); diagnostic.load_profile(path,sha(path.read_bytes()))
        profiles[package]={"path":"profiles/"+package+".json","sha256":sha(path.read_bytes()),
                           "input_fingerprint":fingerprint,"progress":progress.get(package)}
    selection={"schema":1,"status":"selection-prepared","source_contract_commit":CONTRACT,
        "archive_sha256":diagnostic.ARCHIVE_SHA256,"accepted_prior_receipts":sorted(accepted),
        "eligible_unaccepted_packages":eligible,"deferred_live_packages":busy,
        "deferred_success_awaiting_receipt":awaiting,"profiles":profiles,"unavailable":unavailable,
        "observed_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "full_archive_aggregate_status":aggregate["status"],"compiler_invoked":False,
        "source_run_id":current,"source_head_sha":os.environ.get("GITHUB_SHA"),
        "source_run_attempt":int(os.environ.get("GITHUB_RUN_ATTEMPT","0")),
        "accepted_receipt_audit_sha256":sha(aggregate_path.read_bytes())}
    write(destination/"selection.json",selection)
    write(destination/"observed-jobs.json",[{"run":r,"jobs":j} for r,j in snapshots])
    output({"packages":json.dumps(eligible,separators=(",",":")),"package-count":len(eligible),
            "selection-dir":str(destination),"selection-sha256":sha((destination/"selection.json").read_bytes())})
    print(json.dumps({k:selection[k] for k in ("accepted_prior_receipts","eligible_unaccepted_packages",
                     "deferred_live_packages","deferred_success_awaiting_receipt")},sort_keys=True))
    return selection

def read_selection(directory,expected,package):
    raw=(directory/"selection.json").read_bytes()
    require(sha(raw)==expected,"selection artifact changed")
    value=json.loads(raw)
    require(value["source_contract_commit"]==CONTRACT and package in value["eligible_unaccepted_packages"]
            and package not in value["accepted_prior_receipts"] and package not in value["deferred_live_packages"],
            "package was not selected")
    if os.environ.get("GITHUB_RUN_ID"):
        require(str(value["source_run_id"])==os.environ["GITHUB_RUN_ID"]
                and str(value["source_run_attempt"])==os.environ["GITHUB_RUN_ATTEMPT"]
                and value["source_head_sha"]==os.environ["GITHUB_SHA"],"selection belongs to another workflow attempt")
    profile=value["profiles"][package]; path=directory/profile["path"]
    data=diagnostic.load_profile(path,profile["sha256"])
    require(data["package"]==package and data["input_fingerprint"]==profile["input_fingerprint"],"profile selection differs")
    return value,profile,path,data

def materialize(args):
    value,profile,path,data=read_selection(args.selection_dir,args.selection_sha256,args.package)
    progress=profile["progress"]
    values={"profile":str(path),"profile-sha256":profile["sha256"],"fingerprint":data["input_fingerprint"],
            "progress-bundle":"","progress-manifest-sha256":"","has-progress":"false"}
    if progress:
        current=api("/actions/runs/"+str(progress["run"]["id"]))
        require(current["head_sha"]==progress["run"]["head_sha"],"progress producing run changed")
        artifacts=pages("/actions/runs/"+str(current["id"])+"/artifacts","artifacts")
        matched=[a for a in artifacts if a["id"]==progress["artifact"]["id"]]
        require(len(matched)==1 and matched[0]["digest"]==progress["artifact"]["digest"],"progress artifact changed")
        files=artifact_members(matched[0],current,512*1024**2)
        bundle=args.output/"bundle"; bundle.mkdir(parents=True,exist_ok=False)
        for name in ("progress-manifest.json","archive-preparation.json","origin-attempt-receipt.json","lake-progress.tar.gz"):
            (bundle/name).write_bytes(files["progress/"+name])
        require(sha((bundle/"progress-manifest.json").read_bytes())==progress["manifest_sha256"],"progress manifest changed")
        values.update({"progress-bundle":str(bundle),"progress-manifest-sha256":progress["manifest_sha256"],"has-progress":"true"})
    output(values)
    return values

def preserve_attempt(args):
    from archive_progress import pack
    _,profile,_,data=read_selection(args.selection_dir,args.selection_sha256,args.package)
    args.output.mkdir(parents=True,exist_ok=True); receipt=args.work/"receipt.json"
    outcome={"schema":1,"status":"metadata-only-no-canonical-attempt-receipt","verification_claimed":False}
    try:
        if receipt.is_file():
            capture={"run_id":int(os.environ["GITHUB_RUN_ID"]),"run_attempt":int(os.environ["GITHUB_RUN_ATTEMPT"]),
                "head_sha":os.environ["GITHUB_SHA"],"repository":REPO,"ref":os.environ["GITHUB_REF"]}
            key="archive-v1-"+args.package+"-"+data["input_fingerprint"]+"-"+str(capture["run_id"])+"-"+str(capture["run_attempt"])+"-diagnostic"
            provenance={"schema":1,"source_kind":"current-canonical-attempt","capture":capture,
                "origin":{"run_id":capture["run_id"],"head_sha":capture["head_sha"],"cache_ref":capture["ref"],"cache_key":key},
                "previous_progress":profile["progress"],"serial_elaboration_requested":True,
                "requested_address_space_limit_gib_per_process":16,"progress_bundle_claims_acceptance":False}
            write(args.output/"provenance.json",provenance)
            result=pack(types.SimpleNamespace(contract_root=args.contract_root,
                archive=args.contract_root/"calculation/math_v7.zip",work=args.work,package=args.package,
                fingerprint=data["input_fingerprint"],provenance_json=args.output/"provenance.json",
                attempt_receipt=receipt,output=args.output/"progress"))
            manifest=(args.output/"progress/progress-manifest.json").read_bytes()
            (args.work/"progress-manifest.json").write_bytes(manifest)
            outcome={"schema":1,"status":"source-bound-progress-preserved","manifest_sha256":sha(manifest),
                     "transport_result":result,"verification_claimed":False}
    except Exception as error:
        outcome.update(status="metadata-only-progress-preservation-failed",error=str(error))
        raise
    finally:
        write(args.output/"preservation-outcome.json",outcome)
        write(args.work/"progress-preservation.json",outcome)
    return outcome

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase",choices=("plan","aggregate","materialize","preserve"))
    parser.add_argument("--contract-root",type=Path)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--selection-dir",type=Path)
    parser.add_argument("--selection-sha256")
    parser.add_argument("--package")
    parser.add_argument("--work",type=Path)
    args=parser.parse_args()
    require(os.environ.get("GITHUB_REPOSITORY")==REPO and os.environ.get("GITHUB_REF")==REF,
            "continuation requires original cache-owning repository/branch")
    if args.phase in ("plan","aggregate"):
        require(args.contract_root is not None,"canonical checkout required")
        value=collect(args.contract_root.resolve(),args.output.resolve())
        return 1 if args.phase=="aggregate" and value["full_archive_aggregate_status"]!="passed" else 0
    require(args.selection_dir is not None and args.selection_sha256 and args.package,"exact selection/package required")
    if args.phase=="materialize": materialize(args)
    else:
        require(args.contract_root is not None and args.work is not None,"preservation requires canonical staging")
        preserve_attempt(args)
    return 0

if __name__=="__main__":
    try: raise SystemExit(main())
    except (OSError,ValueError,KeyError,TypeError) as error:
        print("Archive continuation refused: "+str(error),file=sys.stderr)
        raise SystemExit(2)
