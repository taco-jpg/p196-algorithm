#!/usr/bin/env python3
"""Schedule and transport original archive work; the pinned runner alone accepts proofs."""
from __future__ import annotations
import argparse, base64, datetime, hashlib, importlib.util, io, json, os, re, stat, sys, tarfile, time, types
from pathlib import Path, PurePosixPath
import urllib.error, urllib.parse, urllib.request, zipfile
import archive_k7c003_diagnostic as diagnostic
import archive_continuation_plan as scheduling
import archive_serial_continuation as receipt_selection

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
RETAINED_MANIFEST = "d85034ab12fdfd6d0ff5a655c82158ed72a90d27"
RETAINED_MANIFEST_SHA256 = "c9cbe1856b37844c0786bae15585e62dffb62417582d9fa42f727fec2295bf12"
RETAINED_PROGRESS = json.loads("{\"K8C001\":{\"artifact\":{\"id\":17768238964,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc2ODIzODk2NA==\",\"name\":\"archive-cache-preservation-K8C001-51588382337-1\",\"size_in_bytes\":166614632,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17768238964\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17768238964/zip\",\"expired\":false,\"digest\":\"sha256:2bd8428da86e7506116982e5b31acb20b4ee7e3ea601e9d60d238acab9cc1c64\",\"created_at\":\"2026-12-24T12:50:26Z\",\"updated_at\":\"2026-12-24T12:50:26Z\",\"expires_at\":\"2027-01-23T12:50:22Z\",\"workflow_run\":{\"id\":51588382337,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"maintenance/archive-parallel-20261223\",\"head_sha\":\"a308392774a2697cc223f6aa67cc958d0beb93a4\"}},\"run\":{\"id\":51588382337,\"head_sha\":\"a308392774a2697cc223f6aa67cc958d0beb93a4\",\"head_branch\":\"maintenance/archive-parallel-20261223\",\"run_attempt\":1},\"capture_job_id\":159447359784,\"manifest_sha256\":\"0d4568af3feb4d6cce591508cc9a26ae98345889dbb2f90c95e35f67d51597ee\",\"manifest_source\":\"Hash emitted by source-bound archive_progress.py pack in the successful authenticated capture-job log; bundle restore must verify it before use.\",\"bundle_prefix\":\"progress/\",\"source_kind\":\"exact-restored-cache\"},\"K8C002\":{\"artifact\":{\"id\":17767879842,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc2Nzg3OTg0Mg==\",\"name\":\"archive-cache-preservation-K8C002-51588382337-1\",\"size_in_bytes\":989373,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17767879842\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17767879842/zip\",\"expired\":false,\"digest\":\"sha256:58c36b87688af993a9860776455ad57fa0fe03bfcf3acfc2f5383b15ce3ddf82\",\"created_at\":\"2026-12-24T12:50:04Z\",\"updated_at\":\"2026-12-24T12:50:04Z\",\"expires_at\":\"2027-01-23T12:50:03Z\",\"workflow_run\":{\"id\":51588382337,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"maintenance/archive-parallel-20261223\",\"head_sha\":\"a308392774a2697cc223f6aa67cc958d0beb93a4\"}},\"run\":{\"id\":51588382337,\"head_sha\":\"a308392774a2697cc223f6aa67cc958d0beb93a4\",\"head_branch\":\"maintenance/archive-parallel-20261223\",\"run_attempt\":1},\"capture_job_id\":159447360432,\"manifest_sha256\":\"bf7c9302c90cd1667c409df8a0cedf16562a6ae2f3cfecb891485eff91961707\",\"manifest_source\":\"Hash emitted by source-bound archive_progress.py pack in the successful authenticated capture-job log; bundle restore must verify it before use.\",\"bundle_prefix\":\"progress/\",\"source_kind\":\"exact-restored-cache\"},\"K8C005\":{\"artifact\":{\"id\":17772931789,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc3MjkzMTc4OQ==\",\"name\":\"archive-cache-preservation-K8C005-51598194261-1\",\"size_in_bytes\":233669617,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17772931789\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17772931789/zip\",\"expired\":false,\"digest\":\"sha256:4dbfc23781604ef71acb43ce4df57102b902d46c5da86fda17a23badf6c18e57\",\"created_at\":\"2026-12-24T13:49:58Z\",\"updated_at\":\"2026-12-24T13:49:58Z\",\"expires_at\":\"2027-01-23T13:49:55Z\",\"workflow_run\":{\"id\":51598194261,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"maintenance/archive-parallel-20261223\",\"head_sha\":\"587f3e386d3ddf96299badbce99b642df7096def\"}},\"run\":{\"id\":51598194261,\"head_sha\":\"587f3e386d3ddf96299badbce99b642df7096def\",\"head_branch\":\"maintenance/archive-parallel-20261223\",\"run_attempt\":1},\"capture_job_id\":159480094668,\"manifest_sha256\":\"ebbadd826dfe2b625faa72fc97bba124e515dd5d1fd8e42e4b812212f1ca4ae9\",\"manifest_source\":\"Hash emitted by source-bound archive_progress.py pack in the successful authenticated capture-job log; bundle restore must verify it before use.\",\"bundle_prefix\":\"progress/\",\"source_kind\":\"exact-restored-cache\"},\"K8C006\":{\"artifact\":{\"id\":17772694575,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc3MjY5NDU3NQ==\",\"name\":\"archive-cache-preservation-K8C006-51599691376-1\",\"size_in_bytes\":262407127,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17772694575\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17772694575/zip\",\"expired\":false,\"digest\":\"sha256:0f12d7da9a1e0dd5da1a7d02bc334c5cd686cccfb95785c50a2b102dfb79c4cd\",\"created_at\":\"2026-12-24T13:59:17Z\",\"updated_at\":\"2026-12-24T13:59:17Z\",\"expires_at\":\"2027-01-23T13:59:15Z\",\"workflow_run\":{\"id\":51599691376,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"maintenance/archive-parallel-20261223\",\"head_sha\":\"e089257ecd7e1b02a1a560430f18a62b57113c4b\"}},\"run\":{\"id\":51599691376,\"head_sha\":\"e089257ecd7e1b02a1a560430f18a62b57113c4b\",\"head_branch\":\"maintenance/archive-parallel-20261223\",\"run_attempt\":1},\"capture_job_id\":159485130895,\"manifest_sha256\":\"338d18a5bc6b108e1c4f2cb83b25f76cc739f89b256d6f871d66469f2e47f3a2\",\"manifest_source\":\"Hash emitted by source-bound archive_progress.py pack in the successful authenticated capture-job log; bundle restore must verify it before use.\",\"bundle_prefix\":\"progress/\",\"source_kind\":\"exact-restored-cache\"},\"K8C009\":{\"artifact\":{\"id\":17774168975,\"node_id\":\"MDg6QXJ0aWZhY3QxNzc3NDE2ODk3NQ==\",\"name\":\"archive-cache-preservation-K8C009-51602519907-1\",\"size_in_bytes\":81299117,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17774168975\",\"archive_download_url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/17774168975/zip\",\"expired\":false,\"digest\":\"sha256:c8ce3e90d18fa784827e29f10a1cba37ec6063e9c68839c4c1a5b8f1d8ec21ae\",\"created_at\":\"2026-12-24T14:16:02Z\",\"updated_at\":\"2026-12-24T14:16:02Z\",\"expires_at\":\"2027-01-23T14:16:01Z\",\"workflow_run\":{\"id\":51602519907,\"repository_id\":1417407400,\"head_repository_id\":1417407400,\"head_branch\":\"maintenance/archive-parallel-20261223\",\"head_sha\":\"5c5c2719e8b8185d1d5f74bff09ef474950a893b\"}},\"run\":{\"id\":51602519907,\"head_sha\":\"5c5c2719e8b8185d1d5f74bff09ef474950a893b\",\"head_branch\":\"maintenance/archive-parallel-20261223\",\"run_attempt\":1},\"capture_job_id\":159494535756,\"manifest_sha256\":\"810d6fb33646181da4edcb1d06409de869d17311f78ade61e126be6e98364cb0\",\"manifest_source\":\"Hash emitted by source-bound archive_progress.py pack in the successful authenticated capture-job log; bundle restore must verify it before use.\",\"bundle_prefix\":\"progress/\",\"source_kind\":\"exact-restored-cache\"}}")
CORE_FILES = {"archive-preparation.json","receipt.json","verification.json","verification.log"}
OBSERVATION_RETRIES = []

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

def read_pages_once(path,field):
    rows,identities=[],set()
    for page in range(1,51):
        value=api(path+("&" if "?" in path else "?")+"per_page=100&page="+str(page))
        batch=value[field]
        require(isinstance(batch,list) and type(value.get("total_count")) is int and value["total_count"]>=0,
                "malformed paginated response")
        for row in batch:
            require(isinstance(row,dict) and type(row.get("id")) is int,"malformed paginated identity")
            require(row["id"] not in identities,"duplicate paginated identity; retry fresh observation")
            identities.add(row["id"])
        rows.extend(batch)
        if len(batch)<100:
            require(len(rows)>=value.get("total_count",len(rows)),"incomplete pagination")
            return rows
    raise ValueError("pagination exceeded explicit bound")

def pages(path,field):
    """Discard incomplete moving-index reads; never convert them into an empty collection."""
    transient=("incomplete pagination","duplicate paginated identity")
    for attempt in range(1,6):
        try:
            return read_pages_once(path,field)
        except ValueError as error:
            if not str(error).startswith(transient): raise
            record={"status":"incomplete-read-discarded","endpoint":path,
                    "attempt":attempt,"error":str(error),"partial_rows_used":False}
            OBSERVATION_RETRIES.append(record)
            print(json.dumps(record,sort_keys=True),flush=True)
            if attempt==5: raise
            time.sleep(min(2**attempt,8))
    raise AssertionError("unreachable collection retry")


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
    """Compatibility view; all future-scope policy belongs to the existing planner."""
    failures=[{"name":"Verify "+p,"status":"completed","conclusion":"failure"} for p in known]
    for run,rows in jobs:
        for job in rows:
            match=scheduling.PACKAGE_JOB.fullmatch(job["name"])
            if not match: continue
            require(match[1] in known and job["run_id"]==run["id"] and job["head_sha"]==run["head_sha"],
                    "live job binding differs")
            failures.append(job)
    plan=scheduling.make_plan(failures,[r for r,_ in jobs],{r["id"]:j for r,j in jobs},
                              current_run,accepted,known)
    return plan["eligible_packages"],plan["blocked_candidates"],plan["deferred_success_awaiting_receipt"]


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
        "job_id":job_id,"artifact_id":artifact_id,
        "cache_key_suffix":"" if run["id"] in (51531667591,51513534539) or
            run.get("path","").split("@",1)[0].endswith("/verify-archives.yml") else "-diagnostic",
        "receipt_sha256":sha(files["receipt.json"]),
        "verification_report_sha256":sha(files["verification.json"]),"status":json.loads(files["receipt.json"])["status"]}

def artifact_attempt(run,name):
    """Bind each historical artifact to its producing attempt, not the latest job."""
    match=re.fullmatch(r"archive-package-K[78]C\d{3}-(?:continuation|recovery)-(\d+)-([1-9]\d*)",name)
    if match is None:
        match=re.fullmatch(r"archive-serial-retry-package-K[78]C\d{3}-(\d+)-([1-9]\d*)",name)
    if match:
        require(int(match.group(1))==run["id"] and int(match.group(2))<=run["run_attempt"],
                "artifact name differs from producing run/attempt")
        return int(match.group(2))
    workflow=run.get("path","").split("@",1)[0].rsplit("/",1)[-1]
    require((run["id"] in (51531667591,51513534539)
             or (workflow=="verify-archives.yml" and run["run_attempt"]==1)) and
            (re.fullmatch(r"archive-package-K[78]C\d{3}",name) or name=="archive-pilot-K8C010"),
            "unrecognized or ambiguous canonical artifact identity")
    return 1

def canonical_artifact(artifact):
    return bool(re.fullmatch(r"archive-package-K[78]C\d{3}(?:-(?:continuation|recovery)-\d+-[1-9]\d*)?",
                             artifact.get("name","")) or
                artifact.get("name")=="archive-pilot-K8C010" or
                re.fullmatch(r"archive-serial-retry-package-K[78]C\d{3}-\d+-[1-9]\d*",artifact.get("name","")))

def package_job(run,job):
    match=scheduling.PACKAGE_JOB.fullmatch(job.get("name",""))
    if match: return match[1]
    if (run.get("path","").split("@",1)[0].endswith("/verify-archives.yml")
            and job.get("name")=="Pilot high-memory package K8C010"):
        return "K8C010"
    if run["id"]==SERIAL_RUN and job.get("id")==159342615915:
        return "K7C003"
    return None

def canonical_members(files):
    if CORE_FILES<=set(files): return files
    selected={}
    for name in CORE_FILES:
        matches=[raw for path,raw in files.items() if PurePosixPath(path).name==name]
        if len(matches)!=1: return files
        selected[name]=matches[0]
    return selected

def seed_retained_receipts(destination,specs):
    """Reuse immutable accepted evidence even after Actions artifact expiration."""
    manifest=json.loads(git_blob(RETAINED_MANIFEST,RETAINED_MANIFEST_SHA256))
    require(manifest["source_contract_commit"]==CONTRACT and
            len(manifest["accepted_packages"])==17 and manifest["verified_archive_modules"]==5053,"retained accepted manifest differs")
    pin=manifest["aggregate_artifact"]
    files=None
    try:
        metadata=api("/actions/artifacts/"+str(pin["id"]))
    except urllib.error.HTTPError as error:
        if error.code not in (404,410): raise
        metadata=None
    if metadata and not metadata.get("expired"):
        require(metadata["name"]==pin["name"] and metadata["size_in_bytes"]==pin["bytes"]
                and metadata["digest"]=="sha256:"+pin["sha256"],"retained aggregate transport differs")
        run=api("/actions/runs/"+str(pin["run"]))
        require(run["head_sha"]==pin["head"],"retained aggregate run differs")
        files=artifact_members(metadata,run)
    for package,entries in sorted(manifest["canonical_package_files"].items()):
        raw_files={}
        for name in sorted(CORE_FILES):
            entry=entries[name]
            raw=files["accepted/"+package+"/"+name] if files is not None else git_blob(entry["git_blob_sha1"],entry["sha256"])
            identity=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
            require(len(raw)==entry["bytes"] and sha(raw)==entry["sha256"]
                    and identity==entry["git_blob_sha1"],"retained accepted member differs")
            raw_files[name]=raw
        record(raw_files,{"retained_manifest":RETAINED_MANIFEST},specs)
        folder=destination/"history/retained17"/package
        folder.mkdir(parents=True)
        for name,raw in raw_files.items(): (folder/name).write_bytes(raw)
    write(destination/"retained-acceptance-input.json",{
        "manifest_blob":RETAINED_MANIFEST,"manifest_sha256":RETAINED_MANIFEST_SHA256,
        "accepted_packages":manifest["accepted_packages"],
        "transport":"digest-checked-original-aggregate-artifact" if files is not None else "exact-retained-git-blobs",
        "acceptance_requires_fresh_canonical_receipt_aggregation":True})
    return set(manifest["accepted_packages"])

def collect(root,destination,requested=None):
    runner,archive,bundle=canonical(root)
    known={stem for _,stem in bundle[1]}
    require(known==set(scheduling.PACKAGES),"planner package universe differs from original archive")
    requested=known if requested is None else set(requested)
    require(requested<=known,"requested package is outside original archive")
    specs={p:runner.specification(archive,[p],bundle) for p in sorted(known)}
    destination.mkdir(parents=True,exist_ok=False)
    retained=seed_retained_receipts(destination,specs)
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
    serial_run={"id":SERIAL_RUN,"run_attempt":1,"head_sha":SERIAL_HEAD,"head_branch":REF.removeprefix("refs/heads/")}
    records.append(record(serial,source_origin(serial_run,159342615915,17759265905,serial),specs))
    seeded.add(17759265905)
    current=int(os.environ.get("GITHUB_RUN_ID","0"))
    inventory=pages("/actions/artifacts","artifacts")
    relevant=[artifact for artifact in inventory if canonical_artifact(artifact)]
    run_ids=set(KNOWN_HEADS)|{artifact["workflow_run"]["id"] for artifact in relevant}
    run_list={key:api("/actions/runs/"+str(key)) for key in sorted(run_ids)}
    for status in scheduling.LIVE_STATUSES:
        for run in pages("/actions/runs?status="+status,"workflow_runs"):
            if run.get("status")!="completed" and scheduling.archive_run(run):
                run_list[run["id"]]=run
    snapshots,progress,unavailable=[],{},[]
    for run_id,run in sorted(run_list.items()):
        require(run.get("repository",{}).get("full_name")==REPO,"run repository differs")
        if run_id in KNOWN_HEADS: require(run["head_sha"]==KNOWN_HEADS[run_id],"original run head differs")
        jobs=pages("/actions/runs/"+str(run_id)+"/jobs","jobs")
        attempt_jobs={run["run_attempt"]:jobs}
        normalized=[]
        for job in jobs:
            package=package_job(run,job)
            if package:
                require(package in known and job["run_id"]==run_id and job["head_sha"]==run["head_sha"],
                        "live job binding differs")
                normalized.append(dict(job,name="Verify "+package))
            else: normalized.append(job)
        snapshots.append((run,normalized))
        artifacts=[artifact for artifact in inventory if artifact["workflow_run"]["id"]==run_id]
        for artifact in artifacts:
            if artifact["id"] in seeded or not canonical_artifact(artifact): continue
            if artifact["expired"]:
                unavailable.append({"artifact_id":artifact["id"],"reason":"expired; no acceptance inferred"})
                continue
            files=canonical_members(artifact_members(artifact,run))
            if not CORE_FILES<=set(files):
                unavailable.append({"artifact_id":artifact["id"],"reason":"incomplete canonical attempt; no acceptance inferred",
                                    "missing_files":sorted(CORE_FILES-set(files))})
                continue
            receipt=json.loads(files["receipt.json"]); chosen=receipt.get("selected_packages",[])
            if len(chosen)!=1 or chosen[0] not in specs or receipt.get("input_fingerprint")!=specs[chosen[0]]["manifest"]["input_fingerprint"]:
                unavailable.append({"artifact_id":artifact["id"],"reason":"different canonical proof-input fingerprint"})
                continue
            package=chosen[0]
            try:
                attempt=artifact_attempt(run,artifact["name"])
            except ValueError as error:
                unavailable.append({"artifact_id":artifact["id"],"reason":str(error)})
                continue
            if attempt not in attempt_jobs:
                attempt_jobs[attempt]=pages("/actions/runs/"+str(run_id)+"/attempts/"+str(attempt)+"/jobs","jobs")
            producing_run=dict(run,run_attempt=attempt)
            matching=[j for j in attempt_jobs[attempt] if package_job(run,j)==package]
            if len(matching)!=1:
                unavailable.append({"artifact_id":artifact["id"],"reason":"canonical artifact lacks one exact producing job"})
                continue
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
                    candidate={"artifact":names[0],"run":producing_run,"manifest_sha256":meta["manifest_sha256"],
                               "bundle_prefix":"progress/","source_kind":"current-canonical-attempt"}
                    previous=progress.get(package,{}).get("run",{})
                    if (run_id,attempt)>(previous.get("id",0),previous.get("run_attempt",0)): progress[package]=candidate
    latest,origins={},{}
    for item in records:
        package,origin=item["package"],item["origin"]
        relative="runs/"+str(origin["run_id"])+"/"+str(origin["run_attempt"])+"/"+str(origin["artifact_id"])+"/"+package
        folder=destination/"history"/relative
        folder.mkdir(parents=True,exist_ok=True)
        for name in CORE_FILES:
            target=folder/name
            require(not target.exists() or target.read_bytes()==item["files"][name],"same origin has conflicting retained bytes")
            target.write_bytes(item["files"][name])
        origins[relative+"/receipt.json"]=origin
        previous=latest.get(package,{}).get("origin",{})
        # Artifacts from a sibling branch may establish acceptance but its branch cache is invisible here.
        if origin["ref"] in {REF,"refs/heads/main"} and (origin["run_id"],origin["run_attempt"])>(previous.get("run_id",0),previous.get("run_attempt",0)):
            latest[package]=item
    write(destination/"receipt-origins.json",origins)
    aggregate_path=destination/"accepted-receipt-audit.json"
    accepted_dir=destination/"accepted"
    code=receipt_selection.select_receipts(runner,archive,destination/"history",accepted_dir,aggregate_path)
    selected=json.loads(aggregate_path.with_name("receipt-selection.json").read_bytes())["selected_receipts"]
    accepted=set(selected)
    for package,relative in selected.items():
        preparation=destination/"history"/Path(relative).with_name("archive-preparation.json")
        (accepted_dir/package/"archive-preparation.json").write_bytes(preparation.read_bytes())
    aggregate=json.loads(aggregate_path.read_bytes())
    missing=sorted(known-accepted)
    errors=(["missing or unverified packages: "+", ".join(missing),
             "verified source union does not equal every Lean member of the ZIP"] if missing else [])
    require(retained<=accepted and aggregate["verified_packages"]==sorted(accepted) and aggregate["errors"]==errors
            and code==(1 if missing else 0),"canonical prior receipt validation failed")
    for package,candidate in RETAINED_PROGRESS.items():
        prior=progress.get(package,{}).get("run",{})
        if (candidate["run"]["id"],candidate["run"]["run_attempt"])>(prior.get("id",0),prior.get("run_attempt",0)):
            progress[package]=candidate
    # A new canonical artifact appearing during this observation requires a fresh pass.
    refreshed=[a for a in pages("/actions/artifacts","artifacts") if canonical_artifact(a)]
    if {a["id"] for a in refreshed}-{a["id"] for a in relevant}:
        raise ValueError("archive evidence changed during observation; repeat before any execution")
    failure_jobs=[job for _,jobs in snapshots for job in jobs]
    plan=scheduling.live_plan(current,getter=api,accepted=accepted,requested=requested,
                              extra_failure_jobs=failure_jobs)
    eligible=plan["eligible_packages"]
    busy=plan["deferred_live_packages"]
    awaiting=plan["deferred_success_awaiting_receipt"]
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
                str(origin["run_attempt"])+origin["cache_key_suffix"]}
        path=destination/"profiles"/(package+".json")
        write(path,profile); diagnostic.load_profile(path,sha(path.read_bytes()))
        profiles[package]={"path":"profiles/"+package+".json","sha256":sha(path.read_bytes()),
                           "input_fingerprint":fingerprint,"progress":progress.get(package)}
    selection={"schema":1,"status":"selection-prepared","source_contract_commit":CONTRACT,
        "archive_sha256":diagnostic.ARCHIVE_SHA256,"accepted_prior_receipts":sorted(accepted),
        "eligible_unaccepted_packages":eligible,"deferred_live_packages":busy,
        "deferred_success_awaiting_receipt":awaiting,"profiles":profiles,"unavailable":unavailable,
        "requested_packages":sorted(requested),"live_plan":plan,
        "observed_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "full_archive_aggregate_status":aggregate["status"],"compiler_invoked":False,
        "source_run_id":current,"source_head_sha":os.environ.get("GITHUB_SHA"),
        "source_run_attempt":int(os.environ.get("GITHUB_RUN_ATTEMPT","0")),
        "accepted_receipt_audit_sha256":sha(aggregate_path.read_bytes()),
        "scheduling_race_scope":"Fresh receipt and live-job observations precede launch; GitHub provides no atomic cross-workflow claim."}
    write(destination/"observation-retries.json",OBSERVATION_RETRIES)
    write(destination/"selection.json",selection)
    write(destination/"observed-jobs.json",[{"run":r,"jobs":j} for r,j in snapshots])
    output({"packages":json.dumps(eligible,separators=(",",":")),"package-count":len(eligible),
            "selection-dir":str(destination),"selection-sha256":sha((destination/"selection.json").read_bytes()),
            "eligible":"true" if eligible else "false"})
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

def unpack_progress_members(files,progress,profile,bundle):
    prefix=progress.get("bundle_prefix","progress/")
    require(prefix=="progress/","unsupported progress bundle prefix")
    raw=files[prefix+"progress-manifest.json"]
    require(sha(raw)==progress["manifest_sha256"],"progress manifest changed")
    manifest=json.loads(raw)
    provenance=manifest.get("provenance",{})
    kind=provenance.get("source_kind","exact-restored-cache")
    require(kind in {"current-canonical-attempt","exact-restored-cache"}
            and kind==progress.get("source_kind","current-canonical-attempt"),"progress origin kind differs")
    binding=manifest.get("binding",{})
    require(binding.get("source_contract_commit")==CONTRACT
            and binding.get("archive_sha256")==diagnostic.ARCHIVE_SHA256
            and binding.get("input_fingerprint")==profile["input_fingerprint"]
            and binding.get("selected_packages")==[profile["package"]],"progress binds different source inputs")
    capture=provenance.get("capture",{})
    origin=progress["run"]
    require(capture.get("run_id")==origin["id"] and capture.get("run_attempt")==origin["run_attempt"]
            and capture.get("head_sha")==origin["head_sha"] and capture.get("repository")==REPO
            and capture.get("ref")=="refs/heads/"+origin["head_branch"],"progress capture identity differs")
    names={"progress-manifest.json","archive-preparation.json","lake-progress.tar.gz"}
    if kind=="current-canonical-attempt":
        names.add("origin-attempt-receipt.json")
    actual={path[len(prefix):] for path in files if path.startswith(prefix)}
    require(actual==names,"progress bundle member set differs from its declared origin kind")
    require(sha(files[prefix+"archive-preparation.json"])==binding["preparation_sha256"],
            "retained preparation bytes differ")
    payload=manifest.get("payload",{})
    require(payload.get("path")=="lake-progress.tar.gz"
            and payload.get("bytes")==len(files[prefix+"lake-progress.tar.gz"])
            and payload.get("sha256")==sha(files[prefix+"lake-progress.tar.gz"]),"progress payload differs")
    if kind=="current-canonical-attempt":
        require(sha(files[prefix+"origin-attempt-receipt.json"])==
                provenance["canonical_attempt"]["receipt_sha256"],"retained attempt receipt differs")
    else:
        cache=provenance.get("cache_restore",{})
        require(cache.get("exact_hit") is True and cache.get("matched_key")==provenance.get("origin",{}).get("cache_key"),
                "cache-derived progress lacks an exact observed restore")
    bundle.mkdir(parents=True,exist_ok=False)
    for name in sorted(names): (bundle/name).write_bytes(files[prefix+name])
    return kind

def materialize(args):
    value,profile,path,data=read_selection(args.selection_dir,args.selection_sha256,args.package)
    progress=profile["progress"]
    values={"profile":str(path),"profile-sha256":profile["sha256"],"fingerprint":data["input_fingerprint"],
            "progress-bundle":"","progress-manifest-sha256":"","has-progress":"false"}
    if progress:
        current=api("/actions/runs/"+str(progress["run"]["id"]))
        require(current["head_sha"]==progress["run"]["head_sha"]
                and current["head_branch"]==progress["run"]["head_branch"],"progress producing run changed")
        artifacts=pages("/actions/runs/"+str(current["id"])+"/artifacts","artifacts")
        matched=[a for a in artifacts if a["id"]==progress["artifact"]["id"]]
        require(len(matched)==1 and all(matched[0].get(k)==progress["artifact"].get(k)
                for k in ("name","digest","size_in_bytes")),"progress artifact changed")
        files=artifact_members(matched[0],current,512*1024**2)
        bundle=args.output/"bundle"
        unpack_progress_members(files,progress,data,bundle)
        values.update({"progress-bundle":str(bundle),"progress-manifest-sha256":progress["manifest_sha256"],"has-progress":"true"})
    output(values)
    return values

def collect_fresh(root,destination,requested=None):
    # These are incomplete read observations, never authorization to execute.
    transient=("archive evidence changed during observation", "incomplete pagination",
               "duplicate paginated identity", "GitHub pagination ended before total_count")
    for attempt in range(1,4):
        try:
            return collect(root,destination,requested)
        except ValueError as error:
            if destination.exists(): write(destination/"observation-retries.json",OBSERVATION_RETRIES)
            if not str(error).startswith(transient) or attempt==3: raise
            retained=destination.with_name(destination.name+".incomplete-"+str(attempt))
            if destination.exists(): destination.rename(retained)
            write(retained/"observation-failure.json",{"status":"incomplete-observation-no-execution",
                  "error":str(error),"attempt":attempt,"compiler_invoked":False})
            time.sleep(5)
    raise AssertionError("unreachable observation retry")


def preserve_attempt(args):
    from archive_progress import pack, validate_stage
    _,profile,_,data=read_selection(args.selection_dir,args.selection_sha256,args.package)
    args.output.mkdir(parents=True,exist_ok=True); receipt=args.work/"receipt.json"
    outcome={"schema":1,"status":"metadata-only-no-canonical-attempt-receipt","verification_claimed":False}
    quiescence = None
    try:
        if getattr(args, "diagnostics_dir", None) is not None:
            from archive_attempt_processes import ensure_quiescent
            validate_stage(types.SimpleNamespace(contract_root=args.contract_root,
                archive=args.contract_root/"calculation/math_v7.zip", work=args.work,
                package=args.package, fingerprint=data["input_fingerprint"]))
            quiescence = ensure_quiescent(args.work, args.diagnostics_dir, args.package,
                data["input_fingerprint"], cancelled=args.attempt_outcome == "cancelled")
            outcome["process_quiescence"] = quiescence
        if receipt.is_file():
            capture={"run_id":int(os.environ["GITHUB_RUN_ID"]),"run_attempt":int(os.environ["GITHUB_RUN_ATTEMPT"]),
                "head_sha":os.environ["GITHUB_SHA"],"repository":REPO,"ref":os.environ["GITHUB_REF"]}
            key="archive-v1-"+args.package+"-"+data["input_fingerprint"]+"-"+str(capture["run_id"])+"-"+str(capture["run_attempt"])+"-diagnostic"
            provenance={"schema":1,"source_kind":"current-canonical-attempt","capture":capture,
                "origin":{"run_id":capture["run_id"],"head_sha":capture["head_sha"],"cache_ref":capture["ref"],"cache_key":key},
                "previous_progress":profile["progress"],"serial_elaboration_requested":True,
                "requested_address_space_limit_gib_per_process":16,"progress_bundle_claims_acceptance":False,
                "process_quiescence":quiescence}
            write(args.output/"provenance.json",provenance)
            result=pack(types.SimpleNamespace(contract_root=args.contract_root,
                archive=args.contract_root/"calculation/math_v7.zip",work=args.work,package=args.package,
                fingerprint=data["input_fingerprint"],provenance_json=args.output/"provenance.json",
                attempt_receipt=receipt,output=args.output/"progress"))
            manifest=(args.output/"progress/progress-manifest.json").read_bytes()
            (args.work/"progress-manifest.json").write_bytes(manifest)
            outcome={"schema":1,"status":"source-bound-progress-preserved","manifest_sha256":sha(manifest),
                     "transport_result":result,"verification_claimed":False,
                     "process_quiescence":quiescence}
    except Exception as error:
        outcome.update(status="metadata-only-progress-preservation-failed",error=str(error))
        raise
    finally:
        write(args.output/"preservation-outcome.json",outcome)
        write(args.work/"progress-preservation.json",outcome)
    if os.environ.get("GITHUB_OUTPUT"):
        safe = (outcome["status"] == "source-bound-progress-preserved" and quiescence is not None)
        with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
            print("cache-safe=" + ("true" if safe else "false"), file=stream)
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
    parser.add_argument("--diagnostics-dir",type=Path)
    parser.add_argument("--attempt-outcome",choices=("success","failure","cancelled"))
    parser.add_argument("--requested-package",choices=scheduling.PACKAGES,action="append")
    args=parser.parse_args()
    require(bool(args.diagnostics_dir) == bool(args.attempt_outcome),
            "process-safe preservation requires diagnostic directory and exact step outcome together")
    require(not args.diagnostics_dir or args.phase == "preserve",
            "process controls apply only to current-attempt preservation")
    require(os.environ.get("GITHUB_REPOSITORY")==REPO and os.environ.get("GITHUB_REF")==REF,
            "continuation requires original cache-owning repository/branch")
    if args.phase in ("plan","aggregate"):
        require(args.contract_root is not None,"canonical checkout required")
        value=collect_fresh(args.contract_root.resolve(),args.output.resolve(),args.requested_package)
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
