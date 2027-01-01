#!/usr/bin/env python3
"""Recover one public source-observation artifact into immutable Git blobs."""
import argparse, base64, hashlib, io, json, os, resource, signal, stat, sys, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path

REPOSITORY="taco-jpg/p196-algorithm"
API="https://api.github.com/repos/"+REPOSITORY
ORIGINAL={"run":53074825739,"attempt":1,"job":164350570940,
          "head":"eac5c79511fec992d0809137305eec276a08f094",
          "artifact":18375791501,"name":"p196-resume-source-53074825739-1",
          "bytes":1374980,"sha256":"580d2c5e61ff16e2ea2139cca6b68f698e2d6ed27c64bec26408cb9912353d1b"}
SELECTED=("observed-current-inputs-before.json","observed-current-graph-and-weights.json",
          "observed-current-four-plan.json","observed-current-shared-plan.json",
          "owned-cases.json","shared-owned-cases.json","resume-owned-cases.json",
          "execution.json","source-probe-failure.json","source-probe-error.txt")
MAX_MEMBER,MAX_TOTAL,MAX_MEMBERS=16777216,67108864,256
EVIDENCE=None
CREATED={}
JOURNAL={"original_LOG_requests_by_this_job":0,"original_ZIP_requests":0,
         "signed_download_requests":0,"remote_ref_writes":0,"native_acceptance":False}

def need(value,label):
    if not value:
        raise ValueError(label)

def encoded(value):
    return (json.dumps(value,sort_keys=True,separators=(",",":"))+"\n").encode()

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def save(name,raw):
    path=EVIDENCE/name
    need(not path.exists(),"One owned output")
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as out:
        out.write(raw)
    need(path.read_bytes()==raw,"Complete owned output inverse")

def journal():
    raw=encoded(JOURNAL)
    path=EVIDENCE/"request-journal.json"
    path.write_bytes(raw)
    need(path.read_bytes()==raw,"Complete request journal")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        return None

OPENER=urllib.request.build_opener(NoRedirect())

def request(url,limit,*,method="GET",payload=None,auth=False,redirect=False):
    parsed=urllib.parse.urlsplit(url)
    need(parsed.scheme=="https" and not parsed.username and not parsed.password,"HTTPS-only provider")
    if auth:
        need(parsed.netloc=="api.github.com" and url.startswith(API+"/"),"Token only to exact repository API")
    headers={"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
             "User-Agent":"p196-public-evidence-custody"}
    if auth:
        headers["Authorization"]="Bearer "+os.environ["P196_EVIDENCE_TOKEN"]
    if payload is not None:
        headers["Content-Type"]="application/json"
    req=urllib.request.Request(url,data=payload,headers=headers,method=method)
    try:
        response=OPENER.open(req,timeout=90)
    except urllib.error.HTTPError as error:
        if redirect and error.code in (301,302,303,307,308):
            location=error.headers.get("Location")
            error.close()
            need(isinstance(location,str),"Complete signed redirect")
            return None,location
        error.close()
        raise RuntimeError("Exact repository API request failed") from None
    with response:
        need(response.status==200 or method=="POST" and response.status==201,"Successful API status")
        raw=response.read(limit+1)
        need(len(raw)<=limit,"Bounded complete provider bytes")
        return raw,None

def api_json(path,label):
    raw,redirect=request(API+path,131072,auth=True)
    need(redirect is None,"No API metadata redirect")
    value=json.loads(raw)
    save("providers/"+label+".json",raw)
    return value,raw

def ordinary_member(info):
    name=info.filename
    need(isinstance(name,str) and name and "\0" not in name and "\\" not in name
         and not name.startswith("/") and ":" not in name,"Safe archive name")
    need(all(p not in ("",".","..") for p in name.rstrip("/").split("/")),"Safe archive components")
    need(not info.flag_bits&1 and info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),
         "Ordinary unencrypted compression")
    mode=info.external_attr>>16
    need(stat.S_IFMT(mode) in (0,stat.S_IFREG,stat.S_IFDIR),"No links or special files")
    need(0<=info.file_size<=MAX_MEMBER,"Bounded member")
    if info.is_dir():
        need(info.file_size==0,"Empty directory entry")
    return name

def decode_archive(raw):
    selected,inventory,seen={},[],set()
    total=0
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos=archive.infolist()
        need(0<len(infos)<=MAX_MEMBERS,"Bounded complete member domain")
        for info in infos:
            name=ordinary_member(info)
            need(name not in seen,"No duplicate member")
            seen.add(name)
            total+=info.file_size
            need(total<=MAX_TOTAL,"Bounded expanded archive")
            if info.is_dir():
                inventory.append({"path":name,"directory":True,"bytes":0,"crc32":info.CRC})
                continue
            sha=hashlib.sha256()
            git=hashlib.sha1(b"blob "+str(info.file_size).encode()+b"\0")
            chunks=[] if name in SELECTED else None
            amount=0
            with archive.open(info,"r") as member:
                while True:
                    block=member.read(1048576)
                    if not block:
                        break
                    amount+=len(block)
                    need(amount<=info.file_size,"Exact expanded size")
                    sha.update(block);git.update(block)
                    if chunks is not None:
                        chunks.append(block)
            need(amount==info.file_size,"Complete member including CRC")
            identity={"bytes":amount,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
            inventory.append({"path":name,"directory":False,"identity":identity,
                              "crc32":info.CRC,"compressed_bytes":info.compress_size})
            if chunks is not None:
                body=b"".join(chunks)
                need(pin(body)==identity,"Whole selected member")
                body.decode("utf-8","strict")
                selected[name]=body
    need(set(selected)==set(SELECTED),"Complete selected observation domain")
    return selected,inventory,total

def post_blob(role,raw,binary=False):
    identity=pin(raw)
    body={"content":base64.b64encode(raw).decode("ascii") if binary else raw.decode("utf-8","strict"),
          "encoding":"base64" if binary else "utf-8"}
    reply,redirect=request(API+"/git/blobs",131072,method="POST",payload=encoded(body),auth=True)
    need(redirect is None and json.loads(reply).get("sha")==identity["git_blob"],"Immutable blob acknowledgement")
    save("blob-acknowledgements/"+str(len(CREATED)).zfill(3)+".json",reply)
    CREATED[role]=identity
    return identity

def main():
    global EVIDENCE
    parser=argparse.ArgumentParser()
    parser.add_argument("--evidence",required=True)
    args=parser.parse_args()
    need(os.environ.get("GITHUB_REPOSITORY")==REPOSITORY,"Exact repository")
    need(os.environ.get("GITHUB_REF")=="refs/heads/organization/synthetic-migration-fixtures-01","Exact isolated branch")
    need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and os.environ.get("GITHUB_RUN_NUMBER")=="1",
         "Single original custody activation")
    need(os.environ.get("GITHUB_WORKFLOW")=="Recover retained source observations","Exact selected workflow")
    EVIDENCE=Path(args.evidence)
    need(not EVIDENCE.exists(),"Fresh owned evidence directory")
    EVIDENCE.mkdir(mode=0o700,parents=False)
    journal()
    metadata,metadata_raw=api_json("/actions/artifacts/"+str(ORIGINAL["artifact"]),"original-artifact")
    need(type(metadata.get("id")) is int and metadata["id"]==ORIGINAL["artifact"]
         and metadata.get("name")==ORIGINAL["name"] and metadata.get("expired") is False
         and type(metadata.get("size_in_bytes")) is int and metadata["size_in_bytes"]==ORIGINAL["bytes"]
         and metadata.get("digest")=="sha256:"+ORIGINAL["sha256"],"Exact original artifact metadata")
    wr=metadata.get("workflow_run",{})
    need(type(wr.get("id")) is int and wr["id"]==ORIGINAL["run"] and wr.get("head_sha")==ORIGINAL["head"]
         and wr.get("repository_id")==1417407400 and wr.get("head_repository_id")==1417407400,
         "Exact original producer repository and head")
    job,job_raw=api_json("/actions/jobs/"+str(ORIGINAL["job"]),"original-job")
    need(job.get("id")==ORIGINAL["job"] and job.get("run_id")==ORIGINAL["run"]
         and job.get("run_attempt")==ORIGINAL["attempt"] and job.get("head_sha")==ORIGINAL["head"]
         and job.get("name")=="source" and job.get("status")=="completed" and job.get("conclusion")=="failure",
         "Preserve exact failed original job")
    JOURNAL["original_ZIP_requests"]=1
    journal()
    raw,location=request(API+"/actions/artifacts/"+str(ORIGINAL["artifact"])+"/zip",
                         ORIGINAL["bytes"],auth=True,redirect=True)
    if location is not None:
        url=urllib.parse.urlsplit(location)
        need(url.scheme=="https" and not url.username and not url.password and isinstance(url.hostname,str)
             and (url.hostname.endswith(".blob.core.windows.net") or url.hostname.endswith(".actions.githubusercontent.com")
                  or url.hostname.endswith(".githubusercontent.com")),"Authorized signed artifact host")
        JOURNAL["signed_download_requests"]=1
        JOURNAL["signed_download_host"]=url.hostname
        journal()
        raw,next_location=request(location,ORIGINAL["bytes"],auth=False)
        need(next_location is None,"No further artifact redirect")
    need(len(raw)==ORIGINAL["bytes"] and hashlib.sha256(raw).hexdigest()==ORIGINAL["sha256"],"Whole original ZIP identity")
    save("original.zip",raw)
    selected,inventory,total=decode_archive(raw)
    save("complete-member-inventory.json",encoded({"members":inventory,"expanded_bytes":total,"all_file_CRCs_read":True}))
    for name,body in selected.items():
        save("selected/"+name,body)
    failure=json.loads(selected["source-probe-failure.json"])
    need(failure.get("status")=="FAILED_SOURCE_ONLY" and failure.get("native_execution") is False,
         "Original refusal remains failed")
    counts=[]
    for name,expected in (("owned-cases.json",25),("shared-owned-cases.json",40),("resume-owned-cases.json",40)):
        value=json.loads(selected[name])
        need(value.get("status")=="PASSED" and value.get("ran")==expected and value.get("expected")==expected
             and value.get("errors")==[] and value.get("failures")==[] and value.get("skipped")==[],
             "Complete successful fixture evidence")
        counts.append(expected)
    post_blob("original.zip",raw,binary=True)
    post_blob("providers/original-artifact.json",metadata_raw)
    post_blob("providers/original-job.json",job_raw)
    for name,body in selected.items():
        post_blob("selected/"+name,body)
    post_blob("complete-member-inventory.json",(EVIDENCE/"complete-member-inventory.json").read_bytes())
    receipt={"schema":"p196.public-source-observation.immutable-custody.v1",
             "status":"RECOVERED_COMPLETE_FAILED_SOURCE_OBSERVATIONS_ONLY","original":ORIGINAL,
             "custody_source":pin(Path(__file__).read_bytes()),
             "custody_provider":{name:os.environ.get(name) for name in ("GITHUB_REPOSITORY","GITHUB_REF","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_RUN_NUMBER","GITHUB_JOB","GITHUB_WORKFLOW")},
             "original_archive":pin(raw),"members":len(inventory),"expanded_bytes":total,
             "all_file_CRCs_read":True,"selected_files":len(selected),"successful_fixture_counts":counts,
             "observed_source_snapshot":"6545bea5706f32225661da93caa4b82feffca26d",
             "original_failure":failure,"created_immutable_blobs":dict(CREATED),
             "journal":dict(JOURNAL),"source_guard_satisfied":False,"original_prefix_admission":False,
             "native_acceptance":False,"main_publication":False}
    receipt_raw=encoded(receipt)
    save("custody.json",receipt_raw)
    receipt_pin=post_blob("custody.json",receipt_raw)
    print("P196_SOURCE_OBSERVATION_CUSTODY "+json.dumps({"receipt":receipt_pin,"original":ORIGINAL,
          "selected_files":len(selected),"immutable_blob_writes":len(CREATED),"remote_ref_writes":0,
          "native_acceptance":False},sort_keys=True),flush=True)

if __name__=="__main__":
    resource.setrlimit(resource.RLIMIT_CPU,(300,300))
    resource.setrlimit(resource.RLIMIT_AS,(2147483648,2147483648))
    signal.alarm(600)
    try:
        main()
    except BaseException as error:
        if EVIDENCE is not None and EVIDENCE.exists():
            (EVIDENCE/"failure.json").write_bytes(encoded({"schema":"p196.public-source-observation.custody-failure.v1",
                "error_type":type(error).__name__,"journal":JOURNAL,"created_immutable_blobs":CREATED,
                "native_acceptance":False,"remote_ref_writes":0}))
        print("P196_SOURCE_OBSERVATION_CUSTODY_FAILED "+type(error).__name__,file=sys.stderr,flush=True)
        raise SystemExit(1)
