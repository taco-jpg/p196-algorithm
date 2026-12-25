#!/usr/bin/env python3
"""Complete custody from pinned existing Git bytes. No artifact requests or proof commands."""
from pathlib import Path, PurePosixPath
import base64, binascii, hashlib, io, json, os, re, stat, subprocess
import sys, time, urllib.error, urllib.parse, urllib.request, zipfile
from expected_head_hook import check_update

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/serotine95-classifier-custody-20261224"
REMOTE_REF = "refs/heads/"+BRANCH
GIT_URL = "https://github.com/"+REPO+".git"
API = "https://api.github.com/repos/"+REPO
PACKET = "research/checkpoints/serotine95-fourth-producers4-gate/transport-classifier-existing-bytes"
REQUEST_PATH = PACKET+"/REQUEST.json"
WORKFLOW = ".github/workflows/research-serotine95-classifier-archive.yml"
TEMPLATE = PACKET+"/research-serotine95-classifier-archive.yml.txt"
CARRIER = "research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51800149642-1/original-byte-carrier"
ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
ORIGINAL = {
    "run_id":51800149642,"run_attempt":1,"job_id":160141239906,
    "head_sha":"738ac8f704dc5c5f45a91f923ffa65089fc9e73d","conclusion":"failure",
    "artifact_id":17855270025,"artifact_bytes":38850129,
    "artifact_sha256":"36b623324f37cef4a7f536b7e09a8e0b9e1802b8b2101cf14b610090bfeeea99",
    "metadata_checkpoint":"84f0bb76a236987ea133a2d2f3dcc5718c83bb87"
}
EXISTING = {
    "commit": "7ef7ef42e155877f11474d04679b33812cf4ab84",
    "prefix": "research/checkpoints/serotine95-fourth-producers4-gate/evidence/run-51800149642-1/partial-original-byte-carrier",
    "original_transport_run": 51814156524,
    "entry_count": 134,
    "unique_blob_count": 120,
    "zip_chunk_count": 19,
    "zip_git_blob": "d58eff923e8339d30bda21052b97fac2cf1bf1d0",
    "recovery_status": {
        "bytes": 41933,
        "sha256": "e94ad3c0bcbab055150d3df2460e6229421d06b9a02ca9642e7ba4fb1057156b",
        "git_blob": "455774344eae6d51964cc0551fabd2cf3ee3a745"
    },
    "chunk_map": {
        "bytes": 5804,
        "sha256": "3f08e1f7b8bc8d7aaf2a62caa67ee568ebdc39fe61d14e7d05a38b21ac1a9478",
        "git_blob": "cd1f654742da48545b0042ae9970768f169ae3de"
    },
    "acquisition_receipt": {
        "bytes": 1468,
        "sha256": "42235597514bc2a0cd9239e370a71f6fbfa9c8d7ec1ba4567241bfadadc89aeb",
        "git_blob": "74c4c39f1ead7cff89e1621d0eba42c34e055c4d",
        "local_file": "inputs/ORIGINAL_ACQUISITION_RECEIPT.json"
    },
    "partial_blob_map": {
        "bytes": 41690,
        "sha256": "144914854e5f91fc65360272181f6cd28551ccf47a28d130d7a3eef8f14b6f30",
        "git_blob": "3ec95a396ede7527a1f6ad4a9a1cca443bbc2a98",
        "local_file": "inputs/ORIGINAL_PARTIAL_BLOBS.json"
    }
}
MAX_ARCHIVE=64*1024**2
MAX_MEMBER=64*1024**2
MAX_TOTAL=256*1024**2
MAX_MEMBERS=240
MAX_FILES=280
MAX_API=16*1024**2
CHUNK=2*1024**2
BUDGET=1200

class Stop(Exception):
    pass

def need(ok,code):
    if not ok: raise Stop(code)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def json_bytes(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()

def safe_rel(value):
    need(isinstance(value,str) and 0<len(value.encode("utf-8"))<=512,"INVALID_PATH_LENGTH")
    need("\\" not in value and all(ord(c)>=32 and ord(c)!=127 for c in value),"INVALID_PATH_CHARACTER")
    p=PurePosixPath(value)
    need(not p.is_absolute() and str(p)==value,"NONCANONICAL_PATH")
    need(bool(p.parts) and all(x not in ("",".","..") and x.casefold()!=".git" for x in p.parts),"UNSAFE_PATH_COMPONENT")
    return p

def hex_id(value,length):
    return isinstance(value,str) and re.fullmatch("[0-9a-f]{"+str(length)+"}",value) is not None

def validate_request(value):
    need(value.get("schema")=="p196-r95-existing-original-byte-completion-request-v1","REQUEST_SCHEMA")
    need(value.get("status")=="FROZEN" and value.get("root_control_review")=="PASS","UNFROZEN_REQUEST")
    need(value.get("repository")==REPO and value.get("branch")==BRANCH,"REQUEST_REPOSITORY_OR_BRANCH")
    need(value.get("original")==ORIGINAL,"ORIGINAL_IDENTITY_CHANGED")
    need(value.get("carrier_prefix")==CARRIER and value.get("workflow")==WORKFLOW,"WRITE_SCOPE_CHANGED")
    need(value.get("existing")==EXISTING,"EXISTING_BYTE_IDENTITY_CHANGED")
    need(value.get("proof_native_commands")==0 and value.get("artifact_download_attempts")==0
        and value.get("original_artifact_requests")==0,"EXECUTION_SCOPE_CHANGED")
    need(value.get("publish_mode")=="expected-head-nonforce-single-ref","PUBLICATION_MODE_CHANGED")
    need(hex_id(value.get("expected_activation_parent_sha"),40),"MISSING_ACTIVATION_PARENT")
    for key in ("controller_sha256","hook_sha256","workflow_sha256"):
        need(hex_id(value.get(key),64),"MISSING_CONTROL_PIN")
    return value

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        return None

class Export:
    def __init__(self):
        self.started=time.monotonic()
        self.token=os.environ.get("GITHUB_TOKEN","")
        need(bool(self.token),"MISSING_TOKEN")
        self.stage="preflight"
        self.out=Path(os.environ["RUNNER_TEMP"])/"r95-classifier-original-carrier"
        self.out.mkdir(parents=True,exist_ok=True)
        self.entries={}
        self.created={}
        self.metadata={}
        self.carrier_sha=None
        self.receipt={"schema":"p196-original-byte-carrier-receipt-v1","status":"IN_PROGRESS",
            "original":ORIGINAL,"carrier_prefix":CARRIER,"proof_native_commands":0,
            "artifact_download_attempts":0,"mathematical_acceptance":None,
            "ref_update_status":"NOT_ATTEMPTED"}
        self.opener=urllib.request.build_opener(NoRedirect())
        self.write_receipt()

    def remaining(self):
        remaining=BUDGET-(time.monotonic()-self.started)
        need(remaining>0,"ARCHIVAL_BUDGET_EXHAUSTED")
        return max(1,min(45,remaining))

    def write_receipt(self):
        self.receipt["stage"]=self.stage
        self.receipt["created_git_blob_count"]=len(self.created)
        self.receipt["elapsed_seconds"]=round(time.monotonic()-self.started,3)
        (self.out/"RECEIPT.json").write_bytes(json_bytes(self.receipt))
        (self.out/"PARTIAL_BLOBS.json").write_bytes(json_bytes({
            "status":"TRANSPORT_INVENTORY_ONLY","mathematical_acceptance":None,
            "original":ORIGINAL,"created":self.entries}))

    def headers(self):
        return {"Authorization":"Bearer "+self.token,"Accept":"application/vnd.github+json",
            "X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-fixed-original-byte-archive"}

    def api(self,method,path,body=None,allow404=False):
        need(path.startswith("/") and not path.startswith("//"),"INVALID_API_PATH")
        need(path.startswith(("/git/","/compare/","/contents/")),"RECOVERY_GIT_API_ONLY")
        if method=="POST":
            need(path in ("/git/blobs","/git/trees","/git/commits"),"UNAUTHORIZED_API_MUTATION")
        else:
            need(method=="GET","UNAUTHORIZED_API_METHOD")
        data=None if body is None else json_bytes(body)
        headers=self.headers()
        if data is not None: headers["Content-Type"]="application/json"
        request=urllib.request.Request(API+path,data=data,headers=headers,method=method)
        try:
            with self.opener.open(request,timeout=self.remaining()) as response:
                raw=response.read(MAX_API+1)
                need(len(raw)<=MAX_API,"API_RESPONSE_TOO_LARGE")
        except urllib.error.HTTPError as error:
            if allow404 and error.code==404: return None,None
            raise Stop("API_HTTP_"+str(error.code)) from None
        except urllib.error.URLError:
            raise Stop("API_NETWORK_ERROR") from None
        try:
            return json.loads(raw),raw
        except (ValueError,UnicodeError):
            raise Stop("INVALID_API_JSON") from None

    def blob(self,path,data,role):
        safe_rel(path)
        need(path not in self.entries,"DUPLICATE_CARRIER_PATH")
        need(len(self.entries)<MAX_FILES,"CARRIER_FILE_LIMIT")
        digest=git_blob(data)
        if digest not in self.created and digest not in getattr(self,"existing_verified_blobs",{}):
            value,_=self.api("POST","/git/blobs",{
                "encoding":"base64","content":base64.b64encode(data).decode("ascii")})
            need(value.get("sha")==digest,"CREATED_BLOB_IDENTITY_MISMATCH")
            self.created[digest]=True
        self.entries[path]={"git_blob":digest,"bytes":len(data),"sha256":sha(data),"role":role}
        self.write_receipt()
        return digest


    def git_environment(self,authenticated=False):
        env={key:os.environ[key] for key in ("PATH","RUNNER_TEMP","LANG","LC_ALL") if key in os.environ}
        env.update({"GIT_TERMINAL_PROMPT":"0","GIT_CONFIG_NOSYSTEM":"1",
            "GIT_CONFIG_GLOBAL":os.devnull,"GIT_CONFIG_SYSTEM":os.devnull,
            "GIT_TRACE":"0","GIT_TRACE_CURL":"0","GIT_CURL_VERBOSE":"0"})
        if authenticated:
            credential=base64.b64encode(("x-access-token:"+self.token).encode()).decode("ascii")
            env.update({"GIT_CONFIG_COUNT":"2","GIT_CONFIG_KEY_0":"http.https://github.com/.extraheader",
                "GIT_CONFIG_VALUE_0":"AUTHORIZATION: basic "+credential,
                "GIT_CONFIG_KEY_1":"http.followRedirects","GIT_CONFIG_VALUE_1":"false"})
        return env

    def git(self,args,name,env=None):
        need(args and args[0] in ("rev-parse","fetch","push","-c"),"GIT_COMMAND_OUTSIDE_SCOPE")
        need(not any(x.startswith("--force") or x=="--no-verify" or x.startswith("+") for x in args),
            "FORCED_OR_UNGUARDED_PUSH_FORBIDDEN")
        try:
            result=subprocess.run(["git","-C",str(ROOT),*args],env=env or self.git_environment(),
                stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=self.remaining(),check=False)
        except subprocess.TimeoutExpired:
            raise Stop("GIT_"+name.upper()+"_TIMEOUT") from None
        raw=result.stdout
        for secret in (self.token,base64.b64encode(("x-access-token:"+self.token).encode()).decode("ascii")):
            raw=raw.replace(secret.encode(),b"[REDACTED]")
        need(len(raw)<=1024**2,"GIT_METADATA_LOG_TOO_LARGE")
        (self.out/(name+".log")).write_bytes(raw)
        if result.returncode:
            self.receipt["git_failure"]={"command":name,"returncode":result.returncode,
                "log":name+".log","bytes":len(raw),"sha256":sha(raw)}
            self.write_receipt()
            raise Stop("GIT_"+name.upper()+"_FAILED")
        return raw

    def preflight(self):
        self.request=validate_request(json.loads((ROOT/REQUEST_PATH).read_bytes()))
        need(os.environ.get("GITHUB_ACTIONS")=="true","NOT_GITHUB_ACTIONS")
        need(os.environ.get("GITHUB_REPOSITORY")==REPO,"WRONG_RUNTIME_REPOSITORY")
        need(os.environ.get("GITHUB_EVENT_NAME")=="push","ONLY_FROZEN_PUSH_ALLOWED")
        need(os.environ.get("GITHUB_REF")==REMOTE_REF,"WRONG_RUNTIME_REF")
        need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","ARCHIVAL_RETRY_NOT_AUTHORIZED")
        need(bool(os.environ.get("GITHUB_OUTPUT")),"MISSING_OUTPUT_FILE")
        self.activation=os.environ.get("GITHUB_SHA")
        need(hex_id(self.activation,40) and self.activation!=ORIGINAL["head_sha"],"BAD_ACTIVATION_SHA")
        need(self.git(["rev-parse","HEAD"],"local-head").decode().strip()==self.activation,"CHECKOUT_HEAD_MISMATCH")
        controls={"controller_sha256":HERE/"archive_original.py",
            "hook_sha256":HERE/"expected_head_hook.py","workflow_sha256":ROOT/TEMPLATE}
        for key,path in controls.items():
            need(sha(path.read_bytes())==self.request[key],"CONTROL_IDENTITY_MISMATCH_"+key)
        need((ROOT/WORKFLOW).read_bytes()==(ROOT/TEMPLATE).read_bytes(),"ACTIVE_WORKFLOW_CHANGED")
        workflows=ROOT/".github/workflows"
        inactive=workflows/"research-serotine95-metadata.yml"
        allowed={Path(WORKFLOW).name}
        if inactive.is_file():
            need(sha(inactive.read_bytes())=="f27d485f791daf432b5fbc65e3069a34bd0287feef3be8b8fcd27c9e679a9ff1","INACTIVE_METADATA_WORKFLOW_CHANGED")
            allowed.add(inactive.name)
        active={p.name for p in workflows.glob("research-serotine95-*.yml")}
        need(active==allowed,"OTHER_SEROTINE95_WORKFLOW_NOT_RETIRED")
        value,raw=self.api("GET","/git/commits/"+self.activation)
        need(value.get("sha")==self.activation,"ACTIVATION_COMMIT_IDENTITY")
        need([p["sha"] for p in value.get("parents",[])]==[self.request["expected_activation_parent_sha"]],
            "ACTIVATION_PARENT_MISMATCH")
        self.activation_tree=value["tree"]["sha"]
        self.metadata["activation-commit.json"]=raw
        value,_=self.api("GET","/compare/"+self.request["expected_activation_parent_sha"]+"..."+self.activation)
        need(value.get("ahead_by")==1 and value.get("behind_by")==0,"ACTIVATION_NOT_SINGLE_CHILD")
        files=value.get("files",[])
        need({p["filename"] for p in files}=={REQUEST_PATH,WORKFLOW} and len(files)==2,"ACTIVATION_DIFF_NOT_FROZEN")
        value,_=self.api("GET","/contents/"+CARRIER+"?ref="+self.activation,allow404=True)
        need(value is None,"CARRIER_ALREADY_EXISTS")
        self.receipt.update({"archival_run_id":int(os.environ["GITHUB_RUN_ID"]),
            "archival_run_attempt":1,"expected_activation_head":self.activation,
            "expected_activation_parent":self.request["expected_activation_parent_sha"]})
        self.write_receipt()

    def read_pinned_local(self,relative,pin):
        self.remaining()
        safe_rel(relative)
        need(isinstance(pin,dict) and type(pin.get("bytes")) is int
            and 0<=pin["bytes"]<=MAX_MEMBER
            and hex_id(pin.get("sha256"),64) and hex_id(pin.get("git_blob"),40),
            "INVALID_EXISTING_FILE_PIN")
        path=ROOT
        for part in PurePosixPath(relative).parts:
            path=path/part
            need(not path.is_symlink(),"EXISTING_PATH_SYMLINK")
        need(path.is_file() and path.stat().st_size==pin["bytes"],"EXISTING_FILE_SIZE")
        with path.open("rb") as stream:
            data=stream.read(MAX_MEMBER+1)
        need(len(data)==pin["bytes"] and sha(data)==pin["sha256"]
            and git_blob(data)==pin["git_blob"],"EXISTING_FILE_IDENTITY")
        return data

    def restore_existing_archive(self):
        self.stage="verify-existing-original-checkout"
        prior_raw=self.read_pinned_local(PACKET+"/"+EXISTING["acquisition_receipt"]["local_file"],
            EXISTING["acquisition_receipt"])
        partial_raw=self.read_pinned_local(PACKET+"/"+EXISTING["partial_blob_map"]["local_file"],
            EXISTING["partial_blob_map"])
        status_raw=self.read_pinned_local(EXISTING["prefix"]+"/RECOVERY_STATUS.json",
            EXISTING["recovery_status"])
        prior=json.loads(prior_raw)
        partial=json.loads(partial_raw)
        status=json.loads(status_raw)
        need(prior.get("schema")=="p196-original-byte-carrier-receipt-v1"
            and prior.get("status")=="ARCHIVAL_FAILED"
            and prior.get("stage")=="verify-and-preserve-original-members"
            and prior.get("error")=="RemoteDisconnected"
            and prior.get("carrier_commit") is None,"ORIGINAL_FAILURE_PHASE_CHANGED")
        need(prior.get("original")==ORIGINAL and partial.get("original")==ORIGINAL,
            "EXISTING_ORIGINAL_IDENTITY")
        need(prior.get("archival_run_id")==EXISTING["original_transport_run"]
            and prior.get("artifact_download_attempts")==1
            and prior.get("original_zip_verified") is True
            and prior.get("original_archive_bytes")==ORIGINAL["artifact_bytes"]
            and prior.get("original_archive_sha256")==ORIGINAL["artifact_sha256"]
            and prior.get("original_zip_git_blob")==EXISTING["zip_git_blob"]
            and prior.get("original_zip_chunk_count")==EXISTING["zip_chunk_count"]
            and prior.get("proof_native_commands")==0
            and prior.get("mathematical_acceptance") is None,"ORIGINAL_ACQUISITION_BINDING")
        need(partial.get("status")=="TRANSPORT_INVENTORY_ONLY"
            and partial.get("mathematical_acceptance") is None,
            "PARTIAL_INVENTORY_STATUS")
        records=partial.get("created")
        need(isinstance(records,dict) and len(records)==EXISTING["entry_count"],
            "PARTIAL_ENTRY_COUNT")
        need(status.get("schema")=="p196-existing-original-blob-preservation-v1"
            and status.get("status")=="PARTIAL_TRANSPORT_ONLY_NO_NEW_MATHEMATICAL_ACCEPTANCE"
            and status.get("original_run")==ORIGINAL["run_id"]
            and status.get("original_job")==ORIGINAL["job_id"]
            and status.get("original_transport_run")==EXISTING["original_transport_run"]
            and status.get("partial_entries")==records,"PINNED_RECOVERY_STATUS")
        source,source_raw=self.api("GET","/git/commits/"+EXISTING["commit"])
        need(source.get("sha")==EXISTING["commit"],"EXISTING_SOURCE_COMMIT")
        ancestry,ancestry_raw=self.api("GET","/compare/"+EXISTING["commit"]+"..."+self.activation)
        need(ancestry.get("status") in ("ahead","identical")
            and ancestry.get("behind_by")==0
            and ancestry.get("merge_base_commit",{}).get("sha")==EXISTING["commit"],
            "EXISTING_SOURCE_NOT_ANCESTOR")
        expected_roles={"original-artifact.zip":"unchanged-original-artifact-zip",
            "archive_parts/CHUNKS.json":"transport-chunk-map"}
        chunk_paths={"archive_parts/part-"+str(i).zfill(4)+".bin"
            for i in range(EXISTING["zip_chunk_count"])}
        members={name for name in records if name.startswith("members/")}
        need(set(records)==set(expected_roles)|chunk_paths|members
            and len(members)==113,"EXISTING_ENTRY_ROLES")
        self.existing_verified_blobs={}
        archive=None
        chunk_raw=None
        for path,pin in sorted(records.items()):
            role=expected_roles.get(path)
            if role is None:
                role="unchanged-consecutive-original-zip-bytes" if path in chunk_paths else "unchanged-original-zip-member"
            need(pin.get("role")==role,"EXISTING_ENTRY_ROLE")
            data=self.read_pinned_local(EXISTING["prefix"]+"/"+path,pin)
            self.existing_verified_blobs[pin["git_blob"]]=True
            if path=="original-artifact.zip":
                archive=data
            if path=="archive_parts/CHUNKS.json":
                chunk_raw=data
        need(len(self.existing_verified_blobs)==EXISTING["unique_blob_count"]
            and prior.get("created_git_blob_count")==len(self.existing_verified_blobs),
            "EXISTING_UNIQUE_BLOB_COUNT")
        need(archive is not None and len(archive)==ORIGINAL["artifact_bytes"]
            and sha(archive)==ORIGINAL["artifact_sha256"]
            and git_blob(archive)==EXISTING["zip_git_blob"],"EXISTING_ZIP_IDENTITY")
        need(chunk_raw is not None
            and len(chunk_raw)==EXISTING["chunk_map"]["bytes"]
            and sha(chunk_raw)==EXISTING["chunk_map"]["sha256"]
            and git_blob(chunk_raw)==EXISTING["chunk_map"]["git_blob"],
            "EXISTING_CHUNK_MAP_IDENTITY")
        chunks=json.loads(chunk_raw)
        need(chunks.get("schema")=="p196-exact-consecutive-zip-chunks-v1"
            and chunks.get("original")==ORIGINAL
            and chunks.get("original_zip_git_blob")==EXISTING["zip_git_blob"]
            and chunks.get("bytes")==ORIGINAL["artifact_bytes"]
            and chunks.get("sha256")==ORIGINAL["artifact_sha256"]
            and isinstance(chunks.get("chunks"),list)
            and len(chunks["chunks"])==EXISTING["zip_chunk_count"],
            "EXISTING_CHUNK_MAP_BINDING")
        offset=0
        for index,part in enumerate(chunks["chunks"]):
            path="archive_parts/part-"+str(index).zfill(4)+".bin"
            size=min(CHUNK,len(archive)-offset)
            data=archive[offset:offset+size]
            need(part.get("index")==index and part.get("offset")==offset
                and part.get("path")==path and part.get("bytes")==size
                and part.get("sha256")==sha(data) and part.get("git_blob")==git_blob(data),
                "EXISTING_CHUNK_COVERAGE")
            need(all(records[path][key]==part[key] for key in ("bytes","sha256","git_blob")),
                "EXISTING_CHUNK_PARTIAL_BINDING")
            offset+=size
        need(offset==len(archive),"EXISTING_CHUNKS_INCOMPLETE")
        self.metadata["original-acquisition-receipt.json"]=prior_raw
        self.metadata["original-partial-blobs.json"]=partial_raw
        self.metadata["existing-source-recovery-status.json"]=status_raw
        self.metadata["existing-source-commit.json"]=source_raw
        self.metadata["existing-source-ancestry.json"]=ancestry_raw
        self.receipt.update({"original_zip_verified":True,
            "original_archive_bytes":len(archive),"original_archive_sha256":sha(archive),
            "original_zip_git_blob":EXISTING["zip_git_blob"],
            "original_zip_chunk_count":EXISTING["zip_chunk_count"],
            "recovery_existing_entry_count":len(records),
            "recovery_existing_unique_blob_count":len(self.existing_verified_blobs),
            "historical_original_artifact_download_attempts":1,
            "historical_original_transport_run":EXISTING["original_transport_run"],
            "new_original_artifact_requests":0,"storage_authorization_forwarded":False,
            "acquisition_mode":"EXISTING_IMMUTABLE_GIT_BYTES_ONLY"})
        self.write_receipt()
        return archive

    def preserve_archive(self,raw):
        self.stage="preserve-original-archive"
        whole=self.blob("original-artifact.zip",raw,"unchanged-original-artifact-zip")
        chunks=[]
        for index,offset in enumerate(range(0,len(raw),CHUNK)):
            part=raw[offset:offset+CHUNK]
            path="archive_parts/part-"+str(index).zfill(4)+".bin"
            blob=self.blob(path,part,"unchanged-consecutive-original-zip-bytes")
            chunks.append({"index":index,"offset":offset,"path":path,"bytes":len(part),
                "sha256":sha(part),"git_blob":blob})
        manifest={"schema":"p196-exact-consecutive-zip-chunks-v1","original":ORIGINAL,
            "original_zip_git_blob":whole,"bytes":len(raw),"sha256":sha(raw),"chunks":chunks}
        self.blob("archive_parts/CHUNKS.json",json_bytes(manifest),"transport-chunk-map")
        self.receipt.update({"original_zip_git_blob":whole,"original_zip_chunk_count":len(chunks)})
        self.write_receipt()


    def preserve_members(self,raw):
        self.stage="verify-and-preserve-original-members"
        records={}
        important={}
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            infos=archive.infolist()
            validate_infos(infos)
            for info in infos:
                with archive.open(info,"r") as stream:
                    data=stream.read(MAX_MEMBER+1)
                need(len(data)==info.file_size and len(data)<=MAX_MEMBER,"ZIP_MEMBER_SIZE_MISMATCH")
                need((binascii.crc32(data)&0xffffffff)==info.CRC,"ZIP_MEMBER_CRC_MISMATCH")
                path=info.filename
                blob=self.blob("members/"+path,data,"unchanged-original-zip-member")
                records[path]={"bytes":len(data),"sha256":sha(data),"git_blob":blob,
                    "crc32":format(info.CRC,"08x"),"compressed_bytes":info.compress_size,
                    "compression":info.compress_type,"carrier_path":"members/"+path}
                if path in ("artifact-bindings.json","actual-run-identity.json"):
                    important[path]=data
        need(set(important)=={"artifact-bindings.json","actual-run-identity.json"},"ORIGINAL_BINDING_FILES_MISSING")
        manifest=json.loads(important["artifact-bindings.json"])
        identity=json.loads(important["actual-run-identity.json"])
        need(manifest.get("head")==ORIGINAL["head_sha"],"MANIFEST_NATIVE_HEAD_MISMATCH")
        pins=manifest.get("files")
        need(isinstance(pins,dict) and set(records)==set(pins)|{"artifact-bindings.json"},
            "ORIGINAL_MANIFEST_MEMBER_SET_MISMATCH")
        need("artifact-bindings.json" not in pins,"SELF_PINNED_ORIGINAL_MANIFEST")
        for path,pin in pins.items():
            need(isinstance(pin,dict) and pin.get("bytes")==records[path]["bytes"]
                and pin.get("sha256")==records[path]["sha256"],"ORIGINAL_MANIFEST_MEMBER_PIN_MISMATCH")
        need(identity.get("source_commit")==ORIGINAL["head_sha"],"ORIGINAL_RUN_IDENTITY_HEAD_MISMATCH")
        need(str(identity.get("github_run_id"))==str(ORIGINAL["run_id"])
            and str(identity.get("github_run_attempt"))=="1","ORIGINAL_RUN_IDENTITY_RUN_MISMATCH")
        self.blob("ORIGINAL_MEMBERS.json",json_bytes({
            "schema":"p196-complete-original-zip-member-map-v1","original":ORIGINAL,
            "member_count":len(records),"manifest_pin_count":len(pins),
            "uncompressed_bytes":sum(r["bytes"] for r in records.values()),
            "original_manifest_sha256":sha(important["artifact-bindings.json"]),
            "members":records,"mathematical_acceptance":None}),"complete-original-member-map")
        exact={"native-attempt-result.json","phase-execute-failure.json","accepted-targets.json",
            "artifact-bindings.json","actual-run-identity.json","dependency-context.json",
            "actual-context-inventory.json"}
        prefixes=("stages/","logs/","workflow-logs/","accepted-modules/","original-target-inputs/",
            "actual-target-files/","actual-imported-audits/","actual-provider-files/")
        critical={path:pin for path,pin in records.items()
            if path in exact or path.startswith(prefixes)}
        self.blob("CRITICAL_MEMBERS.json",json_bytes({
            "schema":"p196-original-critical-member-locators-v1",
            "original":ORIGINAL,"members":critical,"all_original_members_preserved":True,
            "mathematical_acceptance":None,"native_diagnostic":"NOT_INTERPRETED_BY_TRANSPORT",
            "partial_acceptance":"NOT_INTERPRETED_BY_TRANSPORT"}),"critical-member-locators")
        self.receipt.update({"original_member_count":len(records),"original_manifest_pin_count":len(pins),
            "all_original_member_crc_and_manifest_pins_verified":True,
            "original_manifest_sha256":sha(important["artifact-bindings.json"]),
            "original_run_identity_sha256":sha(important["actual-run-identity.json"])})
        self.write_receipt()

    def preserve_controls(self):
        self.stage="preserve-transport-provenance"
        for name,raw in sorted(self.metadata.items()):
            self.blob("transport/"+name,raw,"unchanged-github-api-response")
        for path in (REQUEST_PATH,PACKET+"/archive_original.py",PACKET+"/expected_head_hook.py",TEMPLATE):
            self.blob("transport/"+PurePosixPath(path).name,(ROOT/path).read_bytes(),
                "exact-archival-activation-control")
        inventory={"schema":"p196-carrier-file-inventory-v1","original":ORIGINAL,
            "files":dict(self.entries),"excludes":["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"],
            "mathematical_acceptance":None}
        self.blob("FILE_MANIFEST.json",json_bytes(inventory),"complete-transport-file-inventory")
        receipt=dict(self.receipt)
        receipt.update({"status":"ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER",
            "archival_activation_head":self.activation,
            "all_original_bytes_preserved":True,"mathematical_acceptance":None,
            "carrier_commit_identity":"EMITTED_SEPARATELY_AFTER_COMMIT_AND_PUBLIC_READBACK",
            "ref_update_status":"NOT_ATTEMPTED"})
        self.transport_receipt=json_bytes(receipt)
        self.blob("TRANSPORT_RECEIPT.json",self.transport_receipt,"archival-only-byte-verification-receipt")

    def publish_commit(self):
        self.stage="create-and-verify-immutable-carrier"
        elements=[{"path":path,"mode":"100644","type":"blob","sha":pin["git_blob"]}
            for path,pin in sorted(self.entries.items())]
        tree,_=self.api("POST","/git/trees",{"tree":elements})
        subtree=tree.get("sha")
        need(hex_id(subtree,40),"INVALID_CARRIER_SUBTREE_ID")
        actual,_=self.api("GET","/git/trees/"+subtree+"?recursive=1")
        need(actual.get("sha")==subtree and actual.get("truncated") is False,"CARRIER_TREE_READBACK_INCOMPLETE")
        files={entry["path"]:entry for entry in actual.get("tree",[]) if entry.get("type")!="tree"}
        need(set(files)==set(self.entries),"CARRIER_TREE_FILE_SET_MISMATCH")
        for path,pin in self.entries.items():
            need(files[path].get("type")=="blob" and files[path].get("mode")=="100644"
                and files[path].get("sha")==pin["git_blob"],"CARRIER_TREE_MEMBER_MISMATCH")
        tree,_=self.api("POST","/git/trees",{"base_tree":self.activation_tree,
            "tree":[{"path":CARRIER,"mode":"040000","type":"tree","sha":subtree}]})
        root_tree=tree.get("sha")
        need(hex_id(root_tree,40),"INVALID_CARRIER_ROOT_TREE")
        commit,_=self.api("POST","/git/commits",{"message":
            "Complete unchanged original run 51800149642 custody from existing Git bytes; no acquisition or proof execution",
            "tree":root_tree,"parents":[self.activation]})
        candidate=commit.get("sha")
        need(hex_id(candidate,40),"INVALID_CARRIER_COMMIT")
        observed,_=self.api("GET","/git/commits/"+candidate)
        need(observed.get("tree",{}).get("sha")==root_tree
            and [p["sha"] for p in observed.get("parents",[])]==[self.activation],"CARRIER_COMMIT_BINDING_MISMATCH")
        delta,_=self.api("GET","/compare/"+self.activation+"..."+candidate)
        changed=delta.get("files",[])
        expected={CARRIER+"/"+path:pin["git_blob"] for path,pin in self.entries.items()}
        need(delta.get("ahead_by")==1 and delta.get("behind_by")==0,"CARRIER_NOT_SINGLE_CHILD")
        need(len(changed)==len(expected) and {x["filename"] for x in changed}==set(expected),
            "CARRIER_DIFF_OUTSIDE_OWNED_SCOPE")
        need(all(x.get("status")=="added" and x.get("sha")==expected[x["filename"]] for x in changed),
            "CARRIER_DIFF_NOT_EXACT_ADDITIONS")
        public,_=self.api("GET","/contents/"+CARRIER+"/TRANSPORT_RECEIPT.json?ref="+candidate)
        need(public.get("encoding")=="base64" and public.get("sha")==git_blob(self.transport_receipt),
            "PUBLIC_CARRIER_RECEIPT_IDENTITY")
        returned=base64.b64decode("".join(public.get("content","").split()),validate=True)
        need(returned==self.transport_receipt,"PUBLIC_CARRIER_RECEIPT_BYTES")
        self.carrier_sha=candidate
        self.receipt.update({"status":"COMPLETE_IMMUTABLE_CARRIER_REF_PENDING",
            "carrier_commit":candidate,"carrier_root_tree":root_tree,"carrier_subtree":subtree,
            "carrier_commit_parent":self.activation,"carrier_tree_verified":True,
            "carrier_diff_only_owned_paths":True,"public_receipt_readback_verified":True,
            "transport_receipt_git_blob":git_blob(self.transport_receipt),
            "transport_receipt_sha256":sha(self.transport_receipt),
            "carrier_url":"https://github.com/"+REPO+"/tree/"+candidate+"/"+CARRIER})
        self.write_receipt()
        with open(os.environ["GITHUB_OUTPUT"],"a",encoding="utf-8") as stream:
            stream.write("carrier_commit_sha="+candidate+"\n")
        print(json.dumps({"carrier_commit":candidate,"carrier_prefix":CARRIER,
            "original_artifact_id":ORIGINAL["artifact_id"],"mathematical_acceptance":None}),flush=True)

    def publish_ref(self):
        self.stage="expected-head-nonforce-publication"
        current,_=self.api("GET","/git/ref/heads/"+BRANCH)
        need(current.get("object",{}).get("sha")==self.activation,"REF_MOVED_OR_RETIRED_BEFORE_PUSH")
        self.receipt["ref_update_status"]="EXPECTED_HEAD_PUSH_PENDING"
        self.write_receipt()
        env=self.git_environment(authenticated=True)
        self.git(["fetch","--no-tags","--no-recurse-submodules",GIT_URL,self.carrier_sha],
            "fetch-created-carrier",env=env)
        hooks=self.out/"reviewed-hooks"
        hooks.mkdir()
        hook=hooks/"pre-push"
        hook.write_bytes((HERE/"expected_head_hook.py").read_bytes())
        hook.chmod(0o700)
        hook_receipt=self.out/"HOOK_RECEIPT.json"
        env.update({"R95_EXPECTED_HEAD":self.activation,"R95_CARRIER_SHA":self.carrier_sha,
            "R95_EXPECTED_REF":REMOTE_REF,"R95_HOOK_RECEIPT":str(hook_receipt)})
        self.git(["-c","core.hooksPath="+str(hooks),"-c","push.followTags=false",
            "-c","push.recurseSubmodules=no","push","--porcelain","--no-follow-tags",
            "--recurse-submodules=no",GIT_URL,self.carrier_sha+":"+REMOTE_REF],
            "expected-head-push",env=env)
        need(hook_receipt.is_file(),"EXPECTED_HEAD_HOOK_NOT_EXECUTED")
        need(json.loads(hook_receipt.read_bytes())=={"status":"EXACT_EXPECTED_HEAD","old":self.activation,
            "new":self.carrier_sha,"ref":REMOTE_REF},"EXPECTED_HEAD_HOOK_RECEIPT_MISMATCH")
        observed,_=self.api("GET","/git/ref/heads/"+BRANCH)
        need(observed.get("object",{}).get("sha")==self.carrier_sha,"PUBLISHED_REF_READBACK_MISMATCH")
        self.receipt.update({"status":"ARCHIVED_ORIGINAL_BYTES",
            "ref_update_status":"EXACT_EXPECTED_HEAD_NONFORCE_SUCCESS",
            "native_proof_acceptance":"NOT_ASSESSED_BY_TRANSPORT"})
        self.write_receipt()

    def run(self):
        self.preflight()
        raw=self.restore_existing_archive()
        self.preserve_archive(raw)
        self.preserve_members(raw)
        self.preserve_controls()
        self.publish_commit()
        self.publish_ref()
        return 0


def validate_infos(infos):
    need(0<len(infos)<=MAX_MEMBERS,"ZIP_MEMBER_COUNT_LIMIT")
    seen=set()
    total=0
    for info in infos:
        safe_rel(info.filename)
        need(info.filename==info.orig_filename,"ZIP_NUL_ORIGINAL_NAME")
        need(info.filename not in seen,"DUPLICATE_ZIP_MEMBER")
        seen.add(info.filename)
        need(not info.is_dir() and not (info.external_attr&0x10),"ZIP_DIRECTORY_NOT_ALLOWED")
        mode=(info.external_attr>>16)&0xffff
        need(stat.S_IFMT(mode) in (0,stat.S_IFREG),"ZIP_LINK_OR_SPECIAL_FILE")
        need(not (info.flag_bits&1),"ENCRYPTED_ZIP_NOT_ALLOWED")
        need(info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),"UNSUPPORTED_ZIP_COMPRESSION")
        need(0<=info.file_size<=MAX_MEMBER and 0<=info.compress_size<=MAX_ARCHIVE,"ZIP_MEMBER_LIMIT")
        total+=info.file_size
        need(total<=MAX_TOTAL,"ZIP_TOTAL_SIZE_LIMIT")

def self_test():
    counts={"accepted":0,"rejected":0}
    def yes(function):
        function()
        counts["accepted"]+=1
    def no(function):
        try:
            function()
        except (Stop,ValueError):
            counts["rejected"]+=1
        else:
            raise Stop("NEGATIVE_SELF_TEST_FAILED")
    for path in ("artifact-bindings.json","stages/01-compile.json","actual-target-files/P196/Target.olean"):
        yes(lambda path=path:safe_rel(path))
    for path in ("","/absolute","../escape","x/../escape","x//y","x/./y","x\\y",".git/config",
                 "x/.GiT/config",".","x\nbad","x\0bad"):
        no(lambda path=path:safe_rel(path))
    old="1"*40
    new="2"*40
    raw=new+" "+new+" "+REMOTE_REF+" "+old+"\n"
    yes(lambda:check_update(raw,old,new))
    for bad in ("",raw+raw,raw.replace(old,"3"*40),raw.replace(REMOTE_REF,"refs/heads/main"),
                raw.replace(new,"4"*40),"(delete) "+"0"*40+" "+REMOTE_REF+" "+old+"\n"):
        no(lambda bad=bad:check_update(bad,old,new))
    no(lambda:check_update(raw,"0"*40,new))
    no(lambda:check_update(raw,old,"0"*40))
    def regular(name):
        info=zipfile.ZipInfo(name)
        info.file_size=3
        info.compress_size=3
        info.external_attr=(stat.S_IFREG|0o644)<<16
        return info
    yes(lambda:validate_infos([regular("valid.txt")]))
    no(lambda:validate_infos([regular("same.txt"),regular("same.txt")]))
    link=regular("link")
    link.external_attr=(stat.S_IFLNK|0o777)<<16
    no(lambda:validate_infos([link]))
    encrypted=regular("encrypted")
    encrypted.flag_bits=1
    no(lambda:validate_infos([encrypted]))
    huge=regular("huge")
    huge.file_size=MAX_MEMBER+1
    no(lambda:validate_infos([huge]))
    request={"schema":"p196-r95-existing-original-byte-completion-request-v1",
        "status":"FROZEN","root_control_review":"PASS","repository":REPO,"branch":BRANCH,
        "original":dict(ORIGINAL),"carrier_prefix":CARRIER,"workflow":WORKFLOW,
        "proof_native_commands":0,"artifact_download_attempts":0,"original_artifact_requests":0,
        "existing":dict(EXISTING),
        "publish_mode":"expected-head-nonforce-single-ref","expected_activation_parent_sha":old,
        "controller_sha256":"a"*64,"hook_sha256":"b"*64,"workflow_sha256":"c"*64}
    yes(lambda:validate_request(request))
    for change in ({"status":"UNFROZEN"},{"root_control_review":None},{"branch":"main"},
                   {"proof_native_commands":1},{"artifact_download_attempts":1},
                   {"original_artifact_requests":1},{"existing":None},
                   {"expected_activation_parent_sha":None},{"controller_sha256":None}):
        no(lambda change=change:validate_request(dict(request,**change)))
    changed=dict(request)
    changed["original"]=dict(ORIGINAL,artifact_id=ORIGINAL["artifact_id"]+1)
    no(lambda:validate_request(changed))
    return {"status":"STATIC_NEGATIVE_CASES_PASSED","tests":counts,"network_calls":0,
        "git_calls":0,"native_proof_commands":0,"artifact_downloads":0}

def main():
    if sys.argv[1:]==["--self-test"]:
        print(json.dumps(self_test(),sort_keys=True),flush=True)
        return 0
    if sys.argv[1:]!=["--run"]:
        print("EXPLICIT_ARCHIVAL_MODE_REQUIRED",file=sys.stderr)
        return 2
    exporter=None
    try:
        exporter=Export()
        return exporter.run()
    except Exception as error:
        code=str(error) if isinstance(error,Stop) else type(error).__name__
        if exporter is not None:
            exporter.receipt.update({"status":"ARCHIVAL_FAILED","error":code,
                "carrier_commit":exporter.carrier_sha,"mathematical_acceptance":None})
            if exporter.stage=="expected-head-nonforce-publication":
                exporter.receipt["ref_update_status"]="FAILED_NO_ALTERNATIVE_ROUTE"
            exporter.write_receipt()
        print(json.dumps({"status":"ARCHIVAL_FAILED","error":code,
            "carrier_commit":None if exporter is None else exporter.carrier_sha,
            "mathematical_acceptance":None}),flush=True)
        return 1

if __name__=="__main__":
    sys.exit(main())
