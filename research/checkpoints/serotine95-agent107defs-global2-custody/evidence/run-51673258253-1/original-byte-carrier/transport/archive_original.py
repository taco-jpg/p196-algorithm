#!/usr/bin/env python3
"""Fixed original-byte archival transport. No Lean, Lake, checker or provider runs."""
from pathlib import Path, PurePosixPath
import base64, binascii, hashlib, io, json, os, re, stat, subprocess
import sys, time, urllib.error, urllib.parse, urllib.request, zipfile
from expected_head_hook import check_update

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/serotine95-agent107defs-custody-20261224"
REMOTE_REF = "refs/heads/"+BRANCH
GIT_URL = "https://github.com/"+REPO+".git"
API = "https://api.github.com/repos/"+REPO
PACKET = "research/checkpoints/serotine95-agent107defs-global2-custody/transport-selected"
REQUEST_PATH = PACKET+"/REQUEST.json"
WORKFLOW = ".github/workflows/research-serotine95-agent107defs-archive.yml"
TEMPLATE = PACKET+"/research-serotine95-agent107defs-archive.yml.txt"
CARRIER = "research/checkpoints/serotine95-agent107defs-global2-custody/evidence/run-51673258253-1/original-byte-carrier"
ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
ORIGINAL = {
    "run_id": 51673258253,
    "run_attempt": 1,
    "job_id": 159730579168,
    "head_sha": "9ddcaaf16e5b8e665b999b9fb4e72a2efa34c44f",
    "conclusion": "success",
    "artifact_id": 17802723761,
    "artifact_bytes": 29647480,
    "artifact_sha256": "b00a6d9ba41f54c194b4cf50fff7f826062bace09ce021027a4f42842b7b48e6",
    "metadata_checkpoint": "86635387c58d23e34c701d1609c605626af6116c"
}
MAX_ARCHIVE=64*1024**2
MAX_MEMBER=64*1024**2
MAX_TOTAL=256*1024**2
MAX_MEMBERS=2048
MAX_FILES=280
MAX_API=16*1024**2
CHUNK=2*1024**2
BUDGET=1200

SELECTED_MEMBERS = {
    "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean": {
        "bytes": 3209,
        "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
    },
    "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.olean": {
        "bytes": 360240,
        "sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
    },
    "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.trace": {
        "bytes": 525,
        "sha256": "77f85669fa3f085a1596aacc26a95d79d56eb40e29a4d2382697f1755b866db1"
    },
    "manifest.json": {
        "bytes": 239792,
        "sha256": "a8e75dc1c83c56e7f5251149b5036b7e398bb4668f156b38c0e761cb05c10be7"
    },
    "verification.json": {
        "bytes": 767844,
        "sha256": "6dc9fa73b77efebce42c39b3d69188935e59db4adfc73fb26b7126a747ea284c"
    },
    "native_replay_ledger_binding.json": {
        "bytes": 383,
        "sha256": "e3f243939dd5c5744de6882be652eacf559dba83da47f4bd14f9e2c515d7e8a2"
    }
}
EXPECTED_DEFS = {
    "computed_kernel_key": "b9d2a77fc72041cae63204ffe9067debb8e524045e0b64fe9a8f3775ae783686",
    "current_gate_kernel_acceptance": False,
    "files": [
        {
            "bytes": 3209,
            "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean",
            "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
        },
        {
            "bytes": 360240,
            "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.olean",
            "sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878"
        },
        {
            "bytes": 525,
            "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.trace",
            "sha256": "77f85669fa3f085a1596aacc26a95d79d56eb40e29a4d2382697f1755b866db1"
        }
    ],
    "fresh_replay_status": "not_claimed",
    "imports": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "module": "P196.Agent107FoldedTransducer.Agent107TransducerDefs",
    "object_status": "present",
    "olean_sha256": "b0f7c8a144ea417f0bd96fbd95446117e9a61844a6902e4396506fc61c7b8878",
    "reported_kernel_key": None,
    "selected_by_report": False,
    "source_matches_report": True,
    "source_sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014",
    "verification_status": "present_unselected_cache_object"
}
PRIOR_FULL92_ACCEPTANCE = {
    "status": "SOURCE_MATCHED_PRIOR_FULL92_RECORDED_ACCEPTANCE_NOT_GLOBAL2_FRESH_ACCEPTANCE",
    "module": "P196.Agent107FoldedTransducer.Agent107TransducerDefs",
    "toolchain": "leanprover/lean4:v4.19.0",
    "source": {
        "commit": "193e097a48df2323611f6f51909dc8e5fb935d16",
        "path": "lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs.lean",
        "bytes": 3209,
        "git_blob_sha1": "7742b0b922e0e2de96fa9fba46253f11d211bac2",
        "sha256": "2407ee442323da96f3fe9d6d6ebb317f7085058f57d2d71aedd87290b61f2014"
    },
    "accepted_module_key": "b9d2a77fc72041cae63204ffe9067debb8e524045e0b64fe9a8f3775ae783686",
    "original_full_report": {
        "commit": "12dc1755e0a2c2ae3a585de7df88a44a18bb52bf",
        "path": "docs/audit/active_full_92af_verification.json",
        "bytes": 4009636,
        "sha256": "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d",
        "git_blob_sha1": "fe957dc781a172e73ced728f21e2f10a62d5a337",
        "verified_source_commit": "92af573a93dc23479019fd189ca711318fb086a1",
        "compiler_version": "Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)",
        "toolchain": "leanprover/lean4:v4.19.0",
        "status": "passed",
        "phases": {
            "axioms": {
                "endpoint_entries_checked": 12031,
                "errors": [],
                "status": "passed"
            },
            "build": {
                "returncode": 0,
                "selected_module_count": 6784,
                "status": "passed"
            },
            "kernel_replay": {
                "accepted_unchanged_count": 6321,
                "batch_size": 25,
                "errors": [],
                "incomplete_count": 0,
                "module_count": 6784,
                "requested_replay_count": 463,
                "status": "passed"
            },
            "rules": {
                "errors": [],
                "status": "passed"
            }
        },
        "script_sha256": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
        "support_sha256": {
            "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
        },
        "original_run": 51571338698,
        "original_verify_job": 159390537147,
        "original_verify_job_conclusion": "success",
        "overall_run_conclusion": "failure",
        "separate_organization_job": 159390537912,
        "separate_organization_failure_step": "Check catalog, references, checkpoints and preservation",
        "original_artifact_metadata": [
            {
                "id": 17764252756,
                "name": "active-verification-51571338698-1",
                "bytes": 780567,
                "digest": "sha256:cfe69e639b6ea11ea53160e4d8a4b14b7f29cadccf8e8aba80abae5b859ce3c6",
                "expired": False
            }
        ],
        "source_matched_recorded_acceptance": True,
        "object_bytes_read": False,
        "per_module_fresh_or_reused": "Original report gives total counts6321 unchanged +463 requested, not a per-module fresh/reused label; do not invent one.",
        "required_width_endpoint_observed_axioms": [
            "propext",
            "Quot.sound"
        ]
    },
    "original_binding": {
        "commit": "4be9a56f3e204bb986269639406fa41dbcb1204f",
        "path": "research/checkpoints/serotine126-finite-separated-copy-lift/custody/full92-original-cache/ORIGINAL_BINDINGS.json",
        "git_blob_sha1": "2c0097a93f31d4968174d0b8e7af8e59b65690f8",
        "sha256": "4a5a5958bf922a052ed473c80b6c0b4b2c423e847941c1c637658075d0beb637"
    },
    "new_native_execution": 0,
    "per_module_original_fresh_or_reused": "not individually recorded",
    "global2_current_gate_acceptance": False,
    "global2_fresh_replay": "not_claimed"
}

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
    need(value.get("schema")=="p196-r95-fixed-original-archive-request-v1","REQUEST_SCHEMA")
    need(value.get("status")=="FROZEN" and value.get("root_control_review")=="PASS","UNFROZEN_REQUEST")
    need(value.get("repository")==REPO and value.get("branch")==BRANCH,"REQUEST_REPOSITORY_OR_BRANCH")
    need(value.get("original")==ORIGINAL,"ORIGINAL_IDENTITY_CHANGED")
    need(value.get("carrier_prefix")==CARRIER and value.get("workflow")==WORKFLOW,"WRITE_SCOPE_CHANGED")
    need(value.get("proof_native_commands")==0 and value.get("artifact_download_attempts")==1,"EXECUTION_SCOPE_CHANGED")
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
        self.out=Path(os.environ["RUNNER_TEMP"])/"r95-agent107defs-original-carrier"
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
        if digest not in self.created:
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

    def original_metadata(self):
        self.stage="original-metadata"
        run,raw=self.api("GET","/actions/runs/"+str(ORIGINAL["run_id"])+"/attempts/1")
        need(run.get("id")==ORIGINAL["run_id"] and run.get("run_attempt")==1,"ORIGINAL_RUN_IDENTITY")
        need(run.get("head_sha")==ORIGINAL["head_sha"] and run.get("head_branch")=="research/direct196-a-global1-5c8c105226cc","ORIGINAL_RUN_HEAD")
        need(run.get("status")=="completed" and run.get("conclusion")==ORIGINAL["conclusion"]
            and run.get("event")=="push","ORIGINAL_RUN_STATUS")
        self.metadata["original-run.json"]=raw
        job,raw=self.api("GET","/actions/jobs/"+str(ORIGINAL["job_id"]))
        need(job.get("id")==ORIGINAL["job_id"] and job.get("run_id")==ORIGINAL["run_id"],"ORIGINAL_JOB_IDENTITY")
        need(job.get("head_sha")==ORIGINAL["head_sha"] and job.get("status")=="completed"
            and job.get("conclusion")=="success","ORIGINAL_JOB_STATUS")
        self.metadata["original-job.json"]=raw
        artifact,raw=self.api("GET","/actions/artifacts/"+str(ORIGINAL["artifact_id"]))
        need(artifact.get("id")==ORIGINAL["artifact_id"] and artifact.get("size_in_bytes")==ORIGINAL["artifact_bytes"],
            "ORIGINAL_ARTIFACT_IDENTITY")
        need(artifact.get("digest")=="sha256:"+ORIGINAL["artifact_sha256"] and artifact.get("expired") is False,
            "ORIGINAL_ARTIFACT_DIGEST_OR_EXPIRATION")
        origin=artifact.get("workflow_run",{})
        need(origin.get("id")==ORIGINAL["run_id"] and origin.get("head_sha")==ORIGINAL["head_sha"],
            "ORIGINAL_ARTIFACT_RUN_BINDING")
        self.metadata["original-artifact.json"]=raw
        self.write_receipt()

    def signed_location(self,value):
        need(isinstance(value,str) and len(value)<=16384,"INVALID_STORAGE_LOCATION")
        parsed=urllib.parse.urlsplit(value)
        need(parsed.scheme=="https" and parsed.username is None and parsed.password is None
            and parsed.port in (None,443) and not parsed.fragment,"UNSAFE_STORAGE_LOCATION")
        host=(parsed.hostname or "").lower()
        need(any(host.endswith(suffix) for suffix in
            (".blob.core.windows.net",".githubusercontent.com",".amazonaws.com")),"UNAPPROVED_STORAGE_HOST")
        return value

    def download_once(self):
        self.stage="download-original-once"
        need(self.receipt["artifact_download_attempts"]==0,"DUPLICATE_ARTIFACT_DOWNLOAD")
        self.receipt["artifact_download_attempts"]=1
        self.write_receipt()
        request=urllib.request.Request(API+"/actions/artifacts/"+str(ORIGINAL["artifact_id"])+"/zip",
            headers=self.headers(),method="GET")
        try:
            with self.opener.open(request,timeout=self.remaining()) as response:
                response.read(0)
                raise Stop("EXPECTED_ARTIFACT_REDIRECT")
        except urllib.error.HTTPError as error:
            need(error.code in (302,303,307),"ARTIFACT_DOWNLOAD_HTTP_"+str(error.code))
            location=self.signed_location(error.headers.get("Location"))
        except urllib.error.URLError:
            raise Stop("ARTIFACT_DOWNLOAD_NETWORK_ERROR") from None
        storage=urllib.request.build_opener(NoRedirect())
        response=None
        for redirect in range(4):
            request=urllib.request.Request(location,headers={"User-Agent":"p196-fixed-original-byte-archive",
                "Accept-Encoding":"identity"},method="GET")
            need(not request.has_header("Authorization"),"STORAGE_AUTHORIZATION_FORBIDDEN")
            try:
                response=storage.open(request,timeout=self.remaining())
                break
            except urllib.error.HTTPError as error:
                need(error.code in (301,302,303,307,308) and redirect<3,"STORAGE_HTTP_"+str(error.code))
                location=self.signed_location(urllib.parse.urljoin(location,error.headers.get("Location","")))
            except urllib.error.URLError:
                raise Stop("STORAGE_NETWORK_ERROR") from None
        need(response is not None,"MISSING_STORAGE_RESPONSE")
        archive=self.out/"original.zip"
        total=0
        digest=hashlib.sha256()
        with response,archive.open("xb") as stream:
            need(response.status==200,"STORAGE_NOT_OK")
            while True:
                self.remaining()
                block=response.read(1024**2)
                if not block: break
                total+=len(block)
                need(total<=ORIGINAL["artifact_bytes"] and total<=MAX_ARCHIVE,"ARCHIVE_SIZE_LIMIT")
                digest.update(block)
                stream.write(block)
        need(total==ORIGINAL["artifact_bytes"] and digest.hexdigest()==ORIGINAL["artifact_sha256"],
            "ARCHIVE_BYTES_OR_DIGEST_MISMATCH")
        self.receipt.update({"original_zip_verified":True,"storage_authorization_forwarded":False,
            "original_archive_bytes":total,"original_archive_sha256":digest.hexdigest()})
        self.write_receipt()
        return archive.read_bytes()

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
        self.stage="verify-and-preserve-selected-global2-members"
        records={}
        data_by_path={}
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            infos=archive.infolist()
            selected=selected_infos(infos)
            directory={info.filename:{"bytes":info.file_size,"crc32":format(info.CRC,"08x"),
                "compressed_bytes":info.compress_size,"compression":info.compress_type,
                "header_offset":info.header_offset} for info in infos}
            for path,info in sorted(selected.items()):
                with archive.open(info,"r") as stream:
                    data=stream.read(MAX_MEMBER+1)
                need(len(data)==info.file_size and len(data)<=MAX_MEMBER,"ZIP_MEMBER_SIZE_MISMATCH")
                need((binascii.crc32(data)&0xffffffff)==info.CRC,"ZIP_MEMBER_CRC_MISMATCH")
                need(len(data)==SELECTED_MEMBERS[path]["bytes"]
                    and sha(data)==SELECTED_MEMBERS[path]["sha256"],"SELECTED_ORIGINAL_MEMBER_PIN_MISMATCH")
                data_by_path[path]=data
                blob=self.blob("members/"+path,data,"unchanged-selected-original-zip-member")
                records[path]=dict(directory[path],sha256=sha(data),git_blob=blob,carrier_path="members/"+path)
        manifest=json.loads(data_by_path["manifest.json"])
        report=json.loads(data_by_path["verification.json"])
        binding=json.loads(data_by_path["native_replay_ledger_binding.json"])
        need(manifest.get("schema")==1 and manifest.get("project")=="Direct196AGlobalTails",
            "ORIGINAL_MANIFEST_SCHEMA_OR_PROJECT")
        need(manifest.get("source_commit")==ORIGINAL["head_sha"]
            and manifest.get("github_sha")==ORIGINAL["head_sha"]
            and manifest.get("report_source_commit")==ORIGINAL["head_sha"],"ORIGINAL_MANIFEST_HEAD")
        need(str(manifest.get("run_id"))==str(ORIGINAL["run_id"])
            and str(manifest.get("run_attempt"))=="1","ORIGINAL_MANIFEST_RUN")
        need(manifest.get("toolchain")==PRIOR_FULL92_ACCEPTANCE["toolchain"]
            and manifest.get("compiler_version_from_report")==PRIOR_FULL92_ACCEPTANCE["original_full_report"]["compiler_version"],
            "ORIGINAL_TOOLCHAIN_IDENTITY")
        need(manifest.get("verification_script_sha256")==PRIOR_FULL92_ACCEPTANCE["original_full_report"]["script_sha256"]
            and manifest.get("source_parser_sha256")==PRIOR_FULL92_ACCEPTANCE["original_full_report"]["support_sha256"]["lean_source.py"],
            "ORIGINAL_VERIFIER_IDENTITY")
        need(manifest.get("gate_status")=="passed" and manifest.get("report_matches_checkout") is True
            and manifest.get("report_matches_toolchain") is True
            and manifest.get("source_closure_complete") is True and manifest.get("object_closure_complete") is True
            and manifest.get("missing_sources")==[] and manifest.get("missing_objects")==[],"ORIGINAL_GLOBAL2_STATUS")
        modules=manifest.get("modules")
        need(isinstance(modules,list) and len(modules)==167 and manifest.get("module_count")==167,
            "ORIGINAL_MODULE_COUNT")
        module_map={row["module"]:row for row in modules}
        need(len(module_map)==len(modules) and module_map.get(EXPECTED_DEFS["module"])==EXPECTED_DEFS,
            "ORIGINAL_DEFS_RECORD_CHANGED")
        module_pins={}
        for row in modules:
            for pin in row["files"]:
                path=pin["path"]
                safe_rel(path)
                need(path not in module_pins and path in directory,"ORIGINAL_MODULE_PIN_PATH")
                need(isinstance(pin.get("bytes"),int) and directory[path]["bytes"]==pin["bytes"]
                    and hex_id(pin.get("sha256"),64),"ORIGINAL_MODULE_DIRECTORY_PIN")
                module_pins[path]=pin
        need(len(module_pins)==501,"ORIGINAL_MODULE_PIN_COUNT")
        for pin in EXPECTED_DEFS["files"]:
            need(SELECTED_MEMBERS[pin["path"]]=={"bytes":pin["bytes"],"sha256":pin["sha256"]},
                "SELECTED_DEFS_MANIFEST_PIN")
        need(report.get("source_commit")==ORIGINAL["head_sha"] and report.get("status")=="passed"
            and report.get("toolchain")==manifest["toolchain"]
            and sha(data_by_path["verification.json"])==manifest.get("report_sha256"),"ORIGINAL_REPORT_BINDING")
        need(EXPECTED_DEFS["module"] not in report.get("requested_build_modules",[])
            and EXPECTED_DEFS["module"] not in report.get("phases",{}).get("kernel_replay",{}).get("accepted_module_keys",{})
            and report.get("source_modules_sha256",{}).get(EXPECTED_DEFS["module"])==EXPECTED_DEFS["source_sha256"],
            "GLOBAL2_UNSELECTED_DEFS_STATUS")
        need(binding.get("status")=="EXACT_OFFICIAL_LEDGER_COPY"
            and binding.get("source_commit")==ORIGINAL["head_sha"]
            and str(binding.get("run_id"))==str(ORIGINAL["run_id"])
            and binding.get("report_sha256")==manifest["report_sha256"]
            and binding.get("accepted_selected_modules")==7
            and binding.get("entries_created_or_modified") is False,"ORIGINAL_GLOBAL2_LEDGER_BINDING")
        object_path=next(p["path"] for p in EXPECTED_DEFS["files"] if p["path"].endswith(".olean"))
        trace_path=next(p["path"] for p in EXPECTED_DEFS["files"] if p["path"].endswith(".trace"))
        key=hashlib.sha256(manifest["toolchain"].encode())
        key.update(data_by_path[object_path])
        key.update(data_by_path[trace_path])
        computed_key=key.hexdigest()
        need(computed_key==EXPECTED_DEFS["computed_kernel_key"]
            and computed_key==PRIOR_FULL92_ACCEPTANCE["accepted_module_key"],"RECORDED_FULL92_KEY_IDENTITY")
        self.blob("ORIGINAL_MEMBERS.json",json_bytes({
            "schema":"p196-original-global2-directory-and-selected-member-map-v1","original":ORIGINAL,
            "original_member_count":len(directory),"directory":directory,
            "original_module_manifest_pin_count":len(module_pins),"module_manifest_size_checks":len(module_pins),
            "selected_member_count":len(records),"selected_members":records,
            "selected_member_crc_and_sha256_verified":True,
            "all_original_member_crc_and_sha256_verified":False,
            "unselected_member_data_read":False,
            "all_original_zip_bytes_preserved":True,"whole_zip_carrier_path":"original-artifact.zip",
            "uncompressed_directory_bytes":sum(r["bytes"] for r in directory.values()),
            "original_manifest_sha256":sha(data_by_path["manifest.json"]),
            "mathematical_acceptance":None}),"original-directory-and-exact-selected-member-map")
        self.blob("DEFS_CUSTODY_BINDING.json",json_bytes({
            "schema":"p196-global2-defs-custody-with-separate-prior-acceptance-v1",
            "status":"EXACT_ORIGINAL_CACHED_DEFS_BYTES_BOUND",
            "original":ORIGINAL,"original_global2_module_record":EXPECTED_DEFS,
            "selected_members":records,"computed_original_byte_key":computed_key,
            "separate_prior_full92_recorded_acceptance":PRIOR_FULL92_ACCEPTANCE,
            "global2_fresh_acceptance":False,"fresh_native_execution":0,
            "original_global2_ledger_bytes_individually_exported":False,
            "original_global2_ledger_preserved_within_whole_zip":True,
            "mathematical_acceptance":None}),"cached-object-custody-and-prior-acceptance-provenance")
        self.receipt.update({"original_member_count":len(directory),"original_manifest_pin_count":len(module_pins),
            "original_manifest_directory_size_checks":len(module_pins),
            "selected_member_count":len(records),"selected_uncompressed_bytes":sum(r["bytes"] for r in records.values()),
            "all_selected_member_crc_and_manifest_pins_verified":True,
            "all_original_member_crc_and_manifest_pins_verified":False,
            "unselected_member_data_read":False,
            "original_manifest_sha256":sha(data_by_path["manifest.json"]),
            "original_verification_sha256":sha(data_by_path["verification.json"]),
            "original_global2_ledger_binding_sha256":sha(data_by_path["native_replay_ledger_binding.json"]),
            "defs_original_computed_key":computed_key,"global2_defs_status":"present_unselected_cache_object",
            "global2_fresh_replay_status":"not_claimed"})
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
            "Archive unchanged Global2 run 51673258253 ZIP and exact Defs members; no proof execution",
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
        self.original_metadata()
        raw=self.download_once()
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

def selected_infos(infos):
    validate_infos(infos)
    by_path={info.filename:info for info in infos}
    need(set(SELECTED_MEMBERS).issubset(by_path),"SELECTED_ORIGINAL_MEMBER_MISSING")
    selected={}
    for path,pin in SELECTED_MEMBERS.items():
        info=by_path[path]
        need(info.file_size==pin["bytes"],"SELECTED_ORIGINAL_MEMBER_DIRECTORY_SIZE")
        selected[path]=info
    return selected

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
    selected=[]
    for path,pin in SELECTED_MEMBERS.items():
        info=regular(path)
        info.file_size=pin["bytes"]
        selected.append(info)
    yes(lambda:selected_infos(selected))
    yes(lambda:need(set(selected_infos(selected+[regular("unselected-original.txt")]))==set(SELECTED_MEMBERS),
        "SELECTED_FIXTURE_EXPORTED_UNSELECTED_MEMBER"))
    no(lambda:selected_infos(selected[:-1]))
    no(lambda:selected_infos(selected+[selected[0]]))
    wrong_size=regular(selected[0].filename)
    wrong_size.file_size=selected[0].file_size+1
    no(lambda:selected_infos([wrong_size]+selected[1:]))
    request={"schema":"p196-r95-fixed-original-archive-request-v1",
        "status":"FROZEN","root_control_review":"PASS","repository":REPO,"branch":BRANCH,
        "original":dict(ORIGINAL),"carrier_prefix":CARRIER,"workflow":WORKFLOW,
        "proof_native_commands":0,"artifact_download_attempts":1,
        "publish_mode":"expected-head-nonforce-single-ref","expected_activation_parent_sha":old,
        "controller_sha256":"a"*64,"hook_sha256":"b"*64,"workflow_sha256":"c"*64}
    yes(lambda:validate_request(request))
    for change in ({"status":"UNFROZEN"},{"root_control_review":None},{"branch":"main"},
                   {"proof_native_commands":1},{"artifact_download_attempts":2},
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
