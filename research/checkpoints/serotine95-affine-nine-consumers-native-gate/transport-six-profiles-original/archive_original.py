#!/usr/bin/env python3
"""Fixed original-byte archival transport. No Lean, Lake, checker or provider runs."""
from pathlib import Path, PurePosixPath
import base64, binascii, hashlib, io, json, os, re, stat, subprocess
import sys, time, urllib.error, urllib.parse, urllib.request, zipfile
from expected_head_hook import check_update

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/serotine95-six-profiles-original-archive-20261224"
REMOTE_REF = "refs/heads/"+BRANCH
GIT_URL = "https://github.com/"+REPO+".git"
API = "https://api.github.com/repos/"+REPO
PACKET = "research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-six-profiles-original"
REQUEST_PATH = PACKET+"/REQUEST.json"
WORKFLOW = ".github/workflows/research-serotine95-six-profiles-original-archive.yml"
TEMPLATE = PACKET+"/research-serotine95-six-profiles-original-archive.yml.txt"
CARRIER = "research/checkpoints/serotine95-affine-nine-consumers-native-gate/evidence/run-51951601528-1/original-byte-carrier"
ROOT = Path(__file__).resolve().parents[4]
HERE = Path(__file__).resolve().parent
ORIGINAL = {
    "run_id": 51951601528,
    "run_attempt": 1,
    "job_id": 160624519643,
    "head_sha": "55cbc049f22b30ff17e05409929050b1ca1ec502",
    "conclusion": "success",
    "artifact_id": 17913401676,
    "artifact_bytes": 8931630,
    "artifact_sha256": "9cb1cad23ffc696f8852bf1934c5e4d510757b18ae997c980574d153bfe789a1",
    "metadata_checkpoint": "65e0f95568d814941f675dc5176766898e3a316a"
}
MAX_ARCHIVE=64*1024**2
MAX_MEMBER=64*1024**2
MAX_TOTAL=256*1024**2
MAX_MEMBERS=237
MAX_FILES=252
MAX_API=16*1024**2
CHUNK=2*1024**2
BUDGET=1200
STORAGE_SCHEMA="p196-six-profiles-chunk-only-storage-v1"
STORAGE_PROVENANCE={
    "schema": "p196-fixed-six-profiles-first-chunk-acquisition-provenance-v1",
    "fixed_artifact_id": 17913401676,
    "prior_acquisitions_of_this_artifact": 0,
    "authorized_current_acquisitions": 1,
    "authorized_total_acquisitions": 1,
    "reviewed_literal_baseline": {
        "core": "38a8f7e964a1f9d3ebbb7879af6fb0ce1972ef45",
        "complete": "fe00bd85605fa4bdddd404d3f6691f04660a3d73",
        "controller": {
            "commit": "b50733a3b0cb04bf81c7ecb0fb0a83ad970952fe",
            "path": "research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-eleven-obstructions-original/archive_original.py",
            "bytes": 43804,
            "sha256": "061287a56bee0457ceddf12f237ea06eae4fdcbcfd96bbbc44e73067e49033c1",
            "git_blob": "2c08009e73d41bc8c1308a6623815e31ca166f57",
            "git_blob_sha1": "2c08009e73d41bc8c1308a6623815e31ca166f57"
        },
        "genuine_review": {
            "commit": "e24ba5e9420d5c190a913e65de11e4db07ebee59",
            "path": "research/checkpoints/serotine95-eleven-obstructions-archive-independent-control-review/COMBINED_REVIEW.json",
            "bytes": 74695,
            "git_blob": "ce4692948cb04f6c0c9b9c4afb5d155de1bd8ebe",
            "git_blob_sha1": "ce4692948cb04f6c0c9b9c4afb5d155de1bd8ebe",
            "sha256": "ecdc764aaafeaefb062a4a61711969556c75585cf89fae87e144232859810d7d"
        }
    },
    "method_reference": {
        "controller_commit": "9dcd78dca3486749f3b2da41faa6d9df6349bca1",
        "controller_path": "research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-nine-fourteen-original/archive_original.py",
        "controller_sha256": "1621b33b4060e47483998775bec61b27e158fe1f19cc9c51058ed15f01b5ac4e",
        "independent_case_review": "67a1f7e23cf7e1cf0c42a962319fbd9a047b5998",
        "root_case_review": "6b87945f6aab21a82c5b5627188f1d85871f00bd",
        "activation_commit": "f14d3b6c822680f86e37ed0bf82ab4e35269c570",
        "execution_outcome_at_preparation": "SUCCESS",
        "completed_carrier": "a6ba29137887546c808cbf3a32438a953c84978c",
        "archival_run_id": 51957088858,
        "archival_job_id": 160641754250,
        "executed_control_bundle": "research/checkpoints/serotine95-affine-nine-consumers-native-gate/evidence/run-51948507121-1/original-byte-carrier/transport/CONTROL_BUNDLE.json",
        "executed_controller_bytes_match_preparation": True,
        "retirement_commit": "011aa6ac052d1842c519a37838e1c68a3ca60476",
        "execution_observation": {
            "commit": "011aa6ac052d1842c519a37838e1c68a3ca60476",
            "path": "research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-nine-fourteen-original/execution-51957088858-1/TRANSPORT_OBSERVATION.json",
            "bytes": 32620,
            "sha256": "46e73ccb7418bf8326921e4c39d8199c667a741808a8b1fe0b81b2ff511b0110",
            "git_blob": "b1b6d3a14560f40f7ce92db44a651363a8560c67",
            "git_blob_sha1": "b1b6d3a14560f40f7ce92db44a651363a8560c67"
        },
        "successful_ancestor": {
            "controller_commit": "fd757d056bef86e42375a2a8eb0ad15167acb0af",
            "controller_path": "research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-two-obstructions-original/archive_original.py",
            "controller_sha256": "2d37654d3c2d20111900981f55fa0f2fdfde7aead4904e5961fcb5af656dd3b7",
            "independent_case_review": "4cc5c178705c1e8448f573509e4ff43c80d31d61",
            "root_case_review": "16dd1968c056c9cf3c50ae623136effde7037ac7",
            "activation_commit": "cf00e71b29d1e5548fb61cc02d08c58fe815bd7e",
            "execution_outcome_at_preparation": "SUCCESS",
            "completed_carrier": "626d4fd81664bf659634ab48d2ce0a6c3e5cfb2e",
            "archival_run_id": 51947927175,
            "archival_job_id": 160613025659,
            "executed_control_bundle": "research/checkpoints/serotine95-affine-nine-consumers-native-gate/evidence/run-51943046501-1/original-byte-carrier/transport/CONTROL_BUNDLE.json",
            "executed_controller_bytes_match_preparation": True,
            "retirement_commit": "635d34a1dab908dac040eabac74b21f7e788ca17",
            "execution_observation": {
                "commit": "635d34a1dab908dac040eabac74b21f7e788ca17",
                "path": "research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-two-obstructions-original/execution-51947927175-1/TRANSPORT_OBSERVATION.json",
                "bytes": 29042,
                "sha256": "44c030d9dbfaad9ea7d6d09c0e019c3eb0ecb895631e27d5c3c6fcb426dae583",
                "git_blob": "697ad7475551a889da8318ec1a70691a3849d14b",
                "git_blob_sha1": "697ad7475551a889da8318ec1a70691a3849d14b"
            },
            "successful_ancestor": {
                "controller_commit": "ed6981915ca3df6106e7b5744b39ddacb89807d6",
                "controller_path": "research/checkpoints/serotine95-affine-nine-consumers-native-gate/transport-nine-two-original/archive_original.py",
                "controller_sha256": "7045e6ebb20369a925b5915dd0ba8be78b46d657e37cb01865488aee421bd5a3",
                "independent_case_review": "254caec6bdf14520851be5713767afe9a141339c",
                "root_case_review": "df87111f4d96baa354ad3ebb26c40735eefddd50",
                "activation_commit": "714d3a291b41473725b13d59d24fc7f57e555947",
                "execution_outcome_at_preparation": "SUCCESS",
                "successful_ancestor": {
                    "controller_commit": "db16329a24f6e7d7df5394891d2993b12045ef82",
                    "controller_path": "research/checkpoints/serotine95-outer-one-native-gate/transport-outer-one-original/archive_original.py",
                    "controller_sha256": "7a7fac4443178e4f5a0f7bc127f1ce986dfae58084b7b675b1124c52b91aa68b",
                    "independent_case_review": "08ad375227495c58365b40f1c8c7cc00f7ca3f3e",
                    "completed_carrier": "41cec6b853101d066174d6f075309020d51ec64a",
                    "executed_control_bundle": "research/checkpoints/serotine95-outer-one-native-gate/evidence/run-51904099539-1/original-byte-carrier/transport/CONTROL_BUNDLE.json",
                    "executed_controller_bytes_match_preparation": True
                },
                "completed_carrier": "331ec51375366889d8a8c583fc99c7cc6187af8c",
                "archival_run_id": 51944356763,
                "archival_job_id": 160601873996,
                "executed_controller_bytes_match_preparation": True
            }
        }
    },
    "reason": "First acquisition of the fixed original accepted-six/full10 artifact. Original run and job succeeded after all eighteen accepted compile/replay/imported-audit stages. Preserve all 237 predicted original members and all original ZIP bytes as five consecutive chunks. Whole-ZIP Git identity is computed only; no whole-ZIP blob is stored. Preserve all six source/object/receipt sets, including TwelveSevenNine needed by the separate FourteenThreeSix source. No accepted proof is recompiled or replayed. Trace and canonical replay key remain null."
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
    need(value.get("schema")=="p196-r95-fixed-original-six-profiles-chunk-request-v1","REQUEST_SCHEMA")
    need(value.get("status")=="FROZEN" and value.get("root_control_review")=="PASS","UNFROZEN_REQUEST")
    need(value.get("repository")==REPO and value.get("branch")==BRANCH,"REQUEST_REPOSITORY_OR_BRANCH")
    need(value.get("original")==ORIGINAL,"ORIGINAL_IDENTITY_CHANGED")
    need(value.get("storage_schema")==STORAGE_SCHEMA,"STORAGE_SCHEMA_CHANGED")
    need(value.get("storage_provenance")==STORAGE_PROVENANCE,"PHYSICAL2_PROVENANCE_CHANGED")
    need(value.get("original_artifact_acquisitions")=={"prior":0,"current":1,"total":1},
        "PHYSICAL2_ACQUISITION_SCOPE_CHANGED")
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
        self.out=Path(os.environ["RUNNER_TEMP"])/"r95-six-profiles-original-carrier"
        self.out.mkdir(parents=True,exist_ok=True)
        self.entries={}
        self.created={}
        self.metadata={}
        self.carrier_sha=None
        self.receipt={"schema":"p196-original-byte-carrier-receipt-v2","status":"IN_PROGRESS",
            "original":ORIGINAL,"carrier_prefix":CARRIER,"proof_native_commands":0,
            "artifact_download_attempts":0,"mathematical_acceptance":None,
            "storage_schema":STORAGE_SCHEMA,"storage_provenance":STORAGE_PROVENANCE,
            "original_zip_git_blob":None,"original_zip_path":None,"original_zip_git_blob_status":"ABSENT",
            "computed_original_zip_git_blob":None,"computed_original_zip_git_blob_status":"PENDING",
            "original_zip_expected_chunk_count":5,"ref_update_status":"NOT_ATTEMPTED"}
        self.opener=urllib.request.build_opener(NoRedirect())
        self.write_receipt()

    def remaining(self):
        remaining=BUDGET-(time.monotonic()-self.started)
        need(remaining>0,"ARCHIVAL_BUDGET_EXHAUSTED")
        return max(1,min(45,remaining))

    def write_receipt(self):
        self.receipt["original_artifact_acquisitions"]={"prior":0,
            "current":self.receipt["artifact_download_attempts"],
            "total":self.receipt["artifact_download_attempts"]}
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
        need(run.get("head_sha")==ORIGINAL["head_sha"] and run.get("head_branch")=="research/serotine95-affine-nine-consumers-r1-native-20261224","ORIGINAL_RUN_HEAD")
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
        need(len(raw)==ORIGINAL["artifact_bytes"] and sha(raw)==ORIGINAL["artifact_sha256"],
            "PHYSICAL2_ARCHIVE_IDENTITY_MISMATCH")
        need(self.receipt["artifact_download_attempts"]==1
            and self.receipt["original_artifact_acquisitions"]=={"prior":0,"current":1,"total":1},
            "PHYSICAL2_ACQUISITION_COUNT_MISMATCH")
        need("original-artifact.zip" not in self.entries,"WHOLE_ZIP_STORAGE_FORBIDDEN")
        computed_whole=git_blob(raw)
        self.receipt.update({"computed_original_zip_git_blob":computed_whole,
            "computed_original_zip_git_blob_status":"COMPUTED_ONLY"})
        self.write_receipt()
        chunks=[]
        for index,offset in enumerate(range(0,len(raw),CHUNK)):
            part=raw[offset:offset+CHUNK]
            path="archive_parts/part-"+str(index).zfill(4)+".bin"
            blob=self.blob(path,part,"unchanged-consecutive-original-zip-bytes")
            chunks.append({"index":index,"offset":offset,"path":path,"bytes":len(part),
                "sha256":sha(part),"git_blob":blob})
        need(len(chunks)==5 and chunks[-1]["bytes"]==543022,"FIXED_CHUNK_LAYOUT_MISMATCH")
        manifest={"schema":"p196-exact-consecutive-zip-chunks-v2","storage_schema":STORAGE_SCHEMA,
            "original":ORIGINAL,"original_zip_git_blob":None,"original_zip_path":None,
            "original_zip_git_blob_status":"ABSENT","computed_original_zip_git_blob":computed_whole,
            "computed_original_zip_git_blob_status":"COMPUTED_ONLY",
            "bytes":len(raw),"sha256":sha(raw),"chunk_bytes":CHUNK,"chunk_count":5,
            "original_artifact_acquisitions":dict(self.receipt["original_artifact_acquisitions"]),
            "storage_provenance":STORAGE_PROVENANCE,"chunks":chunks}
        manifest_raw=json_bytes(manifest)
        manifest_blob=self.blob("archive_parts/CHUNKS.json",manifest_raw,"transport-chunk-map")
        self.receipt.update({"original_zip_chunk_count":len(chunks),"original_zip_chunk_map":{
            "path":"archive_parts/CHUNKS.json","bytes":len(manifest_raw),
            "sha256":sha(manifest_raw),"git_blob":manifest_blob}})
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
        controls={}
        for path in (REQUEST_PATH,PACKET+"/archive_original.py",PACKET+"/expected_head_hook.py",TEMPLATE):
            raw=(ROOT/path).read_bytes()
            controls[path]={"bytes":len(raw),"sha256":sha(raw),"git_blob":git_blob(raw),
                "encoding":"base64","content":base64.b64encode(raw).decode("ascii")}
        need(len(controls)==4,"CONTROL_BUNDLE_CARDINALITY")
        self.blob("transport/CONTROL_BUNDLE.json",json_bytes({
            "schema":"p196-six-profiles-exact-transport-controls-v1","files":controls}),
            "exact-archival-activation-control-bundle")
        need("original-artifact.zip" not in self.entries,"WHOLE_ZIP_STORAGE_FORBIDDEN")
        storage_keys=("storage_schema","original_zip_git_blob","original_zip_path","original_zip_git_blob_status",
            "computed_original_zip_git_blob","computed_original_zip_git_blob_status",
            "original_archive_bytes","original_archive_sha256","original_zip_chunk_count",
            "original_zip_chunk_map","original_artifact_acquisitions","storage_provenance")
        inventory={"schema":"p196-carrier-file-inventory-v2","original":ORIGINAL,
            "files":dict(self.entries),"excludes":["FILE_MANIFEST.json","TRANSPORT_RECEIPT.json"],
            "mathematical_acceptance":None,**{key:self.receipt[key] for key in storage_keys}}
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
            "Archive unchanged original run 51951601528 accepted-six full10 evidence bytes; no proof execution",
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
    request={"schema":"p196-r95-fixed-original-six-profiles-chunk-request-v1",
        "storage_schema":STORAGE_SCHEMA,"storage_provenance":STORAGE_PROVENANCE,
        "original_artifact_acquisitions":{"prior":0,"current":1,"total":1},
        "status":"FROZEN","root_control_review":"PASS","repository":REPO,"branch":BRANCH,
        "original":dict(ORIGINAL),"carrier_prefix":CARRIER,"workflow":WORKFLOW,
        "proof_native_commands":0,"artifact_download_attempts":1,
        "publish_mode":"expected-head-nonforce-single-ref","expected_activation_parent_sha":old,
        "controller_sha256":"a"*64,"hook_sha256":"b"*64,"workflow_sha256":"c"*64}
    yes(lambda:validate_request(request))
    for change in ({"status":"UNFROZEN"},{"root_control_review":None},{"branch":"main"},
                   {"proof_native_commands":1},{"artifact_download_attempts":2},
                   {"expected_activation_parent_sha":None},{"controller_sha256":None},
                   {"storage_schema":"whole-zip"},{"storage_provenance":None},
                   {"original_artifact_acquisitions":{"prior":1,"current":1,"total":2}}):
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
