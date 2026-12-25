#!/usr/bin/env python3
"""Data-only fresh15 result bundle, after ordinary Actions artifact preservation.

This is the dynamic-stop successor to source recovery revision02. It is not the lost 68d8d62a source.
The only remote write is one ordinary non-force push of one new result ref.
No project source, solver, compiler, control, or original artifact is invoked.
"""
import hashlib, json, os, pathlib, re, subprocess, sys, time, urllib.error, urllib.request

REPO="taco-jpg/p196-algorithm"
API="https://api.github.com/repos/"+REPO
ROOT=pathlib.Path("/home/runner/work/_temp/p196_hosted_v18_production01")
CONTROL=pathlib.Path("/home/runner/work/_temp/p196_fresh15_zip_successor01")
OUT=pathlib.Path("/home/runner/work/_temp/p196_fresh15_result_bundle01")
RUN_ID=os.environ.get("GITHUB_RUN_ID","")
SOURCE_HEAD=os.environ.get("GITHUB_SHA","")
CHECKOUT=pathlib.Path(os.environ.get("GITHUB_WORKSPACE","/invalid"))/"artifact_publication_checkout"
CHUNK=512*1024
MAX_FILE=128*1024*1024
MAX_BYTES=768*1024*1024
MAX_FILES=8192
SHA40=re.compile(r"^[a-f0-9]{40}$")
SHA64=re.compile(r"^[a-f0-9]{64}$")
FORBIDDEN_BLOBS={"4fe300d499801f4154146c8e0cccf7ec20e57ec5","2fe22bc651962989a8061f919841aeea8764714f","804ecdfeacf1b7e637a1374f886d679ba4ec557f","44d6757cea4e5d99cae0bf18ff8d6d3619b16704","2b4fdfb7a0d6437f8db24b16021dcafcfb93d525","cf05868e84198f8665bb18a5f516973aa2121cd1","7b48d3cade5bb9cdb05a9fb0bf1425ba7c55d7d1"}
FORBIDDEN_TREES={"6a45f12e6cea4490fafa691a6858ff6cd6bb6ca6","baf78fce225fccf7f45282897f5bacd32c206ac7","d7142320ef401366e76effcbac87e31590afe615","f6a131569798cb31d5c233c9de85fff491a19889"}
ORIGINAL_ARTIFACTS={17871660520,17870534181}
PROFILE={'kind': 'ACTIONS_ARTIFACT_FIRST_LOCAL_GIT_BUNDLE_ONE_TEMP_REF', 'capture_snapshot_schema': 'p196-fresh15-local-artifact-capture-v2', 'result_blob_tree_commit_rest_posts': 0, 'capture_artifact_before_bundle': True, 'control_artifact_before_bundle': True, 'bundle_artifact_before_push': True, 'temporary_ref_prefix': 'refs/heads/p196-hosted-v18-artifact-result15-', 'ordinary_nonforce_push_attempts': 1, 'main_mutations': 0, 'automatic_push_retry': False, 'unknown_push_outcome_stops': True, 'original_artifact_endpoint_requests': 0, 'new_run_artifact_metadata_get_only': True, 'original_zip_members_reposted': False, 'controller_success_before_result_checkout': True, 'controller_dynamic_hold_blocks_all_result_network': True, 'controller_dynamic_stop_schema': 'p196-fresh15-controller-publication-stop-v1', 'dynamic_mutation_identity_evidence_preserved': True, 'local_artifact_preservation_unconditional': True}
started=time.monotonic()
mode=None
push_started=False
network_stopped=False
controller_gate_passed=False

def require(ok,message):
    if not ok: raise RuntimeError(message)

def sha(raw): return hashlib.sha256(raw).hexdigest()
def canonical(value): return (json.dumps(value,ensure_ascii=False,separators=(",",":"),allow_nan=False)+"\n").encode("utf-8")
def blob_oid(raw): return hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()

def file_sha(path):
    h=hashlib.sha256()
    with open(path,"rb") as stream:
        for raw in iter(lambda:stream.read(65536),b""): h.update(raw)
    return h.hexdigest()

def sync_dir(path):
    fd=os.open(path,os.O_RDONLY)
    try: os.fsync(fd)
    finally: os.close(fd)

def save_new(path,raw):
    path=pathlib.Path(path)
    path.parent.mkdir(parents=True,exist_ok=True,mode=0o700)
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    try:
        with os.fdopen(fd,"wb",closefd=False) as stream:
            stream.write(raw); stream.flush()
        os.fsync(fd)
    finally: os.close(fd)
    sync_dir(path.parent)

def safe_name(name):
    require(isinstance(name,str) and name and not name.startswith("/") and
            "\\" not in name and not any(ord(c)<32 or ord(c)==127 for c in name) and
            all(x not in ("",".","..") for x in name.split("/")) and
            pathlib.PurePosixPath(name).as_posix()==name,"Safe exact relative file path")
    return name

def read_file(path,maximum=8*1024*1024):
    path=pathlib.Path(path)
    require(path.is_file() and not path.is_symlink() and path.stat().st_size<=maximum,"Bounded regular file")
    return path.read_bytes()

def json_raw(raw):
    def pairs(items):
        result={}
        for key,value in items:
            require(key not in result,"Duplicate JSON key")
            result[key]=value
        return result
    return json.loads(raw,object_pairs_hook=pairs)

def journal(status,**fields):
    directory=OUT/"journal"
    directory.mkdir(exist_ok=True,mode=0o700)
    number=len(list(directory.glob("*.json")))+1
    save_new(directory/("%06d.json"%number),canonical({"schema":"p196-fresh15-bundle-event-v2","sequence":number,"status":status,"mode":mode,**fields}))

def git(arguments,input_bytes=None,ok=(0,),timeout=120,extra_env=None):
    require(time.monotonic()-started+timeout<600,"Bounded publication helper time; stop before a new command")
    require(controller_gate_passed and not network_stopped,
            "The controller and publisher access/mutation gates must be clear before any Git command")
    command=["git","-C",str(CHECKOUT),*arguments]
    environment={k:v for k,v in os.environ.items() if not k.startswith("GIT_TRACE") and k not in ("GIT_CURL_VERBOSE","GIT_TRACE_PACKET")}
    environment.update({"GIT_TERMINAL_PROMPT":"0","GIT_OPTIONAL_LOCKS":"0"})
    if extra_env: environment.update(extra_env)
    journal("GIT_COMMAND_START",arguments=arguments,input_bytes=0 if input_bytes is None else len(input_bytes),input_sha256=None if input_bytes is None else sha(input_bytes))
    try:
        result=subprocess.run(command,input=input_bytes,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=timeout,env=environment,check=False)
    except subprocess.TimeoutExpired:
        journal("GIT_COMMAND_TIMEOUT_OUTCOME_UNKNOWN",arguments=arguments,automatic_retry=False)
        raise RuntimeError("Git command timed out; preserve unknown outcome without retry") from None
    require(len(result.stdout)<=4*1024*1024 and len(result.stderr)<=1024*1024,"Bounded Git response")
    journal("GIT_COMMAND_EXIT",arguments=arguments,exit_code=result.returncode,stdout=result.stdout.decode("utf-8","replace"),stderr=result.stderr.decode("utf-8","replace"))
    require(result.returncode in ok,"Git command failed; no retry: "+arguments[0])
    return result

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        raise RuntimeError("Artifact metadata redirect refused")

def artifact_metadata(kind):
    global network_stopped
    require(controller_gate_passed and kind in ("CAPTURE","TRANSPORT","BUNDLE") and not network_stopped,
            "Only new-run artifact metadata after the controller publication gate")
    identifier=os.environ.get("P196_"+kind+"_ARTIFACT_ID","")
    digest=os.environ.get("P196_"+kind+"_ARTIFACT_DIGEST","").removeprefix("sha256:")
    require(identifier.isdigit() and int(identifier)>0 and int(identifier) not in ORIGINAL_ARTIFACTS and SHA64.fullmatch(digest),
            "Exact successful current upload ID/digest; no original artifact endpoint")
    require(not (OUT/("ARTIFACT_"+kind+".json")).exists(),"One metadata observation per new artifact")
    url=API+"/actions/artifacts/"+identifier
    token=os.environ.get("GITHUB_TOKEN","")
    require(token,"Scoped normal Actions token")
    journal("NEW_ARTIFACT_METADATA_GET_START",kind=kind,artifact_id=int(identifier))
    request=urllib.request.Request(url,method="GET",headers={"Authorization":"Bearer "+token,"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-fresh15-artifact-bundle"})
    try:
        with urllib.request.build_opener(NoRedirect).open(request,timeout=90) as response:
            raw=response.read(1024*1024+1)
            headers={k:v for k,v in response.headers.items() if k.lower().startswith("x-ratelimit-") or k.lower() in ("retry-after","date")}
        require(len(raw)<=1024*1024,"Bounded artifact metadata")
    except urllib.error.HTTPError as error:
        network_stopped=True
        raw=error.read(16384)
        journal("ARTIFACT_METADATA_HTTP_STOP",kind=kind,http_status=error.code,headers={k:v for k,v in error.headers.items() if k.lower().startswith("x-ratelimit-") or k.lower() in ("retry-after","date")},body=raw.decode("utf-8","replace"),automatic_retry=False)
        raise RuntimeError("Artifact metadata GET failed; no retry") from None
    except BaseException:
        network_stopped=True
        raise
    value=json_raw(raw)
    label={"CAPTURE":"Exact","TRANSPORT":"Transport","BUNDLE":"Bundle"}[kind]
    expected_name="P196_HostedV18_Fresh15_"+label+"_"+RUN_ID+"_1"
    require(value.get("id")==int(identifier) and value.get("name")==expected_name and
            value.get("expired") is False and value.get("digest")=="sha256:"+digest and
            type(value.get("size_in_bytes")) is int and 0<value["size_in_bytes"]<=1024**3 and
            value.get("workflow_run",{}).get("id")==int(RUN_ID) and
            value["workflow_run"].get("head_sha")==SOURCE_HEAD,
            "Uploaded artifact metadata binds this exact source/run and action output digest")
    save_new(OUT/("ARTIFACT_"+kind+".json"),raw)
    journal("NEW_ARTIFACT_METADATA_VERIFIED",kind=kind,artifact_id=int(identifier),sha256=sha(raw),headers=headers)
    return {"artifact_id":int(identifier),"name":expected_name,"sha256":digest,"bytes":value["size_in_bytes"],"api_metadata_sha256":sha(raw),"github_run_id":int(RUN_ID),"source_head":SOURCE_HEAD}

def invocation_preflight(invocation_file,pin):
    require(os.environ.get("GITHUB_REPOSITORY")==REPO and os.environ.get("GITHUB_EVENT_NAME")=="push" and
            os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and RUN_ID.isdigit() and SHA40.fullmatch(SOURCE_HEAD),
            "Exact first-attempt source workflow")
    raw=read_file(invocation_file)
    require(SHA64.fullmatch(pin) and sha(raw)==pin,"Exact reviewed invocation")
    invocation=json_raw(raw)
    require(invocation.get("schema")=="p196-hosted-v18-complete14-zip-successor-invocation-v2" and
            invocation.get("status")=="FROZEN_REVIEWED_FOR_ONE_FRESH15_JOB" and
            os.environ.get("GITHUB_REF")=="refs/heads/"+invocation["branch"] and
            invocation.get("artifact_publication_profile")==PROFILE and
            invocation.get("forbidden_original_blob_oids")==sorted(FORBIDDEN_BLOBS) and
            invocation.get("forbidden_original_tree_oids")==sorted(FORBIDDEN_TREES),
            "Reviewed artifact-first publication and all inherited no-rePOST identities")
    event=json_raw(read_file(os.environ["GITHUB_EVENT_PATH"],2*1024*1024))
    require(event.get("created") is True and event.get("deleted") is False and
            event.get("before")=="0"*40 and event.get("after")==SOURCE_HEAD,"First branch creation only")
    require(file_sha(pathlib.Path(__file__).resolve())==invocation["transport_source_hashes"]["publish_artifact_bundle.py"],
            "Exact separately reviewed publication source")
    return invocation,raw

def preflight(invocation_file,pin):
    invocation,raw=invocation_preflight(invocation_file,pin)
    controller_snapshot(pin)
    require(CHECKOUT.is_dir() and not CHECKOUT.is_symlink(),"Separate normal Actions checkout")
    head=git(["rev-parse","HEAD"]).stdout.decode().strip()
    require(head==SOURCE_HEAD,"Publication starts at the actual isolated activation head")
    paths=git(["ls-tree","-r","--name-only",SOURCE_HEAD]).stdout.decode().splitlines()
    require(paths==sorted(invocation.get("activation_file_paths",[])) and len(paths)==10,
            "Exactly the ten final independently reviewed activation files")
    prefix="research/checkpoints/13b-hosted-v18-production/ordinal15_artifact_results/run"+RUN_ID+"/"
    require(not git(["ls-tree","-r","--name-only",SOURCE_HEAD,"--",prefix]).stdout,
            "Fresh result prefix absent from source tree")
    return invocation,raw,prefix

def controller_snapshot(pin):
    """Local-only check, required before checkout, metadata GETs and push."""
    global controller_gate_passed
    controller_gate_passed=False
    require(os.environ.get("P196_CONTROLLER_OUTCOME")=="success",
            "Only a successful controller step permits result publication network work")
    raw=read_file(CONTROL/"CAPTURE_FINAL.json")
    snapshot=json_raw(raw)
    require(snapshot.get("schema")=="p196-fresh15-local-artifact-capture-v2" and
            snapshot.get("status")=="EXACT_LOCAL_SNAPSHOT_PENDING_ACTIONS_ARTIFACT" and
            snapshot.get("stage")=="final" and snapshot.get("github_run_id")==int(RUN_ID) and
            snapshot.get("source_head")==SOURCE_HEAD and snapshot.get("invocation_sha256")==pin and
            snapshot.get("failure") is None and snapshot.get("original14_replayed") is False and
            snapshot.get("result_tree_or_blob_posts")==snapshot.get("result_commit_or_ref_mutations")==0 and
            snapshot.get("forbidden_original_blob_oids")==sorted(FORBIDDEN_BLOBS) and
            snapshot.get("forbidden_original_tree_oids")==sorted(FORBIDDEN_TREES),
            "Exact successful final local snapshot; a failed or absent snapshot forbids result network work")
    state=snapshot.get("publication_network_state")
    require(isinstance(state,dict) and state.get("schema")=="p196-fresh15-controller-publication-stop-v1" and
            state.get("hold_active") is False and state.get("network_publication_allowed") is True and
            state.get("controller_failure_present") is False and state.get("network_limit_stop") is False and
            state.get("network_limit_evidence")=={} and state.get("mutation_stop") is False and
            state.get("mutation_failure_records")==[] and state.get("immutable_blob_failures")==[] and
            state.get("dynamic_do_not_publish_oid_candidates")==[] and
            state.get("unobserved_oid_inferred") is False and state.get("artifact_preservation_required") is True,
            "The controller's access or uncertain-mutation hold blocks every later result network operation")
    posts=state.get("post_attempt_records")
    require(isinstance(posts,list) and all(isinstance(row,dict) and
            row.get("status")=="RETURNED_PARSED_RESPONSE_NOT_INDEPENDENTLY_VERIFIED" and
            row.get("automatic_retry") is False and row.get("unobserved_oid_inferred") is False
            for row in posts),"No pending or failed controller POST may cross the publication gate")
    require(not any((CONTROL/name).exists() for name in ("FRESH15_FAILURE.json","PRESERVATION_FAILURE.json")),
            "Local controller failure evidence is a permanent publication stop for this run")
    controller_gate_passed=True
    return snapshot,raw

def guard(invocation_file,pin):
    invocation,raw=invocation_preflight(invocation_file,pin)
    snapshot,snapshot_raw=controller_snapshot(pin)
    receipt={"schema":"p196-fresh15-local-publication-gate-v1",
             "status":"PASS_LOCAL_CONTROLLER_STATE_BEFORE_RESULT_CHECKOUT",
             "source_head":SOURCE_HEAD,"github_run_id":int(RUN_ID),"invocation_sha256":pin,
             "snapshot_sha256":sha(snapshot_raw),"snapshot_bytes":len(snapshot_raw),
             "controller_outcome":"success","network_calls":0,"result_checkout_performed":False,
             "publication_hold_active":False,"artifact_preservation_unconditional":True}
    save_new(CONTROL/"PUBLICATION_LOCAL_GUARD.json",canonical(receipt))
    output=os.environ.get("GITHUB_OUTPUT","")
    require(output and pathlib.Path(output).is_file() and not pathlib.Path(output).is_symlink(),
            "Actions-provided local output file is required for the checkout gate")
    with open(output,"ab") as stream:
        stream.write(b"network_allowed=true\n"); stream.flush(); os.fsync(stream.fileno())
    print(json.dumps(receipt,separators=(",",":")),flush=True)


def object_set(result,base):
    lines=git(["rev-list","--objects",result,"^"+base]).stdout.decode().splitlines()
    oids=sorted({line.split(" ",1)[0] for line in lines})
    require(oids and all(SHA40.fullmatch(oid) for oid in oids) and len(oids)<=20000,"Bounded exact new object closure")
    require(not (set(oids)&(FORBIDDEN_BLOBS|FORBIDDEN_TREES)),"No forbidden original object may enter a result push")
    checked=git(["cat-file","--batch-check=%(objectname) %(objecttype) %(objectsize)"],("\n".join(oids)+"\n").encode()).stdout.decode().splitlines()
    rows=[]
    for oid,line in zip(oids,checked):
        fields=line.split()
        require(len(fields)==3 and fields[0]==oid and fields[1] in ("blob","tree","commit") and fields[2].isdigit(),"Exact reachable object metadata")
        rows.append({"oid":oid,"type":fields[1],"bytes":int(fields[2])})
    require(len(rows)==len(oids)==len(checked),"Every new reachable object checked")
    return rows

def prepare(invocation_file,pin):
    require(not OUT.exists() and not OUT.is_symlink(),"Create-only preparation directory; no repeat")
    OUT.mkdir(mode=0o700); sync_dir(OUT.parent)
    save_new(OUT/"PREPARATION_CLAIM.record",canonical({"run":RUN_ID,"source":SOURCE_HEAD,"retry":False}))
    invocation,invocation_raw,prefix=preflight(invocation_file,pin)
    snapshot,snapshot_raw=controller_snapshot(pin)
    capture_artifact=artifact_metadata("CAPTURE")
    control_artifact=artifact_metadata("TRANSPORT")
    rows=snapshot.get("files")
    require(isinstance(rows,list) and len(rows)==snapshot.get("file_count") and len(rows)<=MAX_FILES,
            "Bounded complete snapshot")
    names=[safe_name(row.get("path")) for row in rows]
    require(names==sorted(names) and len(set(names))==len(names),"All snapshot names unique and sorted")
    actual=[]
    for file in ROOT.rglob("*"):
        require(not file.is_symlink(),"No capture symlink")
        if file.is_file(): actual.append(file.relative_to(ROOT).as_posix())
    require(sorted(actual)==names,"No original or new file is missing from the uploaded snapshot")
    index_pin=invocation["original_member_index"]
    index_raw=read_file(CONTROL/"component_cache"/(index_pin["sha256"]+".bin"))
    require(len(index_raw)==index_pin["bytes"] and sha(index_raw)==index_pin["sha256"],"Exact cached original complete index; no new original request")
    index=json_raw(index_raw)
    original={row["name"]:row for row in index["members"]}
    require(len(original)==5112 and index.get("member_count")==5112 and
            index.get("total_uncompressed_bytes")==630327667 and
            index.get("original_zip_sha256")=="b1f3bcbeeffe2499a460ef53c70f30dc01ac661081776431af9040a15af2371a" and
            set(original)<=set(names),"Complete original14 ancestor remains present")
    mutable={"native_journal/values/"+sha(key.encode())+".json" for key in ("p196_neutral_fixed_carry_checkpoint","p196_original_compatible17413_v18_state0","p196_original_compatible17413_v18_compact0","p196_original_compatible17413_v18_result0")}
    entries={}
    mapped=[]
    total=0
    def preserve(raw,path):
        safe_name(path)
        oid=blob_oid(raw)
        require(oid not in FORBIDDEN_BLOBS,"No forbidden blob even under a new alias")
        if path in entries:
            require(entries[path]==oid,"One exact file mapping")
            return oid
        result=git(["hash-object","-w","--stdin"],raw).stdout.decode().strip()
        require(result==oid,"Exact local Git blob")
        entries[path]=oid
        return oid
    for row in rows:
        name=row["path"]; file=ROOT/name
        require(type(row.get("bytes")) is int and 0<=row["bytes"]<=MAX_FILE and SHA64.fullmatch(row.get("sha256","")) and
                file.stat().st_size==row["bytes"] and file_sha(file)==row["sha256"],"Exact uploaded snapshot file bytes")
        total+=row["bytes"]
        prior=original.get(name)
        unchanged=prior is not None and prior["bytes"]==row["bytes"] and prior["sha256"]==row["sha256"]
        expected_storage="ORIGINAL14_ZIP_MEMBER" if unchanged else "NEW_OR_CHANGED_LOCAL_FILE"
        require(row.get("storage")==expected_storage,"Truthful original/changed storage category")
        if unchanged:
            mapped.append({**row,"original_zip_member":name})
            continue
        require(prior is None or name in mutable,"Only the same four original active envelopes may change")
        whole=hashlib.sha1(b"blob "+str(row["bytes"]).encode()+b"\0")
        with open(file,"rb") as stream:
            for raw in iter(lambda:stream.read(65536),b""): whole.update(raw)
        require(whole.hexdigest() not in FORBIDDEN_BLOBS,"No forbidden whole-file content may be republished in parts")
        parts=[]; offset=0
        with open(file,"rb") as stream:
            while True:
                raw=stream.read(CHUNK)
                if not raw: break
                oid=blob_oid(raw); path=prefix+"parts/"+oid
                preserve(raw,path)
                parts.append({"index":len(parts),"offset":offset,"bytes":len(raw),"sha256":sha(raw),"git_blob_sha1":oid,"path":path})
                offset+=len(raw)
        require(offset==row["bytes"],"Every new/changed byte mapped in exact parts")
        mapped.append({**row,"parts":parts})
    require(total==snapshot.get("total_bytes") and total<=MAX_BYTES,"Exact complete captured byte count")
    manifest={"schema":"p196-fresh15-artifact-backed-result-v2","status":"EXACT_LOCAL_BUNDLE_PREPARED_REMOTE_PUBLICATION_PENDING",
              "github_run_id":int(RUN_ID),"source_head":SOURCE_HEAD,"ordinal":15,
              "capture_artifact":capture_artifact,"control_artifact":control_artifact,
              "snapshot_sha256":sha(snapshot_raw),"snapshot_bytes":len(snapshot_raw),
              "original14_capture":invocation["seed_capture"],"original14_acceptance":invocation["seed_capture_root_acceptance"],
              "original14_collector_packet":invocation["original14_collector_packet"],"original14_member_index":index_pin,
              "file_count":len(mapped),"total_bytes":total,"files":mapped,
              "current_ordinal":snapshot["current_ordinal"],"run_commands_started":snapshot["run_commands_started"],
              "run_commands_exited":snapshot["run_commands_exited"],"snapshot_failure":snapshot["failure"],
              "new_result_rest_posts":0,"original14_replayed":False,"automatic_retry":False,
              "acceptance":"ORIGINAL_DATA_ONLY_REQUIRES_INDEPENDENT_OUTCOME_BINDING","solver_outcome_inferred":False,
              "forbidden_original_blob_oids":sorted(FORBIDDEN_BLOBS),"forbidden_original_tree_oids":sorted(FORBIDDEN_TREES),
              "external_unknown_tree_lineage":invocation["external_unknown_tree_lineage"]}
    for name,raw in (("RESULT_MANIFEST.record",canonical(manifest)),("CAPTURE_FINAL.record",snapshot_raw),("INVOCATION.record",invocation_raw)):
        preserve(raw,prefix+name)
    index_file=OUT/"result.index"
    env={"GIT_INDEX_FILE":str(index_file)}
    git(["read-tree",SOURCE_HEAD],extra_env=env)
    info=b"".join(("100644 "+oid+"\t"+path+"\0").encode() for path,oid in sorted(entries.items()))
    git(["update-index","-z","--index-info"],info,extra_env=env)
    tree=git(["write-tree"],extra_env=env).stdout.decode().strip()
    require(SHA40.fullmatch(tree) and tree not in FORBIDDEN_TREES,"New local result tree, never an unresolved original tree")
    delta=git(["diff-tree","--no-commit-id","--name-status","-r",SOURCE_HEAD,tree]).stdout.decode().splitlines()
    require(sorted(delta)==sorted("A\t"+path for path in entries),"Only exact fresh result-prefix additions")
    timestamp=git(["show","-s","--format=%cI",SOURCE_HEAD]).stdout.decode().strip()
    commit_env={"GIT_AUTHOR_NAME":"P196 data preservation","GIT_AUTHOR_EMAIL":"p196-data@users.noreply.github.com","GIT_COMMITTER_NAME":"P196 data preservation","GIT_COMMITTER_EMAIL":"p196-data@users.noreply.github.com","GIT_AUTHOR_DATE":timestamp,"GIT_COMMITTER_DATE":timestamp}
    result=git(["commit-tree",tree,"-p",SOURCE_HEAD],b"P196 fresh15 exact artifact-backed original data\n",extra_env=commit_env).stdout.decode().strip()
    require(SHA40.fullmatch(result),"Exact local result commit")
    ref=PROFILE["temporary_ref_prefix"]+RUN_ID
    git(["update-ref",ref,result,"0"*40])
    objects=object_set(result,SOURCE_HEAD)
    bundle_dir=OUT/"bundle_payload"; bundle_dir.mkdir(mode=0o700)
    bundle=bundle_dir/"RESULT.bundle"
    git(["bundle","create",str(bundle),ref,"^"+SOURCE_HEAD],timeout=120)
    git(["bundle","verify",str(bundle)])
    heads=git(["bundle","list-heads",str(bundle)]).stdout.decode().strip()
    require(heads==result+" "+ref,"Bundle advertises only the exact temporary result ref")
    with open(bundle,"rb") as stream: os.fsync(stream.fileno())
    sync_dir(bundle_dir)
    prepared={"schema":"p196-fresh15-prepared-result-bundle-v2","status":"PREPARED_AFTER_CAPTURE_AND_CONTROL_UPLOAD_BEFORE_BUNDLE_UPLOAD_OR_PUSH",
              "github_run_id":int(RUN_ID),"source_head":SOURCE_HEAD,"invocation_sha256":pin,
              "result_commit":result,"result_tree":tree,"result_ref":ref,"result_prefix":prefix,
              "snapshot_sha256":sha(snapshot_raw),"controller_publication_hold_active":False,
              "bundle":{"path":str(bundle),"bytes":bundle.stat().st_size,"sha256":file_sha(bundle)},
              "objects":objects,"object_count":len(objects),"added_paths":[{"path":path,"blob":oid} for path,oid in sorted(entries.items())],
              "capture_artifact":capture_artifact,"control_artifact":control_artifact,
              "original14_replayed":False,"original_artifact_requests":0,"result_rest_mutations":0,"push_attempts":0,
              "automatic_retry":False,"main_mutations":0}
    raw=canonical(prepared)
    save_new(OUT/"PREPARED_RESULT.record",raw)
    save_new(bundle_dir/"PREPARED_RESULT.record",raw)
    journal("RESULT_BUNDLE_READY_FOR_ARTIFACT_UPLOAD",result_commit=result,sha256=prepared["bundle"]["sha256"])

def push(invocation_file,pin):
    global push_started
    require(OUT.is_dir() and not OUT.is_symlink() and (OUT/"PREPARED_RESULT.record").is_file(),"One prior local preparation")
    invocation,raw,prefix=preflight(invocation_file,pin)
    prepared=json_raw(read_file(OUT/"PREPARED_RESULT.record"))
    require(prepared.get("schema")=="p196-fresh15-prepared-result-bundle-v2" and
            prepared.get("source_head")==SOURCE_HEAD and prepared.get("github_run_id")==int(RUN_ID) and
            prepared.get("invocation_sha256")==pin and prepared.get("push_attempts")==0,
            "Exact once-prepared source/input/result bundle")
    snapshot,snapshot_raw=controller_snapshot(pin)
    require(prepared.get("snapshot_sha256")==sha(snapshot_raw) and
            prepared.get("controller_publication_hold_active") is False,
            "The same clear controller snapshot is required before bundle metadata or a push")
    bundle=pathlib.Path(prepared["bundle"]["path"])
    require(bundle==OUT/"bundle_payload"/"RESULT.bundle" and bundle.stat().st_size==prepared["bundle"]["bytes"] and
            file_sha(bundle)==prepared["bundle"]["sha256"],"Exact already-uploaded bundle bytes")
    result,ref=prepared["result_commit"],prepared["result_ref"]
    require(SHA40.fullmatch(result) and ref==PROFILE["temporary_ref_prefix"]+RUN_ID and
            prepared["result_prefix"]==prefix,"Only this run's dedicated result reference")
    require(object_set(result,SOURCE_HEAD)==prepared["objects"],"All new reachable objects rechecked before any push")
    bundle_artifact=artifact_metadata("BUNDLE")
    remote=git(["ls-remote","--exit-code","--refs","origin",ref],ok=(0,2))
    require(remote.returncode==2 and not remote.stdout,"Result ref absent immediately before its sole non-force creation")
    claim={"schema":"p196-fresh15-result-push-claim-v2","status":"PUSH_OUTCOME_UNKNOWN_UNTIL_EXACT_READBACK_NEVER_RETRY",
           "source_head":SOURCE_HEAD,"result_commit":result,"result_ref":ref,"bundle_artifact":bundle_artifact,
           "bundle_sha256":prepared["bundle"]["sha256"],"automatic_retry":False,"force":False}
    save_new(OUT/"PUSH_CLAIM.record",canonical(claim))
    push_started=True
    response=git(["push","--porcelain","origin",result+":"+ref],timeout=120)
    require("[new branch]" in response.stdout.decode("utf-8","replace"),"The one push created a new result branch")
    back=git(["ls-remote","--exit-code","--refs","origin",ref]).stdout.decode().strip()
    require(back==result+"\t"+ref,"Exact temporary result ref readback")
    save_new(OUT/"PUBLICATION_RECEIPT.record",canonical({**claim,"status":"EXACT_TEMPORARY_RESULT_REFERENCE_PUBLISHED_AFTER_ALL_THREE_ARTIFACTS",
             "push_attempts":1,"main_mutations":0,"original14_replayed":False,"result_rest_mutations":0}))
    journal("TEMPORARY_RESULT_PUBLISHED_EXACTLY_ONCE",result_commit=result,result_ref=ref,main_mutations=0)

if __name__=="__main__":
    try:
        require(len(sys.argv)==4 and sys.argv[1] in ("guard","prepare","push"),"Usage: publish_artifact_bundle.py guard|prepare|push INVOCATION.json SHA256")
        mode=sys.argv[1]
        if mode=="guard": guard(sys.argv[2],sys.argv[3])
        elif mode=="prepare": prepare(sys.argv[2],sys.argv[3])
        else: push(sys.argv[2],sys.argv[3])
    except BaseException as error:
        failure={"schema":"p196-fresh15-bundle-failure-v2","status":"PUSH_UNKNOWN_NEVER_REPEAT" if push_started else "DATA_PUBLICATION_STOPPED_NO_RETRY",
                 "mode":mode,"error_type":type(error).__name__,"error":str(error),"push_started":push_started,"automatic_retry":False,
                 "original14_replayed":False,"original_artifact_requests":0,"source_invocations":0,"main_mutations":0}
        if mode=="guard" and CONTROL.is_dir() and not CONTROL.is_symlink():
            try: save_new(CONTROL/"PUBLISHER_GUARD_FAILURE.json",canonical(failure))
            except BaseException: pass
        if OUT.is_dir() and not OUT.is_symlink():
            try: save_new(OUT/((mode or "preflight")+"_FAILURE.record"),canonical(failure))
            except BaseException: pass
        print(json.dumps(failure,separators=(",",":")),file=sys.stderr,flush=True)
        raise
