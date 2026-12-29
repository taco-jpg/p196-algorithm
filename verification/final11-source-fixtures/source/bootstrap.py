import base64, hashlib, json, os, pathlib, re, stat, time, urllib.error, urllib.request
REPOSITORY = "taco-jpg/p196-algorithm"
PARENT = "682d49d01b369983335b0ed353319161e884b9f0"
BRANCH = "maintenance/final11-source-fixtures301-f26-f28-r1"
HELPER = {"bytes":34662,"sha256":"0156a4c44bf62388ef504bffadd6ba18150d0d5d466c0a261cf05f4430c77dae","git_blob":"f7f2ce4e56e140fa1b58ce88b7b723152530e847"}
MAX_RESPONSE = 4*1024*1024
deadline = time.monotonic()+90
calls = []
def need(ok, message):
    if not ok:
        raise RuntimeError(message)
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def strict(raw):
    def unique(pairs):
        value={}
        for key,item in pairs:
            need(key not in value,"Duplicate JSON key")
            value[key]=item
        return value
    def invalid(_):
        raise ValueError("Nonfinite JSON")
    return json.loads(raw,object_pairs_hook=unique,parse_constant=invalid)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kwargs):
        raise RuntimeError("Git redirect rejected")
def api(suffix):
    need(suffix.startswith("/git/") and len(calls)<8 and time.monotonic()<deadline,
         "Exact bounded Git-only bootstrap")
    token=os.environ.get("GH_TOKEN","")
    need(token and "\r" not in token and "\n" not in token,"Credential unavailable")
    request=urllib.request.Request("https://api.github.com/repos/"+REPOSITORY+suffix,
        headers={"Authorization":"Bearer "+token,"Accept":"application/vnd.github+json",
                 "X-GitHub-Api-Version":"2022-11-28"})
    try:
        with urllib.request.build_opener(NoRedirect()).open(request,timeout=min(20,max(0.1,deadline-time.monotonic()))) as response:
            raw=response.read(MAX_RESPONSE+1)
            status=response.status
    except urllib.error.HTTPError as error:
        raise RuntimeError("Git bootstrap status "+str(error.code)) from None
    need(status==200 and len(raw)<=MAX_RESPONSE,"Complete bounded Git response required")
    value=strict(raw)
    calls.append({"method":"GET","path":suffix,"status":status,"response_identity":pin(raw)})
    return value
def blob(sha,expected=None):
    need(re.fullmatch("[0-9a-f]{40}",sha),"Exact source blob required")
    value=api("/git/blobs/"+sha)
    need(value.get("sha")==sha and value.get("encoding")=="base64","Blob envelope differs")
    raw=base64.b64decode(value["content"].replace("\n",""),validate=True)
    need(pin(raw)["git_blob"]==sha and (expected is None or pin(raw)==expected),"Whole source pin differs")
    return raw
def write(path,raw):
    with os.fdopen(os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600),"wb") as stream:
        stream.write(raw);stream.flush();os.fsync(stream.fileno())
    need(path.read_bytes()==raw,"Seed literal readback differs")
os.umask(0o077)
need(os.environ.get("GITHUB_REPOSITORY")==REPOSITORY and os.environ.get("GITHUB_EVENT_NAME")=="push"
     and os.environ.get("GITHUB_RUN_ATTEMPT")=="1"
     and os.environ.get("GITHUB_REF")=="refs/heads/"+BRANCH,"Fixed attempt1 push required")
sha=os.environ["GITHUB_SHA"];run=os.environ["GITHUB_RUN_ID"]
need(re.fullmatch("[0-9a-f]{40}",sha) and run.isdigit(),"Exact controller/run selectors required")
event_path=pathlib.Path(os.environ["GITHUB_EVENT_PATH"])
need(event_path.stat().st_size<=1048576,"Bounded event required")
event=strict(event_path.read_bytes())
need(event.get("created") is False and event.get("deleted") is False and event.get("forced") is False
     and event.get("before")==PARENT and event.get("after")==sha
     and event.get("ref")=="refs/heads/"+BRANCH,"Exact nonforce first update required")
ref=api("/git/ref/heads/"+BRANCH)
need(ref["ref"]=="refs/heads/"+BRANCH and ref["object"]["type"]=="commit"
     and ref["object"]["sha"]==sha,"Active source branch changed")
commit=api("/git/commits/"+sha)
need(commit["sha"]==sha and [p["sha"] for p in commit["parents"]]==[PARENT],
     "Actual sole reviewed parent required")
tree=api("/git/trees/"+commit["tree"]["sha"]+"?recursive=1")
need(not tree.get("truncated") and tree["sha"]==commit["tree"]["sha"],"Complete current controller tree required")
rows={row["path"]:row for row in tree["tree"] if row["type"]=="blob"}
required={".github/workflows/final11-source-fixtures.yml","SOURCE.json","INPUT.json","AUTHORITY.json"}
need(set(rows)==required and len(rows)==len([row for row in tree["tree"] if row["type"]=="blob"])
     and all(row["mode"]=="100644" for row in rows.values())
     and all(row["type"] in ("tree","blob") for row in tree["tree"])
     and {row["path"] for row in tree["tree"] if row["type"]=="tree"}=={".github",".github/workflows"},
     "Exactly four reviewed controller leaves required")
source_raw=blob(rows["SOURCE.json"]["sha"]);source=strict(source_raw)
input_raw=blob(rows["INPUT.json"]["sha"]);selected=strict(input_raw)
auth_raw=blob(rows["AUTHORITY.json"]["sha"]);authority=strict(auth_raw)
workflow_raw=blob(rows[".github/workflows/final11-source-fixtures.yml"]["sha"])
need(len(source_raw)<=65536 and len(input_raw)<=65536 and len(auth_raw)<=131072,
     "Bounded complete controls required")
need(source["schema"]=="p196.final11.fixture-source-review.v1" and source["status"]=="PASS_SOURCE_ONLY"
     and source["reviewer_task"]=="/root" and source["helper"]==HELPER
     and source["workflow"]==pin(workflow_raw) and source["actual_execution_accepted"] is False,
     "Genuine exact Root source review required")
need(selected["schema"]=="p196.final11.fixture-input-review.v1"
     and selected["status"]=="PASS_FIXED_FOUR_SOURCE_INPUTS" and selected["reviewer_task"]=="/root"
     and selected["source_review"]==pin(source_raw)
     and authority["schema"]=="p196.final11.fixture-authority.v1"
     and authority["status"]=="AUTHORIZED_ONCE" and authority["reviewer_task"]=="/root"
     and authority["source_review"]==pin(source_raw) and authority["input_review"]==pin(input_raw),
     "Genuine exact input and fresh authority joins required")
helper_raw=blob(HELPER["git_blob"],HELPER)
need(len(calls)==8,"Exact eight-read bootstrap required")
root=pathlib.Path(os.environ["RUNNER_TEMP"]).resolve()/("p196-final11-fixture-"+run+"-1")
need(not root.exists() and not root.is_symlink(),"Fresh private seed required")
root.mkdir(mode=0o700)
need(root.stat().st_uid==os.getuid() and stat.S_IMODE(root.stat().st_mode)==0o700,"Owned seed mode differs")
for name,raw in (("producer.py",helper_raw),("SOURCE.json",source_raw),("INPUT.json",input_raw),
                 ("AUTHORITY.json",auth_raw),("workflow.yml",workflow_raw)):
    write(root/name,raw)
(root/"evidence").mkdir(mode=0o700)
observation={"schema":"p196.final11.fixture-controller-observation.v1","repository":REPOSITORY,
             "branch":BRANCH,"commit":sha,"tree":commit["tree"]["sha"],"parent":PARENT,
             "run_id":int(run),"attempt":1,"helper":HELPER,"source":pin(source_raw),
             "input":pin(input_raw),"authority":pin(auth_raw),"workflow":pin(workflow_raw),
             "http_calls":len(calls),"git_journal":calls,
             "complete_parsed_commit_provider":commit,"complete_parsed_tree_provider":tree,
             "complete_parsed_ref_provider":ref,
             "provider_qualification":"Parsed complete provider values retained with exact raw-response identity metadata.",
             "native_execution":0}
write(root/"controller.json",(json.dumps(observation,sort_keys=True,separators=(",",":"))+"\n").encode())
with open(os.environ["GITHUB_ENV"],"a",encoding="utf-8") as stream:
    stream.write("P196_FIXTURE_SEED="+str(root)+"\n")
