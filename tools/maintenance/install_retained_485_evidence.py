#!/usr/bin/env python3
"""Finalize exact retained 485 proof evidence from accepted dd106 metadata; no Lean/compiler invocation."""
import argparse,ast,copy,gzip,hashlib,io,json,os,pprint,stat,subprocess,sys,tarfile,urllib.request,urllib.parse,zipfile
from pathlib import Path,PurePosixPath
REPOSITORY="taco-jpg/p196-algorithm"
API="https://api.github.com/repos/"+REPOSITORY
MAX_ARCHIVE_BYTES=12*1024*1024
MAX_MEMBER_BYTES=24*1024*1024
ROOT=Path(os.environ.get("GITHUB_WORKSPACE",Path.cwd())).resolve()
BASE=Path(os.environ.get("RUNNER_TEMP","/tmp"))/"p196-active-485-finalize"
BASE.mkdir(parents=True,exist_ok=True)

def require(value, message):
    if not value:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        parsed = urllib.parse.urlsplit(newurl)
        require(parsed.scheme == "https", "Non-HTTPS artifact redirect")
        require(parsed.hostname and not parsed.username and not parsed.password,
                "Invalid artifact redirect destination")
        result = super().redirect_request(req, fp, code, msg, headers, newurl)
        if urllib.parse.urlsplit(req.full_url).hostname != parsed.hostname:
            result.remove_header("Authorization")
            result.unredirected_hdrs.pop("Authorization", None)
            result.unredirected_hdrs.pop("authorization", None)
        return result


def download(url, limit):
    require(url.startswith(API + "/"), "Unapproved initial API URL")
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    headers = {"Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "p196-retained-evidence-installer"}
    if token:
        headers["Authorization"] = "Bearer " + token
    request = urllib.request.Request(url, headers=headers)
    with urllib.request.build_opener(SafeRedirect()).open(request, timeout=90) as response:
        data = response.read(limit + 1)
    require(len(data) <= limit, "Downloaded evidence exceeds its bounded size")
    return data


def api(path):
    return json.loads(download(API + path, 4 * 1024 * 1024))


def path_at(root, relative):
    p = PurePosixPath(relative)
    require(not p.is_absolute() and p.parts and ".." not in p.parts,
            "Unsafe repository evidence path")
    result = root.joinpath(*p.parts)
    require(result.resolve().is_relative_to(root), "Evidence path leaves repository")
    return result


def bound_archive(root, artifact, relative, pending):
    expected = artifact["digest"]
    require(expected.startswith("sha256:") and len(expected) == 71,
            "Artifact lacks exact SHA-256 metadata")
    target = path_at(root, relative)
    if target.exists():
        require(target.is_file() and not target.is_symlink(), "Artifact path is not a regular file")
        body = target.read_bytes()
    else:
        body = download(API + "/actions/artifacts/" + str(artifact["id"]) + "/zip",
                        MAX_ARCHIVE_BYTES)
    require(len(body) == artifact["size_in_bytes"], "Artifact ZIP size mismatch")
    require(sha256(body) == expected[7:], "Artifact ZIP digest mismatch")
    require(artifact.get("expired") is False, "Retained metadata says artifact expired")
    pending[relative] = body
    with zipfile.ZipFile(io.BytesIO(body)) as z:
        members = z.infolist()
        names = [m.filename for m in members]
        require(len(names) == len(set(names)), "Artifact has duplicate member names")
        require(sum(m.file_size for m in members) <= 80 * 1024 * 1024,
                "Artifact expanded size exceeds bound")
        out = {}
        for m in members:
            p = PurePosixPath(m.filename)
            require(not p.is_absolute() and ".." not in p.parts and "\\" not in m.filename,
                    "Unsafe artifact member")
            require(not stat.S_ISLNK(m.external_attr >> 16), "Artifact contains a symlink")
            if m.is_dir():
                continue
            require(m.file_size <= MAX_MEMBER_BYTES, "Artifact member too large")
            out[m.filename] = z.read(m)
        return out


def successful_ci(record, required_steps):
    original_run, original_job = record["run"], record["job"]
    run_id, job_id = original_run["id"], original_job["id"]
    run = api("/actions/runs/" + str(run_id))
    job = api("/actions/jobs/" + str(job_id))
    for observed in (original_run, run):
        require(observed["id"] == run_id and observed["head_sha"] == original_run["head_sha"]
                and observed["status"] == "completed" and observed["conclusion"] == "success",
                "Required original workflow did not complete successfully")
    for observed in (original_job, job):
        require(observed["id"] == job_id and observed["run_id"] == run_id
                and observed["status"] == "completed" and observed["conclusion"] == "success",
                "Required original job did not complete successfully")
        steps = observed.get("steps", [])
        for name in required_steps:
            matches = [s for s in steps if s["name"] == name]
            require(len(matches) == 1 and matches[0]["conclusion"] == "success",
                    "Required original step did not pass: " + name)
    artifact = record["artifact"]
    require(artifact["workflow_run"]["id"] == run_id
            and artifact["workflow_run"]["head_sha"] == run["head_sha"],
            "Artifact metadata belongs to a different workflow source")
    return {
        "event": run["event"], "run_id": run_id, "job_id": job_id,
        "workflow_head_sha": run["head_sha"], "workflow_path": run["path"],
        "conclusion": run["conclusion"], "job_conclusion": job["conclusion"],
        "run_url": run["html_url"], "job_url": job.get("html_url") or (
            "https://github.com/" + REPOSITORY + "/actions/runs/" + str(run_id) + "/job/" + str(job_id)),
        "required_successful_steps": required_steps,
    }


def store_pending(root, pending):
    for relative, body in pending.items():
        p = path_at(root, relative)
        p.parent.mkdir(parents=True, exist_ok=True)
        temp = p.with_name(p.name + ".installing")
        require(not temp.exists(), "Unexpected installer temporary file already exists")
        temp.write_bytes(body)
        os.replace(temp, p)




# The previous accepted dd106 records must be present byte-exact before mutation.
prior_paths={
 "lean_ci_verification.json":("docs/audit/lean_ci_verification.json","1a55aef78bef66303c63eaa59fc3a64d7bb48e76757a9e497b066fc18aa45f1e"),
 "lean_input_manifest.json":("docs/audit/lean_input_manifest.json","6bdb647e6c0c948d27905888b2e580d2fe9805ad389666ab77f80aa53383baf3"),
 "composition_validation.json":("docs/audit/current_composition_validation.json","fac2aa60729f4e35e483c14cb548f3d75f7812742bf854e564d92277ed41f5f7"),
}
old_raw={}
for member,(path,digest) in prior_paths.items():
 raw=(ROOT/path).read_bytes();require(sha256(raw)==digest,"Previous accepted dd106 metadata changed: "+path);old_raw[member]=raw
archive_path=ROOT/"docs/audit/history/composed_active_dd106cd.tar.gz"
if archive_path.exists():
 with tarfile.open(archive_path) as existing_archive:
  require(sorted(existing_archive.getnames())==sorted(old_raw),"Existing dd106 archive has unexpected members")
  require(all(existing_archive.extractfile(name).read()==body for name,body in old_raw.items()),
          "Existing dd106 history does not retain the original accepted members")
else:
 with archive_path.open("wb") as f:
  with gzip.GzipFile(fileobj=f,mode="wb",mtime=0,filename="") as gz:
   with tarfile.open(fileobj=gz,mode="w") as t:
    for member in sorted(old_raw):
     raw=old_raw[member];info=tarfile.TarInfo(member);info.size=len(raw);info.mode=0o644;info.mtime=0;t.addfile(info,io.BytesIO(raw))
dd106_archive_reconstruction={"observed_pre_outage_sha256":"fb439428fd35ab7949920e921a000a16bddfba6ecea62f1d540ab0b08dd7eba0",
    "reconstructed_sha256":sha256(archive_path.read_bytes()),"original_member_bytes_exact":True,
    "byte_identical_to_observed_archive":sha256(archive_path.read_bytes())=="fb439428fd35ab7949920e921a000a16bddfba6ecea62f1d540ab0b08dd7eba0"}
# Exact immutable member hashes above remain mandatory across compression versions.
run=api("/actions/runs/51560865234")
job=api("/actions/jobs/159355525963")
artifact=api("/actions/artifacts/17760578561")
require(run["id"]==51560865234 and run["head_sha"]=="48a979dae930eec1b7928800d04e19d2362f6332"
        and run["status"]=="completed" and run["conclusion"]=="success","Original periodic-return workflow did not pass")
require(job["id"]==159355525963 and job["run_id"]==run["id"] and job["status"]=="completed"
        and job["conclusion"]=="success","Original periodic-return job did not pass")
for name in ["Check existing repository tooling","Reconcile and verify exact source before publishing"]:
 matches=[s for s in job["steps"] if s["name"]==name]
 require(len(matches)==1 and matches[0]["conclusion"]=="success","Original canonical step failed: "+name)
require(artifact["id"]==17760578561 and artifact["digest"]=="sha256:fe8b3b3737add4a810287ed2604d7e99da4d85a865fcb610433ac9a60d9c3785"
        and artifact["size_in_bytes"]==4279011 and artifact["workflow_run"]["id"]==run["id"]
        and artifact["workflow_run"]["head_sha"]==run["head_sha"],"Wrong periodic-return artifact identity")
pending={}
periodic_archive_path="docs/audit/history/periodic_return_485abd0_artifact.zip"
artifact_members=bound_archive(ROOT,artifact,periodic_archive_path,pending)
(BASE/"17760578561.zip").write_bytes(pending[periodic_archive_path])

from pathlib import Path,PurePosixPath
import copy,hashlib,io,json,os,pprint,subprocess,sys,tarfile,zipfile
HEAD="485abd0364fe5188b996da7f0bf326c3b5fc8a7c"
sys.path.insert(0,str(ROOT/"tools"))
import check_composed_evidence as e
def git(*args,env=None):return subprocess.check_output(["git",*args],cwd=ROOT,env=env)
def mapping(commit):
 result={}
 for row in git("ls-tree","-r","-z",commit,"--","lean").split(b"\0"):
  if not row:continue
  meta,path=row.split(b"\t",1);path=path.decode();mode,kind,blob=meta.decode().split()
  if ".lake" not in Path(path).parts and (path.endswith((".lean",".json",".toml")) or Path(path).name=="lean-toolchain"):
   assert kind=="blob" and mode=="100644";result[path]=blob
 return result
prior=json.loads((ROOT/"docs/audit/lean_input_manifest.json").read_text())
assert prior["input_count"]==7011
paths=git("diff","--name-only","-z","dd106cd8c8873e38494b5f844541bc37a31ba803",HEAD).decode().rstrip("\0").split("\0")
chosen=[p for p in paths if p.startswith("lean/")]
assert len([p for p in chosen if p.startswith("lean/")])==17
changes=git("diff","--name-status","dd106cd8c8873e38494b5f844541bc37a31ba803",HEAD,"--","lean").decode().splitlines()
assert all(line.startswith("A\t") for line in changes)
with tarfile.open(fileobj=io.BytesIO(git("archive",HEAD,*chosen))) as t:
 for m in t.getmembers():
  if m.isdir():continue
  assert m.isfile() and m.name in chosen and not PurePosixPath(m.name).is_absolute() and ".." not in PurePosixPath(m.name).parts
  p=ROOT/m.name;expected_body=t.extractfile(m).read()
  require(p.is_file() and not p.is_symlink() and p.read_bytes()==expected_body,"Current mathematical intake differs from exact upstream: "+m.name)
archive=(BASE/"17760578561.zip").read_bytes()
assert e.sha256(archive)=="fe8b3b3737add4a810287ed2604d7e99da4d85a865fcb610433ac9a60d9c3785"
with zipfile.ZipFile(io.BytesIO(archive)) as z:
 assert len(z.namelist())==len(set(z.namelist()))
 raw=z.read("round_0003/verification.json");log=z.read("round_0003/verification.log")
 prepared=json.loads(z.read("round_0003/source_receipt.json"));published=json.loads(z.read("publication_receipt.json"))
 assert published==json.loads(z.read("round_0003/publication_receipt.json"))
report=json.loads(raw);e.validate_phases(report,"periodic-return")
assert e.sha256(raw)=="0a3304decd35170fb42732080e9314397fb3001fcdd0333b8466403b2554c16e"
assert report["source_commit"]==HEAD and report["base"]=="56820e91df06aeb21b2b03c57011c094828f2862"
assert len(report["requested_build_modules"])==145 and report["phases"]["axioms"]["endpoint_entries_checked"]==385
assert report["phases"]["kernel_replay"]["requested_replay_count"]==1 and report["phases"]["kernel_replay"]["accepted_unchanged_count"]==144
marker="ALL CHECKS PASSED (changed files only, against "+report["base"]+")";assert marker in log.decode().splitlines()
assert prepared["commit"]==HEAD and prepared["tree"]==git("rev-parse",HEAD+"^{tree}").decode().strip()
assert prepared["bootstrap"]=="48a979dae930eec1b7928800d04e19d2362f6332"
parents=git("show","-s","--format=%P",HEAD).decode().split()
assert prepared["parents"]==parents==["a8a9706bc871b64c7d8771ac19b5577a5c21e7d9","8c0ff1eabb09fd1cbbb7eb8fdb401fbab9a63be6"]
assert published["status"]=="PUSH_SUCCEEDED_READBACK_MATCH" and published["readback"]==HEAD
assert published["force"] is False and published["report_sha256"]==e.sha256(raw)
report_path="reports/research/PeriodicCapReturn/verification.json"
p=ROOT/report_path;p.parent.mkdir(parents=True,exist_ok=True)
prior_periodic_report=None
if p.exists() and p.read_bytes()!=raw:
 prior_body=p.read_bytes();prior_path="docs/audit/history/periodic_return_before_canonical_retention.json"
 pending[prior_path]=prior_body
 prior_periodic_report={"path":prior_path,"sha256":sha256(prior_body),"former_path":report_path}
p.write_bytes(raw)
snap=e.snapshot(ROOT);current=snap["input_git_blob_sha1"];original=mapping(HEAD)
assert len(current)==len(original)==7028 and set(current)==set(original)
assert all(current[p]==b for p,b in prior["input_git_blob_sha1"].items())
edits={v["path"]:v for v in e.PINNED_REGISTRY_SCOPE_EDITS.values()}
assert {p for p in current if current[p]!=original[p]}==set(edits)
for path,v in edits.items():assert current[path]==v["current_blob"] and original[path]==v["original_blob"]
assert report["source_modules_sha256"]==snap["source_modules_sha256"]
registry=snap["registry"];historical=copy.deepcopy(registry)
for name,v in e.PINNED_REGISTRY_SCOPE_EDITS.items():historical["projects"][name]["scope"]=v["original_scope"]
assert e.sha256(json.dumps(historical,sort_keys=True).encode())==report["registry_sha256"]
pin={"report_sha256":e.sha256(raw),"report_base":report["base"],
"reported_registry_sha256":report["registry_sha256"],"reported_source_tree_sha256":report["source_tree_sha256"],
"current_scoped_registry_sha256":e.sha256(json.dumps(registry,sort_keys=True).encode()),
"reported_inputs_fingerprint_sha256":e.fingerprint(original),"current_scoped_inputs_fingerprint_sha256":e.fingerprint(current),
"lean_tree":git("rev-parse",HEAD+":lean").decode().strip(),"patches":sorted(e.PINNED_REGISTRY_SCOPE_EDITS)}

# Preserve the original narrower RootPairTwo packet even though the final145-module
# gate supplies current coverage. No fabricated intermediate3ba receipt is created.
root_run=api("/actions/runs/51567404980")
root_job=api("/actions/jobs/159377381175")
root_artifact=api("/actions/artifacts/17760786046")
require(root_run["head_sha"]=="cdf2f24cf0205d1c19700f3314e4067f48974aa0"
        and root_run["status"]=="completed" and root_run["conclusion"]=="success",
        "Original RootPairTwo workflow did not pass")
require(root_job["id"]==159377381175 and root_job["run_id"]==root_run["id"]
        and root_job["status"]=="completed" and root_job["conclusion"]=="success",
        "Original RootPairTwo job did not pass")
for step_name in ["Check existing repository tooling","Reconcile and verify exact source before publishing"]:
 matches=[step for step in root_job["steps"] if step["name"]==step_name]
 require(len(matches)==1 and matches[0]["conclusion"]=="success","Original RootPairTwo canonical step failed")
require(root_artifact["id"]==17760786046
        and root_artifact["digest"]=="sha256:54344e71c6eae9a893d24d348610dac77ed7d7e99e6e781e144d776a7df2d06c"
        and root_artifact["size_in_bytes"]==745872
        and root_artifact["workflow_run"]["id"]==root_run["id"]
        and root_artifact["workflow_run"]["head_sha"]==root_run["head_sha"],
        "Wrong RootPairTwo artifact identity")
root_archive_path="docs/audit/history/root_pair_two_3ba5c2c_artifact.zip"
root_members=bound_archive(ROOT,root_artifact,root_archive_path,pending)
root_report_raw=root_members["round_0001/verification.json"]
root_report=json.loads(root_report_raw)
root_log=root_members["round_0001/verification.log"]
root_prepared=json.loads(root_members["round_0001/source_receipt.json"])
root_published=json.loads(root_members["publication_receipt.json"])
require(root_published==json.loads(root_members["round_0001/publication_receipt.json"]),
        "Original RootPairTwo publication receipts disagree")
e.validate_phases(root_report,"historical RootPairTwo")
require(sha256(root_report_raw)=="e69e3a51dab19569f2647f3fc723bf717f0123de7854fad884e25e9fe739ceeb"
        and root_report["source_commit"]=="3ba5c2c903d9b7de563205a02b98fd0303fc27ab"
        and root_report["base"]=="0409bfc07c294fedce1efb1ea9cdbd6d319e76ce",
        "Original RootPairTwo report identity mismatch")
require(len(root_report["requested_build_modules"])==11
        and len(root_report["requested_audit_projects"])==3
        and root_report["phases"]["axioms"]["endpoint_entries_checked"]==29
        and root_report["phases"]["kernel_replay"]["requested_replay_count"]==11
        and root_report["phases"]["kernel_replay"]["accepted_unchanged_count"]==0,
        "Original RootPairTwo execution scope mismatch")
root_marker="ALL CHECKS PASSED (changed files only, against "+root_report["base"]+")"
require(root_marker in root_log.decode().splitlines(),"Original RootPairTwo completion marker absent")
root_head=root_report["source_commit"]
require(root_prepared["commit"]==root_head
        and root_prepared["tree"]==git("rev-parse",root_head+"^{tree}").decode().strip()
        and root_prepared["bootstrap"]==root_run["head_sha"]
        and root_prepared["parents"]==git("show","-s","--format=%P",root_head).decode().split()
        ==["cdf2f24cf0205d1c19700f3314e4067f48974aa0","679f0fd3b83168d6055bae55d3933a1ebafd38e7"],
        "Original RootPairTwo prepared source binding mismatch")
require(root_published["status"]=="PUSH_SUCCEEDED_READBACK_MATCH"
        and root_published["commit"]==root_published["readback"]==root_head
        and root_published["force"] is False
        and root_published["report_sha256"]==sha256(root_report_raw),
        "Original RootPairTwo publication binding mismatch")
root_inputs=mapping(root_head)
require(len(root_inputs)==7022 and all(original.get(k)==v for k,v in root_inputs.items()),
        "Original RootPairTwo source inputs are not unchanged ancestors of the final source")
require(len(root_report["source_modules_sha256"])==6780
        and all(snap["source_modules_sha256"].get(k)==v for k,v in root_report["source_modules_sha256"].items()),
        "Original RootPairTwo source hashes disagree with current preserved sources")
root_registry=copy.deepcopy(historical)
root_registry["projects"]={k:v for k,v in root_registry["projects"].items() if snap["origins"][k] in root_inputs}
require(len(root_registry["projects"])==540
        and sha256(json.dumps(root_registry,sort_keys=True).encode())==root_report["registry_sha256"],
        "Original RootPairTwo registered contract fingerprint mismatch")
require(root_report["verification_script_sha256"]==report["verification_script_sha256"]
        and root_report["verification_support_sha256"]==report["verification_support_sha256"]
        and set(root_report["allowed_axioms"])==set(report["allowed_axioms"])
        and len(root_report["allowed_axioms"])==len(set(root_report["allowed_axioms"])),
        "Original RootPairTwo verifier or axiom policy differs")
for project,audit in root_report["endpoint_audits"].items():
 require(audit["requested"]==root_registry["projects"][project]["endpoints"],
         "Original RootPairTwo audited endpoint contract mismatch: "+project)
root_report_path="reports/research/UniformLeftRootPairTwo/verification.json"
prior_root_report=None
if (ROOT/root_report_path).exists() and (ROOT/root_report_path).read_bytes()!=root_report_raw:
 prior_body=(ROOT/root_report_path).read_bytes()
 prior_path="docs/audit/history/root_pair_two_before_canonical_retention.json"
 pending[prior_path]=prior_body
 prior_root_report={"path":prior_path,"sha256":sha256(prior_body),"former_path":root_report_path}
pending[root_report_path]=root_report_raw
root_records_path="docs/audit/history/retained_root_pair_two_workflow_records.json"
root_history={"source_commit":root_head,"run_id":root_run["id"],"job_id":root_job["id"],
    "status":"passed-original-changed-scope","report_path":root_report_path,"report_sha256":sha256(root_report_raw),
    "artifact_path":root_archive_path,"artifact_sha256":root_artifact["digest"][7:],
    "counts":{"selected_modules":11,"audited_projects":3,"endpoint_entries":29,"cached_replay_keys":0,"fresh_replays":11},
    "completion_marker":root_marker,"log_sha256":sha256(root_log),
    "source_preparation":root_prepared,"publication":root_published,
    "member_sha256":{n:sha256(b) for n,b in sorted(root_members.items())},
    "records_path":root_records_path,
    "included_as_separate_current_execution":False,
    "note":"Original narrower execution retained as research history. Current coverage uses the later combined145-module gate; no intermediate generated3ba receipt is asserted."}
pending[root_records_path]=encode({"schema":1,"run":root_run,"job":root_job,
    "artifact":root_artifact,"binding":root_history,"no_new_lean_execution":True})
root_history["records_sha256"]=sha256(pending[root_records_path])

path=ROOT/"tools/check_composed_evidence.py";text=path.read_text()
assert e.git_blob(text.encode())=="3cc7701bb58068efbd774708ff2b4d708ec1ba09"
start=text.index("DEFAULT_EXTENSIONS = (");end=text.index("\n)\n",start)+3
text=text[:start]+'DEFAULT_EXTENSIONS = (\n    "docs/audit/history/extension_56820e9_report.json",\n    "'+report_path+'",\n)\n'+text[end:]
insertion="\n# Original145-module scope covers every addition after the exact56820 source boundary.\nPINNED_METADATA_REPORTS.update("+pprint.pformat({HEAD:pin},sort_dicts=True,width=100)+")\n\n"
text=text.replace("\ndef main(argv=None):","\n"+insertion+"def main(argv=None):",1);compile(text,str(path),"exec");path.write_text(text)
env=dict(os.environ,GIT_INDEX_FILE=str(BASE/"proof-index-485"));git("read-tree",HEAD,env=env)
for path in edits:
 blob=git("hash-object","-w",path).decode().strip();git("update-index","--cacheinfo","100644,"+blob+","+path,env=env)
tree=git("write-tree",env=env).decode().strip();lean=git("rev-parse",tree+":lean").decode().strip()
out={"status":"passed","source_commit":HEAD,"source_tree":git("rev-parse",HEAD+"^{tree}").decode().strip(),
"input_count":len(current),"input_fingerprint_sha256":e.fingerprint(current),"current_composed_lean_tree":lean,
"current_modules":len(snap["source_modules_sha256"]),"current_projects":len(registry["projects"]),
"current_endpoint_entries":sum(len(p["endpoints"]) for p in registry["projects"].values()),
"current_unique_endpoints":len({n for p in registry["projects"].values() for n in p["endpoints"]}),
"pin":pin,"source_preparation":prepared,"publication":published,"report_path":report_path,
"report_sha256":e.sha256(raw),"log_sha256":e.sha256(log),"completion_marker":marker,
"checker_sha256":e.sha256(text.encode()),"checker_git_blob":e.git_blob(text.encode()),"no_lean_execution":True}
(BASE/"485-pin-validation.json").write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
print(json.dumps({k:v for k,v in out.items() if k not in ("pin","source_preparation","publication")}))


# Only pinned data/default selections changed; every validation function remains exact.
old_checker=subprocess.check_output(["git","show","997feaffcdd07364bd7372ca5bdf70d159cd3799:tools/check_composed_evidence.py"],cwd=ROOT).decode() if subprocess.run(["git","cat-file","-e","997feaffcdd07364bd7372ca5bdf70d159cd3799:tools/check_composed_evidence.py"],cwd=ROOT,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0 else None
# The pre-edit exact helper identity was already required by this finalizer.
if old_checker is not None:
 functions=lambda t:{n.name:ast.dump(n,include_attributes=False) for n in ast.parse(t).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
 require(functions(old_checker)==functions((ROOT/"tools/check_composed_evidence.py").read_text()),
         "Composition validation functions changed")
test_path=BASE/"485-composition-regression.log"
with test_path.open("wb") as f:
 completed=subprocess.run([sys.executable,"-B","-m","unittest","discover","-s","tools","-p","test_check_composed_evidence.py"],cwd=ROOT,stdout=f,stderr=subprocess.STDOUT)
require(completed.returncode==0,"Focused composition regression suite failed")
tests=test_path.read_bytes()
require(b"Ran 59 tests" in tests and b"\nOK\n" in tests,"Unexpected focused regression completion")
summary_path=BASE/"485-composition.json"
with summary_path.open("wb") as f:
 completed=subprocess.run([sys.executable,"-B","tools/check_composed_evidence.py","--include-inputs"],cwd=ROOT,stdout=f)
require(completed.returncode==0,"Final strict composition failed")
summary_raw=summary_path.read_bytes();summary=json.loads(summary_raw)
require(summary["status"]=="passed" and summary["mode"]=="composed" and summary["errors"]==[],
        "Final strict composition was not accepted")
cov=summary["coverage"]
for name,count in {"active_modules":6784,"registered_projects":542,"endpoint_entries":12031,"mathematical_inputs":7028}.items():
 require(cov[name]==count,"Unexpected final scope: "+name)
require(len(summary["extensions"])==2 and summary["extensions"][-1]["source_commit"]==HEAD
        and summary["extensions"][-1]["selected_modules"]==145
        and summary["extensions"][-1]["audited_projects"]==9
        and summary["extensions"][-1]["endpoint_entries"]==385,"Final combined cohort scope mismatch")
require(summary["input_git_blob_sha1"]==current,"Final strict input map changed")
previous_receipt=json.loads(old_raw["lean_ci_verification.json"])
previous_manifest=json.loads(old_raw["lean_input_manifest.json"])
require(previous_receipt["extensions"][-1]["ci"]["source_commit"]=="721f187bbdb3cd23337a328bdb2890904f0b407d",
        "Previous final Outer cohort is not the reviewed one")
source_preparation=prepared;publication=published
ci={"mode":"changed","event":run["event"],"run_id":run["id"],"job_id":job["id"],
    "workflow_head_sha":run["head_sha"],"workflow_path":run["path"],
    "source_commit":HEAD,"base":report["base"],"conclusion":"success","job_conclusion":"success",
    "verifier_step_conclusion":"success","binder_step_conclusion":"success",
    "combined_verifier_and_binder_step":"Reconcile and verify exact source before publishing",
    "run_url":run["html_url"],"job_url":job.get("html_url") or "https://github.com/"+REPOSITORY+"/actions/runs/"+str(run["id"])+"/job/"+str(job["id"]),
    "completed_verification_at_utc":report["updated_at_utc"]}
execution={"id":"periodic-return-combined","ci":ci,
    "report":{"path":report_path,"sha256":sha256(raw)},
    "artifact":{"id":artifact["id"],"name":artifact["name"],"path":periodic_archive_path,
                "sha256":artifact["digest"][7:],"size_bytes":artifact["size_in_bytes"],
                "report_member":"round_0003/verification.json","log_member":"round_0003/verification.log",
                "log_sha256":sha256(log),"completion_marker":marker,"completion_marker_found":True,
                "member_sha256":{n:sha256(b) for n,b in sorted(artifact_members.items())}},
    "counts":{"selected_modules":145,"audited_projects":9,"endpoint_entries":385,"cached_replay_keys":144,"fresh_replays":1},
    "identity":{k:report[k] for k in ("source_tree_sha256","registry_sha256","verification_script_sha256","verification_support_sha256")},
    "composition_context":summary["extensions"][-1],
    "source_preparation":source_preparation,"publication":publication}
context_path="docs/audit/registry_metadata_context_485abd0.json"
context={"schema":1,"status":"passed","kind":"exact-preexisting-two-scope-prose-binding",
         "pin":pin,"source_preparation":source_preparation,"publication":publication,
         "prior_context_path":"docs/audit/registry_metadata_context_dd106cd.json",
         "base_context":summary["extensions"][-1]["base_context"],
         "no_new_lean_execution":True}
pending[context_path]=encode(context)
records_path="docs/audit/history/retained_periodic_return_workflow_records.json"
pending[records_path]=encode({"schema":1,"run":run,"job":job,"artifact":artifact,
    "source_preparation":source_preparation,"publication":publication,"no_new_lean_execution":True})
summary_repository_path="docs/audit/current_composition_validation.json"
pending[summary_repository_path]=summary_raw
regression_repository_path="docs/audit/history/485_composition_regression.log"
pending[regression_repository_path]=tests
helper=(ROOT/"tools/check_composed_evidence.py").read_bytes()
validation={"status":"passed","scope":"Identity, retained execution scope and regression validation only",
    "strict_command":"python3 -B tools/check_composed_evidence.py --include-inputs",
    "strict_summary_path":summary_repository_path,"strict_summary_sha256":sha256(summary_raw),
    "checker_sha256":sha256(helper),"checker_git_blob_sha1":git_blob(helper),
    "focused_tests":59,"tests_path":regression_repository_path,"tests_sha256":sha256(tests),
    "performed_lean_compilation":False,"performed_kernel_replay":False,"single_full_ci_run_claimed":False,
    "generation_workflow_run_id":os.environ.get("GITHUB_RUN_ID"),
    "generation_workflow_head":os.environ.get("GITHUB_SHA"),
    "generation_workflow_conclusion_at_generation":"not claimed; the enclosing workflow must still finish"}
manifest=copy.deepcopy(previous_manifest)
manifest.update({"baseline_commit":HEAD,"upstream_main_commit":HEAD,"input_count":len(current),
    "input_git_blob_sha1":current,"inputs_fingerprint_sha256":summary["identity"]["input_fingerprint_sha256"],
    "latest_reported_lean_git_tree":pin["lean_tree"],"current_composed_lean_git_tree":lean,
    "verified_source_commits":previous_manifest["verified_source_commits"][:2]+[HEAD],
    "verified_ci_runs":previous_manifest["verified_ci_runs"][:2]+[run["id"]],
    "identity_and_composition_validation":validation})
manifest_raw=encode(manifest)
receipt=copy.deepcopy(previous_receipt)
receipt.update({"audited_commit":HEAD,"upstream_main_commit":HEAD,"claim":summary["claim"],
    "extensions":[previous_receipt["extensions"][0],execution],"coverage":cov,
    "counts":{"active_lean_modules":cov["active_modules"],"registered_projects":cov["registered_projects"],
      "endpoint_entries":cov["endpoint_entries"],"unique_endpoint_names":out["current_unique_endpoints"],
      "mathematical_inputs":cov["mathematical_inputs"],"baseline_modules":cov["unchanged_baseline_modules"],
      "added_modules":len(cov["new_modules"]),"extension_selected_module_union":cov["checked_extension_modules"],
      "baseline_only_projects":cov["baseline_only_projects"],"baseline_only_endpoint_entries":cov["baseline_only_endpoint_entries"],
      "changed_or_new_projects":cov["extension_audited_projects"],"changed_or_new_endpoint_entries":cov["extension_audited_endpoint_entries"]}})
receipt["ci"]["source_runs"]=manifest["verified_ci_runs"]
receipt["ci"]["explanation"]="Original successful canonical gates cover one full baseline and two exact additive scopes. The final145-module scope covers every addition after56820, including PeriodicCapReturn and UniversalConstraint; current identity validation did not run Lean."
receipt["identity"]={**summary["identity"],"input_manifest":"lean_input_manifest.json","input_manifest_sha256":sha256(manifest_raw),
    "current_composed_lean_git_tree":lean,"latest_reported_lean_git_tree":pin["lean_tree"],
    "single_verified_checkout_matches_all_current_inputs":False,"composed_coverage_matches_current_inputs":True,
    "registry_metadata_context":context_path}
receipt["composition_validation"]={"path":summary_repository_path,"sha256":sha256(summary_raw),"mode":"composed","status":"passed"}
receipt["identity_and_composition_validation"]=validation
receipt["history"]["previous_dd106_composition"]={"path":"docs/audit/history/composed_active_dd106cd.tar.gz",
    "sha256":sha256(archive_path.read_bytes()),"members":sorted(old_raw),
    "counts":previous_receipt["counts"],"receipt_sha256":sha256(old_raw["lean_ci_verification.json"]),
    "manifest_sha256":sha256(old_raw["lean_input_manifest.json"]),
    "prior_final_outer_scope_preserved":previous_receipt["extensions"][-1],
    "archive_reconstruction":dd106_archive_reconstruction}
receipt["history"]["original_root_pair_two_scope"]=root_history
if prior_periodic_report:receipt["history"]["prior_periodic_report"]=prior_periodic_report
if prior_root_report:receipt["history"]["prior_root_report"]=prior_root_report
receipt["retained_periodic_return_workflow_records"]={"path":records_path,"sha256":sha256(pending[records_path])}
receipt["limits"]=summary["limits"]+[
 "Current6784-module coverage is composed from a6578-module full baseline and two exact original changed-mode gates; no single full6784 execution is asserted.",
 "The final original periodic-return round checked145 modules and385 endpoint entries, with144 cached accepted replay keys and1 fresh replay; this was not a three-module-only gate.",
 "The narrower Fourth, Boolean, Acceptance, Native, Outer, lower-bound, RootPairTwo and Universal receipts remain preserved as original research history; compressed prior accepted metadata retains its exact original member bytes.",
 "The original failed full55 wrappers retain their failed conclusions and separate artifact-only recovery history.",
 "The enclosing organization workflow has not completed at metadata-generation time; these records do not invent a successful final publication result."]
# Repoint inherited historical validation to its immutable original artifact.
for historical_validation in (manifest.get("historical_fb4_recovery_validation"),receipt.get("history",{}).get("fb4_recovery_validation")):
 if historical_validation and "strict_summary_path" in historical_validation:
  historical_validation["former_working_summary_path"]=historical_validation.pop("strict_summary_path")
  historical_validation["strict_summary_artifact_path"]=historical_validation["artifact"]["path"]
  historical_validation["strict_summary_artifact_member"]=historical_validation["artifact"]["summary_member"]
manifest_raw=encode(manifest)
receipt["identity"]["input_manifest_sha256"]=sha256(manifest_raw)
pending["docs/audit/lean_input_manifest.json"]=manifest_raw
pending["docs/audit/lean_ci_verification.json"]=encode(receipt)
# Every source/scope/artifact check completed before current accepted metadata is replaced.
pending[report_path]=raw
pending["tools/check_composed_evidence.py"]=helper
pending["docs/audit/history/composed_active_dd106cd.tar.gz"]=archive_path.read_bytes()
store_pending(ROOT,pending)
completed=subprocess.run([sys.executable,"-B","tools/check_lean_evidence.py"],cwd=ROOT)
require(completed.returncode==0,"Final source identity CLI failed")
result={"status":"passed","current_counts":receipt["counts"],"identity":receipt["identity"],
    "history_dd106_sha256":sha256(archive_path.read_bytes()),
    "checker_sha256":sha256(helper),"checker_git_blob_sha1":git_blob(helper),
    "original_run_id":run["id"],"original_job_id":job["id"],
    "single_full_ci_run_claimed":False,"no_new_lean_execution":True,
    "written_files":{p:{"sha256":sha256(b),"bytes":len(b),"git_blob_sha1":git_blob(b)} for p,b in sorted(pending.items())}}
(BASE/"finalization-result.json").write_bytes(encode(result))
print("CURRENT_485_EVIDENCE_READY "+json.dumps(result,sort_keys=True))
