"""Validate a retained canonical artifact without invoking Lean or a search."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, os, stat, urllib.request, urllib.error, zipfile

REPO="taco-jpg/p196-algorithm"
RUN=51588241809
ARTIFACT=17768049518
SOURCE="f9883bc10d6da103bc6926d45f8b8076b8d8a455"
BASE="fb97c3a45929884ab6883676d0530749b93bbb14"
ARCHIVE_SHA="13b40ec22a79760a7a230eb89ff415c8109f3c037286084cd8736dcec09ed87f"
MANIFEST_SHA="96b45f88ff2c0677f0202210fe4a16586dc9c6b8eab4b35774baf3074ebf941d"
VERIFIER_SHA="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
ALLOWED={"propext","Classical.choice","Quot.sound"}
OUT=Path(os.environ["RUNNER_TEMP"])/"d64b-173-odd-fourths-evidence"
OUT.mkdir(parents=True,exist_ok=True)
sha=lambda raw:hashlib.sha256(raw).hexdigest()
headers={"Accept":"application/vnd.github+json","Authorization":"Bearer "+os.environ["GH_TOKEN"],
         "X-GitHub-Api-Version":"2022-11-28"}
def api(path):
    req=urllib.request.Request("https://api.github.com/repos/"+REPO+path,headers=headers)
    with urllib.request.urlopen(req,timeout=60) as response:return json.load(response)
run=api("/actions/runs/"+str(RUN))
assert run["head_sha"]==SOURCE and run["conclusion"]=="success"
assert run["status"]=="completed" and run["run_attempt"]==1
assert run["event"]=="push" and run["head_branch"]=="research/d64b-173-odd-fourths-gates"
jobs=api("/actions/runs/"+str(RUN)+"/jobs")
job=next(x for x in jobs["jobs"] if x["id"]==159446886012)
assert job["run_id"]==RUN and job["status"]=="completed" and job["conclusion"]=="success"
commit=api("/commits/"+SOURCE)
assert commit["sha"]==SOURCE and [x["sha"] for x in commit["parents"]]==[BASE]
artifact=api("/actions/artifacts/"+str(ARTIFACT))
assert artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==SOURCE
assert artifact["workflow_run"]["head_branch"]=="research/d64b-173-odd-fourths-gates"
assert artifact["name"]=="d64b-173-odd-fourths-gates-51588241809-1"
assert artifact["digest"]=="sha256:"+ARCHIVE_SHA
assert artifact["size_in_bytes"]==8733539 and not artifact["expired"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,hdrs,newurl):return None
request=urllib.request.Request("https://api.github.com/repos/"+REPO+"/actions/artifacts/"+str(ARTIFACT)+"/zip",headers=headers)
try:
    with urllib.request.build_opener(NoRedirect).open(request,timeout=60) as response:archive=response.read()
except urllib.error.HTTPError as error:
    assert error.code in (301,302,303,307,308)
    signed_url=error.headers["Location"]
    assert signed_url.startswith("https://")
    # Never forward the repository token to the artifact storage host.
    with urllib.request.urlopen(signed_url,timeout=60) as response:archive=response.read()
assert len(archive)==8733539 and sha(archive)==ARCHIVE_SHA
(OUT/"source-artifact.zip").write_bytes(archive)
with zipfile.ZipFile(io.BytesIO(archive)) as zipped:
    assert zipped.testzip() is None
    files={}; names=set()
    for entry in zipped.infolist():
        path=PurePosixPath(entry.filename)
        assert not path.is_absolute() and ".." not in path.parts
        assert entry.filename not in names
        names.add(entry.filename)
        assert not stat.S_ISLNK(entry.external_attr>>16)
        if not entry.is_dir():files[entry.filename]=zipped.read(entry)
manifest_raw=files["control/manifest.json"]
assert sha(manifest_raw)==MANIFEST_SHA
manifest=json.loads(manifest_raw)
receipt_raw=files["source_bound_receipt.json"];report_raw=files["verification.json"]
receipt=json.loads(receipt_raw);report=json.loads(report_raw)
preflight=json.loads(files["preflight.json"])
assert len(manifest["modules"])==152 and len(manifest["new_modules"])==9
assert manifest["repository"]==REPO and manifest["base_commit"]==BASE
assert manifest["branch"]=="research/d64b-173-odd-fourths-gates"
assert preflight["branch"]==receipt["branch"]==manifest["branch"]
assert preflight["base_commit"]==BASE and preflight["closure_modules"]==152
assert set(preflight["new_modules"])==set(manifest["new_modules"])
assert manifest["canonical_verifier_sha256"]==VERIFIER_SHA
assert manifest["toolchain"]=="leanprover/lean4:v4.19.0" and set(manifest["allowed_axioms"])==ALLOWED
assert preflight["status"]=="PASS_EXACT_SOURCE_AND_BRANCH_BINDING"
assert preflight["source_commit"]==SOURCE and preflight["manifest_sha256"]==MANIFEST_SHA
assert receipt["status"]=="VERIFIED_CHANGED_ONLY" and not receipt["errors"]
assert receipt["source_commit"]==SOURCE and receipt["base_commit"]==BASE
assert int(receipt["run_id"])==RUN and int(receipt["run_attempt"])==1
assert receipt["verification_sha256"]==sha(report_raw)
assert all(receipt[k]=="success" for k in ("catalog_outcome","preflight_outcome","verification_outcome"))
for member in receipt["files"]:
    raw=files[member["path"]]
    assert len(raw)==member["bytes"] and sha(raw)==member["sha256"],member["path"]
assert report["status"]=="passed" and report["mode"]=="changed" and not report["errors"]
assert report["source_commit"]==SOURCE and report["base"]==BASE
assert report["verification_script_sha256"]==VERIFIER_SHA
assert report["toolchain"]==manifest["toolchain"] and set(report["allowed_axioms"])==ALLOWED
assert int(files["verification_exit_code.txt"].decode().strip())==0
assert set(report["requested_build_modules"])==set(manifest["new_modules"])
for phase in ("rules","build","kernel_replay","axioms"):
    assert report["phases"][phase]["status"]=="passed"
    assert not report["phases"][phase].get("errors",[])
assert report["phases"]["build"]["returncode"]==0 and report["phases"]["build"]["selected_module_count"]==9
replay=report["phases"]["kernel_replay"]
assert replay["module_count"]==9 and replay["requested_replay_count"]==9
assert replay["accepted_unchanged_count"]==0 and replay["incomplete_count"]==0
assert set(replay["accepted_module_keys"])==set(manifest["new_modules"])
ledger=json.loads(files["kernel-replay-ok.json"])
for module,key in replay["accepted_module_keys"].items():
    assert ledger[module]==key,module
assert set(receipt["module_objects"])==set(manifest["new_modules"])
for module,row in manifest["modules"].items():
    assert report["source_modules_sha256"][module]==row["sha256"],module
def git_blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
for name,expected_blob in manifest["unchanged_tools_git_blobs"].items():
    assert git_blob(files["canonical_tools/"+name])==expected_blob,name
assert sha(files["canonical_tools/verify.py"])==VERIFIER_SHA
modules={}
for module in manifest["new_modules"]:
    row=manifest["modules"][module];raw=files["source/"+row["path"]]
    assert sha(raw)==row["sha256"] and git_blob(raw)==row["git_blob"],module
    objects=receipt["module_objects"][module]
    assert objects[".olean"]["bytes"]>0 and len(objects[".olean"]["sha256"])==64
    assert sha(files["lake_traces/"+module+".trace"])==objects[".trace"]["sha256"]
    modules[module]={"source_path":row["path"],"source_sha256":row["sha256"],"source_git_blob":row["git_blob"],
        "source_bytes":len(raw),"accepted_module_key":replay["accepted_module_keys"][module],
        "remote_object_identity":objects,"local_olean_present":False}
endpoints={}
for path,row in manifest["registry_fragments"].items():
    assert sha(files["source/"+path])==row["sha256"]
    audit=report["endpoint_audits"][row["project"]]
    assert set(audit["requested"])==set(row["entry"]["endpoints"])
    assert set(audit["observed_axioms"])==set(audit["requested"])
    for endpoint in row["entry"]["endpoints"]:
        observed=audit["observed_axioms"][endpoint]
        assert set(observed)<=ALLOWED
        endpoints[endpoint]={"module":row["entry"]["endpoint_modules"][endpoint],"observed_axioms":observed}
assert len(endpoints)==14 and report["phases"]["axioms"]["endpoint_entries_checked"]==14
for name in ("verification.json","source_bound_receipt.json","preflight.json","kernel-replay-ok.json"):(OUT/name).write_bytes(files[name])
delivery={"run":run,"jobs":jobs,"commit":commit,"artifact":artifact}
(OUT/"delivery.json").write_text(json.dumps(delivery,indent=2,sort_keys=True)+"\n")
result={"status":"PASS_EXACT_REMOTE_CANONICAL_ARTIFACT_VALIDATION","repository":REPO,
    "source_commit":SOURCE,"base_commit":BASE,"source_run_id":RUN,"source_run_attempt":1,"artifact_id":ARTIFACT,
    "archive_sha256":ARCHIVE_SHA,"archive_bytes":len(archive),"zip_entries_verified":len(files),
    "listed_member_hashes_verified":len(receipt["files"]),"manifest_sha256":MANIFEST_SHA,
    "canonical_report_sha256":sha(report_raw),"source_bound_receipt_sha256":sha(receipt_raw),
    "canonical_verifier_sha256":VERIFIER_SHA,"toolchain":report["toolchain"],"compiler_version":report["compiler_version"],
    "source_closure_hashes_verified":152,"fresh_official_replays":9,"accepted_unchanged_skips":0,
    "actual_source_job_id":159446886012,"raw_new_sources_verified":9,
    "baseline_source_identity_scope":"143 unchanged imports bound by exact preflight/report manifest; raw import sources are not claimed present in this ZIP.",
    "kernel_replay_ledger_sha256":sha(files["kernel-replay-ok.json"]),
    "endpoint_audit_count":14,"allowed_axioms":sorted(ALLOWED),"modules":modules,"endpoints":endpoints,
    "recovery_commit":os.environ["GITHUB_SHA"],"recovery_run_id":os.environ["GITHUB_RUN_ID"],
    "Lean_launches":0,"original_queries":0,"P196_status":"UNRESOLVED",
    "scope":"Existing 9 selected module builds, fresh official replay and endpoint audits only.",
    "limitations":["No local Lean object or process receipt is claimed.",
                   "No full repository gate, main integration or First228 witness is claimed."]}
encoded=(json.dumps(result,indent=2,sort_keys=True)+"\n").encode()
(OUT/"validated_remote_evidence.json").write_bytes(encoded)
print("D64B_REMOTE_EVIDENCE_BEGIN",flush=True)
print(encoded.decode(),end="",flush=True)
print("D64B_REMOTE_EVIDENCE_END",flush=True)
print("D64B_REMOTE_EVIDENCE_SHA256="+sha(encoded),flush=True)
