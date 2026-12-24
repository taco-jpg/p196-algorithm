#!/usr/bin/env python3
"""Validate retained serial-archive evidence without running Lean."""
import base64
import datetime
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import types
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "maintenance/archive-serial-evidence-20261224"
CONTRACT = "f0226331937874c910faa84d6bf48c4f426e94a3"
SOURCE_HEAD = "ac055af4e973c7c40e37960a1ad1b89a0d45e928"
RUN, JOB, PACKAGE = 51557017437, 159342615915, "K7C003"
FINGERPRINT = "5985c356565e26ad6e3b02c70bfeaed1e27127d3932de1d9ffe48e0678d99e32"
ARCHIVE_SHA = "2518bcfca41540e9280a62b4f01328d1831fb13582f13c2e8569d2cd658aaa50"
PREPARATION_SHA = "9f661cf29a32d253c2faa1b56f05fd0103aefe03a182aa8a3c4efe4de4e86386"
PROGRESS_SHA = "a3c7725aa98b36ac2828b3b7e4285a4e6b7b0090dd0471459f1b9f4e20a5361c"
TOOLS = {
    "verify_archive.py": "194a375611e84d2c74c396a2475b3efab50c917fb889288e530cb9501e7faaa3",
    "verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}
INSTRUMENTATION = {
    "archive_k7c003_diagnostic.py": "79cc1130f60affb15fa320be5ce20d2b8c0060bec14124f96301f207def420bb",
    "archive_progress.py": "117f595e8926ff19f097f2cf5a9f1c6d84e6b1507222d53f11e83d1c46d002dc",
    "archive_serial_profile.py": "6af4304edc5dd6d23f64c53b37ca8c36ac4afadd47f9e0c8cb12dca77b474b53",
}
ARTIFACTS = {
    "canonical": {"id":17759265905,"name":"archive-package-K7C003-recovery-51557017437-1",
        "bytes":88547,"sha256":"07893208da982f0096ae0d6bc36ec84850d1b19984a7240b7b8fa88450e3ac08"},
    "diagnostics": {"id":17758991098,"name":"archive-K7C003-complete-diagnostics-51557017437-1",
        "bytes":2416292,"sha256":"8687ead1cb32b2a6cf1339e81e98600841be447db23d0fd50234d1584d99dfa7"},
    "progress": {"id":17758522319,"name":"archive-K7C003-source-bound-progress-51557017437-1",
        "bytes":112223226,"sha256":"f06f562dadaad5346752cd7e431e3691c0d855c5adb03233efdceb19d26a6c57"},
}
ROOT = Path(os.environ["GITHUB_WORKSPACE"])
PINNED = ROOT / "archive-contract"
TEMP = Path(os.environ["RUNNER_TEMP"]) / "serial-archive-collection"
OUT = TEMP / "evidence"
TOKEN = os.environ["GH_TOKEN"]
API = "https://api.github.com/repos/" + REPOSITORY
EVIDENCE = "docs/audit/collected/archive_K7C003_serial_51557017437"
OUT.mkdir(parents=True, exist_ok=False)

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def blob_id(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def api(path, data=None, method=None):
    body = None if data is None else json.dumps(data).encode()
    request = urllib.request.Request(API + path, data=body, method=method,
        headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
                 "Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28"})
    with urllib.request.urlopen(request, timeout=120) as response:
        return json.load(response)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None

def download(artifact):
    request = urllib.request.Request(API+"/actions/artifacts/"+str(artifact["id"])+"/zip",
        headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
                 "X-GitHub-Api-Version":"2022-11-28"})
    try:
        response = urllib.request.build_opener(NoRedirect).open(request, timeout=120)
    except urllib.error.HTTPError as error:
        require(error.code in (301,302,303,307,308), "artifact request did not redirect")
        destination = error.headers["Location"]
        parsed = urllib.parse.urlparse(destination)
        require(parsed.scheme=="https" and bool(parsed.hostname), "non-HTTPS artifact storage")
        # Do not forward the GitHub token to signed storage.
        response = urllib.request.urlopen(destination, timeout=180)
    with response:
        raw = response.read(artifact["bytes"]+1)
    require(len(raw)==artifact["bytes"] and sha(raw)==artifact["sha256"], "artifact bytes/digest differ")
    return raw

def member_name(name):
    path = PurePosixPath(name)
    require(name and "\\" not in name and "\0" not in name and not path.is_absolute()
            and ".." not in path.parts and path.as_posix()==name and name!=".", "unsafe ZIP member")
    return name

def unzip(raw, maximum):
    result, total = {}, 0
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        require(len(archive.infolist())<=20000, "too many ZIP members")
        for info in archive.infolist():
            name = member_name(info.filename)
            require(not info.is_dir() and not stat.S_ISLNK(info.external_attr>>16)
                    and name not in result and 0<=info.file_size<=maximum, "invalid ZIP member")
            total += info.file_size
            require(total<=maximum, "ZIP uncompressed size bound exceeded")
            result[name]=archive.read(info)
    return result

def put_raw(raw):
    result=api("/git/blobs",{"encoding":"base64","content":base64.b64encode(raw).decode()})
    require(result["sha"]==blob_id(raw), "Git blob identity differs")
    return {"git_blob_sha1":result["sha"],"sha256":sha(raw),"bytes":len(raw)}

preserved = {}
def preserve(name, raw):
    member_name(name)
    identity=put_raw(raw)
    target=OUT/name
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(raw)
    preserved[name]=identity
    return identity

def load_module(name, path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

require(os.environ["GITHUB_REPOSITORY"]==REPOSITORY and os.environ["GITHUB_REF"]=="refs/heads/"+BRANCH,
        "collector repository/ref differs")
require(subprocess.check_output(["git","rev-parse","HEAD"],cwd=PINNED).decode().strip()==CONTRACT,
        "canonical contract checkout differs")
for name,digest in TOOLS.items():
    require(sha((PINNED/"tools"/name).read_bytes())==digest,"canonical tool differs: "+name)
for name,digest in INSTRUMENTATION.items():
    require(sha((ROOT/"tools"/name).read_bytes())==digest,"instrumentation differs: "+name)
require(sha((PINNED/"calculation/math_v7.zip").read_bytes())==ARCHIVE_SHA,"original ZIP differs")
run=api("/actions/runs/"+str(RUN))
require(run["head_sha"]==SOURCE_HEAD and run["status"]=="completed" and run["conclusion"]=="success"
        and run["run_attempt"]==1,"source run binding or success differs")
jobs=api("/actions/runs/"+str(RUN)+"/jobs?per_page=100")
require(len(jobs["jobs"])==jobs["total_count"],"job pagination is incomplete")
matched=[job for job in jobs["jobs"] if job["id"]==JOB]
require(len(matched)==1,"source job missing")
job=matched[0]
require(job["head_sha"]==SOURCE_HEAD and job["status"]=="completed" and job["conclusion"]=="success",
        "source job binding or success differs")
required_steps=[
    "Verify K7C003 with 16 GiB cap and recorded serial elaboration",
    "Preserve source-bound local progress from this exact attempt",
    "Retain attempt progress artifact independently of cache eviction",
]
steps={step["name"]:step for step in job["steps"]}
require(all(steps[name]["conclusion"]=="success" for name in required_steps),"canonical/progress step failed")
members, transports = {}, {}
for role, expected in ARTIFACTS.items():
    observed=api("/actions/artifacts/"+str(expected["id"]))
    require(observed["workflow_run"]["id"]==RUN and observed["workflow_run"]["head_sha"]==SOURCE_HEAD
            and observed["name"]==expected["name"] and not observed["expired"]
            and observed["size_in_bytes"]==expected["bytes"]
            and observed["digest"]=="sha256:"+expected["sha256"], "artifact metadata differs: "+role)
    raw=download(expected)
    members[role]=unzip(raw,512*1024**2 if role=="progress" else 256*1024**2)
    transports[role]={**expected,"source_run":RUN,"source_head":SOURCE_HEAD,
                      "member_count":len(members[role]),"byte_identity_verified":True}
    if role!="progress":
        transports[role]["original_zip_git_blob"]=put_raw(raw)
    # The 112 MB compiled progress ZIP stays in its original 30-day Actions
    # artifact. Validate all payload members and retain its compact manifest.
    del raw
preserve("source-run.json",encode(run))
preserve("source-job.json",encode(job))

canonical=members["canonical"]
expected_names={"archive-preparation.json","verification.json","verification.log","receipt.json","runner-resources.json"}
require(set(canonical)==expected_names,"canonical artifact member set differs")
canonical_dir=TEMP/"canonical"
canonical_dir.mkdir()
for name,raw in canonical.items():
    (canonical_dir/name).write_bytes(raw)
    preserve("canonical/"+name,raw)
sys.path.insert(0,str(PINNED/"tools"))
runner=load_module("p196_original_archive_runner",PINNED/"tools/verify_archive.py")
archive=PINNED/"calculation/math_v7.zip"
bundle=runner.read_bundle(archive)
spec=runner.specification(archive,[PACKAGE],bundle)
expected=spec["manifest"]
require(expected["input_fingerprint"]==FINGERPRINT and expected["archive_lean_members"]==649
        and expected["active_dependency_modules"]==16 and expected["archive_final_theorems"]==2,
        "canonical original package inputs differ")
staged=TEMP/"prepared"
preparation=runner.prepare(archive,staged,[PACKAGE],bundle)
require((staged/"archive-preparation.json").read_bytes()==canonical["archive-preparation.json"]
        and sha(canonical["archive-preparation.json"])==PREPARATION_SHA,"exact original preparation differs")
report=json.loads(canonical["verification.json"])
receipt=json.loads(canonical["receipt.json"])
require(runner.validate_report(report,spec)==[],"canonical complete report validation failed")
aggregate_path=TEMP/"single-package-aggregate.json"
aggregate_code=runner.aggregate(archive,canonical_dir,aggregate_path,bundle)
aggregate=json.loads(aggregate_path.read_bytes())
other_packages=sorted({stem for _,stem in bundle[1]}-{PACKAGE})
require(aggregate_code==1 and aggregate["verified_packages"]==[PACKAGE]
        and aggregate["verified_archive_modules"]==649 and aggregate["verified_final_theorems"]==2
        and aggregate["package_input_fingerprints"]=={PACKAGE:FINGERPRINT}
        and aggregate["errors"]==[
            "missing or unverified packages: "+", ".join(other_packages),
            "verified source union does not equal every Lean member of the ZIP"],
        "original aggregator did not accept exactly this package")
preserve("canonical/single-package-aggregate.json",aggregate_path.read_bytes())
require(receipt["resources"]["address_space_limit_gib_per_process"]==16.0,
        "successful attempt used a different memory cap")
require(report["phases"]["kernel_replay"]["requested_replay_count"]==665
        and report["phases"]["kernel_replay"]["accepted_unchanged_count"]==0,
        "successful cold attempt did not freshly replay all 665 modules")

diagnostic=members["diagnostics"]
needed={"recovery-contract.json","recovery-outcome.json","cache-availability.json","serial-profile/profile.json",
        "serial-profile/bin/lake","bin/lake"}
require(needed<=set(diagnostic),"diagnostic artifact lacks required provenance/profile files")
contract=json.loads(diagnostic["recovery-contract.json"])
outcome=json.loads(diagnostic["recovery-outcome.json"])
cache=json.loads(diagnostic["cache-availability.json"])
profile=json.loads(diagnostic["serial-profile/profile.json"])
require(contract["input_fingerprint"]==FINGERPRINT and contract["contract_commit"]==CONTRACT
        and contract["controller_sha256"]==INSTRUMENTATION["archive_k7c003_diagnostic.py"]
        and contract["serial_elaboration_requested"] is True
        and contract["requested_address_space_limit_gib_per_process"]==16,"diagnostic contract differs")
require(outcome["status"]=="canonical-run-completed" and outcome["return_code"]==0
        and outcome["input_fingerprint"]==FINGERPRINT
        and outcome["cache_mode"]=="cold-after-confirmed-cache-absence"
        and outcome["requested_address_space_limit_gib_per_process"]==16
        and outcome["canonical_acceptance_unchanged"] is True,"successful diagnostic outcome differs")
require(cache["status"]=="queried" and cache["query_exit_code"]==0 and cache["exact_matches"]==[]
        and cache["input_fingerprint"]==FINGERPRINT and cache["github_run_id"]==str(RUN)
        and cache["github_run_attempt"]=="1"
        and outcome["cache_observation_sha256"]==sha(diagnostic["cache-availability.json"]),
        "explicit cold-start observation differs")
expected_profile=b'weakLeanArgs = ["-DElab.async=false"]\n'+(PINNED/"lean/lakefile.toml").read_bytes()
require(profile["input_fingerprint"]==FINGERPRINT and profile["selected_packages"]==[PACKAGE]
        and profile["profile"]=={"weakLeanArgs":["-DElab.async=false"]}
        and profile["original_lakefile_sha256"]==sha((PINNED/"lean/lakefile.toml").read_bytes())
        and profile["profile_sha256"]==sha(expected_profile) and profile["preparation_sha256"]==PREPARATION_SHA
        and profile["helper_sha256"]==INSTRUMENTATION["archive_serial_profile.py"]
        and profile["wrapper_sha256"]==sha(diagnostic["serial-profile/bin/lake"])
        and profile["original_lean_sources_edited"] is False
        and profile["canonical_configuration_edited"] is False
        and profile["kernel_checking_disabled"] is False
        and profile["canonical_acceptance_unchanged"] is True,"serial profile contract differs")
require(sha(diagnostic["bin/lake"])==INSTRUMENTATION["archive_k7c003_diagnostic.py"],
        "actual observer differs from reviewed controller")
require(outcome["execution_profile"]==dict(profile,receipt_sha256=sha(diagnostic["serial-profile/profile.json"])),
        "attempt outcome does not bind the exact execution-profile receipt")
profile_calls=[(name,json.loads(raw)) for name,raw in diagnostic.items()
               if re.fullmatch(r"serial-profile/calls/[^/]+\.json",name)]
require(bool(profile_calls),"missing actual serial-profile invocations")
applied=[]
project=str(PurePosixPath(profile["profile_file"]).parent)
for name,record in profile_calls:
    require(record["profile_sha256"]==profile["profile_sha256"] and record["input_fingerprint"]==FINGERPRINT,
            "profile invocation input binding differs")
    expected_apply=record["cwd"]==project and record["requested_argv"][1:2]==["build"]
    require(record["profile_applied"] is expected_apply,"profile applied outside selected build")
    requested=record["requested_argv"]
    expected_argv=[requested[0],"-f","lakefile.archive-serial.toml",*requested[1:]] if expected_apply else requested
    require(record["delegated_argv"]==expected_argv,"profile changed more than selected config arguments")
    if expected_apply:
        applied.append((name,record))
require(len(applied)==1,"selected project did not have exactly one observed serial build")
build_requested=applied[0][1]["requested_argv"]
# The pinned full-mode verifier invokes bare lake build; the unchanged
# defaultTargets/P196.+ configuration supplies all modules. Its canonical
# report and replay validator above already require the exact 665-module set.
require(build_requested==["lake","build"],"observed serial build differs from pinned full-mode invocation")
for name in sorted(needed-{"bin/lake","serial-profile/bin/lake"}):
    preserve("diagnostics/"+name,diagnostic[name])
preserve("diagnostics/serial-build-invocation.json",diagnostic[applied[0][0]])
preserve("diagnostics/exact-lake-profile.toml",expected_profile)

observed_calls=[]
build_calls=[]
peaks={"all":{},"selected_build":{},"selected_build_branch":{}}
sample_counts={"all":0,"selected_build":0,"selected_build_branch":0}
process_counts={"all":0,"selected_build":0,"selected_build_branch":0}
def measure(metric,value):
    if metric=="Threads":
        return int(value)
    fields=value.split()
    require(len(fields)==2 and fields[1]=="kB","unexpected process memory units")
    return int(fields[0])*1024

for name,raw in sorted(diagnostic.items()):
    if not re.fullmatch(r"calls/[^/]+/invocation\.json",name):
        continue
    record=json.loads(raw)
    folder=name.rsplit("/",1)[0]
    require(record["status"]=="forwarded","observer did not finish forwarding")
    for stream in ("stdout","stderr"):
        data=diagnostic[folder+"/"+stream+".bin"]
        require(len(data)==record[stream+"_bytes"] and sha(data)==record[stream+"_sha256"],
                "independent child stream differs")
    is_build=record["cwd"]==project and record["argv"][1:2]==["build"]
    if is_build:
        require(record["argv"]==build_requested and record["return_code"]==0,
                "canonical build observer differs from profile invocation")
        require(record["memory_before"]["rlimit_as_soft_hard_bytes"]==[16*1024**3,16*1024**3],
                "actual canonical build address-space cap differs")
        build_calls.append((name,record))
        preserve("diagnostics/build-invocation.json",raw)
        preserve("diagnostics/build-stdout.bin",diagnostic[folder+"/stdout.bin"])
        preserve("diagnostics/build-stderr.bin",diagnostic[folder+"/stderr.bin"])
    observed_calls.append({"member":name,"sha256":sha(raw),"return_code":record["return_code"],
                           "selected_project_build":is_build,"argv":record["argv"],"cwd":record["cwd"]})
    samples_name=folder+"/resource-samples.jsonl"
    require(samples_name in diagnostic,"observer resource samples missing")
    for line in diagnostic[samples_name].splitlines():
        sample=json.loads(line)
        buckets=["all"]+(["selected_build"] if is_build else [])
        for key in buckets:
            sample_counts[key]+=1
        branch_in_sample=False
        for process in sample["processes"]:
            require(isinstance(process.get("cmdline"),list),"resource sample lacks actual command line")
            branch=is_build and any("K7C003Branch" in arg for arg in process["cmdline"])
            targets=buckets+(["selected_build_branch"] if branch else [])
            branch_in_sample|=branch
            for key in targets:
                process_counts[key]+=1
                for metric in ("VmSize","VmPeak","VmRSS","VmHWM","Threads"):
                    if metric not in process:
                        continue
                    value=measure(metric,process[metric])
                    if value>peaks[key].get(metric,{}).get("value",-1):
                        peaks[key][metric]={"value":value,"unit":"count" if metric=="Threads" else "bytes",
                            "sampled_at_utc":sample["sampled_at_utc"],"observer_member":name,
                            "pid":process["pid"],"process":process}
            if branch:
                require(any("K7C003Branch" in arg for arg in process["cmdline"]),"branch command lost")
        if branch_in_sample:
            sample_counts["selected_build_branch"]+=1
require(len(build_calls)==1 and sample_counts["selected_build_branch"]>0,
        "actual selected Branch process was not observed")
resource_summary={"schema":1,"sample_counts":sample_counts,"process_observation_counts":process_counts,
    "peaks":peaks,"canonical_maximum_child_rss_kib":receipt["resources"]["maximum_child_rss_kib"],
    "address_space_limit_gib_per_process":16,"requested_lean_pool_size":1,
    "physical_memory_bytes":build_calls[0][1]["memory_before"]["physical_memory_bytes"],
    "caveat":"Sampled per-process values are not guaranteed instantaneous or aggregate peaks; maximum RSS and maximum virtual size can belong to different processes.",
    "original_failure_comparison":{"16_gib":{"peak_observed_threads":342,"peak_observed_virtual_bytes":17023774720},
        "32_gib":{"peak_observed_threads":754,"peak_observed_virtual_bytes":34344742912},
        "scope":"Earlier samples lacked command lines; these historical global peaks are not assigned to Branch solely from those old samples."}}
preserve("diagnostics/resource-summary.json",encode(resource_summary))
preserve("diagnostics/observed-lake-calls.json",encode(observed_calls))
preserve("diagnostics/member-identities.json",encode({name:{"bytes":len(raw),"sha256":sha(raw)}
                                                     for name,raw in sorted(diagnostic.items())}))

progress=members["progress"]
required_progress={"provenance.json","preparation-outcome.json","preservation-outcome.json",
    "progress/progress-manifest.json","progress/archive-preparation.json",
    "progress/origin-attempt-receipt.json","progress/lake-progress.tar.gz"}
require(set(progress)==required_progress,"progress artifact member set differs")
progress_manifest=json.loads(progress["progress/progress-manifest.json"])
progress_outcome=json.loads(progress["preservation-outcome.json"])
require(sha(progress["progress/progress-manifest.json"])==PROGRESS_SHA
        and progress_outcome["status"]=="source-bound-partial-progress-preserved"
        and progress_outcome["bundle_manifest_sha256"]==PROGRESS_SHA
        and progress["progress/archive-preparation.json"]==canonical["archive-preparation.json"]
        and progress["progress/origin-attempt-receipt.json"]==canonical["receipt.json"],
        "retained progress does not bind the exact accepted attempt")
provenance=progress_manifest["provenance"]
require(provenance["source_kind"]=="current-canonical-attempt"
        and provenance["origin"]["run_id"]==RUN and provenance["origin"]["head_sha"]==SOURCE_HEAD
        and provenance["capture"]["run_id"]==RUN and provenance["capture"]["head_sha"]==SOURCE_HEAD
        and provenance["capture"]["repository"]==REPOSITORY
        and provenance["canonical_attempt"]["receipt_sha256"]==sha(canonical["receipt.json"]),
        "progress producer provenance differs")
progress_dir=TEMP/"retained-progress"
progress_dir.mkdir()
for name,raw in progress.items():
    if name.startswith("progress/"):
        target=progress_dir/name.removeprefix("progress/")
        target.write_bytes(raw)
    if not name.endswith("lake-progress.tar.gz"):
        preserve("progress/"+name,raw)
transport=load_module("p196_progress_transport",ROOT/"tools/archive_progress.py")
restored=transport.restore(types.SimpleNamespace(contract_root=PINNED,archive=archive,work=staged,
    package=PACKAGE,fingerprint=FINGERPRINT,bundle=progress_dir,expected_manifest_sha256=PROGRESS_SHA))
require(restored["status"]=="partial-progress-restored" and restored["cache_files"]==4742
        and restored["manifest_sha256"]==PROGRESS_SHA and restored["compiler_invoked"] is False
        and restored["verification_claimed"] is False,"retained progress validation failed")
preserve("progress/transport-validation.json",encode(restored))
summary={"schema":1,"kind":"original-source-serial-archive-receipt-validation","status":"passed",
    "repository":REPOSITORY,"source_contract_commit":CONTRACT,"package":PACKAGE,
    "source_run_id":RUN,"source_job_id":JOB,"source_head_sha":SOURCE_HEAD,
    "source_run_url":"https://github.com/"+REPOSITORY+"/actions/runs/"+str(RUN),
    "input_fingerprint":FINGERPRINT,"archive_sha256":ARCHIVE_SHA,"preparation_sha256":PREPARATION_SHA,
    "archive_modules":649,"active_dependency_modules":16,"total_modules_freshly_replayed":665,
    "verified_final_endpoints":2,"canonical_receipt_sha256":sha(canonical["receipt.json"]),
    "canonical_report_sha256":sha(canonical["verification.json"]),
    "canonical_log_sha256":sha(canonical["verification.log"]),"canonical_acceptance_unchanged":True,
    "original_lean_sources_edited":False,"serial_profile_sha256":profile["profile_sha256"],
    "execution_change":{"weakLeanArgs":["-DElab.async=false"],"selected_project_build_only":True,
        "address_space_limit_gib_per_process":16,"explicit_cold_start":True},
    "phases":{name:report["phases"][name]["status"] for name in ("rules","build","kernel_replay","axioms")},
    "resource_summary":resource_summary,"progress_transport":restored,"transports":transports,
    "collector":{"head_sha":os.environ["GITHUB_SHA"],"run_id":int(os.environ["GITHUB_RUN_ID"]),
        "run_attempt":int(os.environ["GITHUB_RUN_ATTEMPT"]),"performs_lean_compilation":False,
        "performs_kernel_replay":False,"validated_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "prior_collector_attempt":{"run_id":51565341714,"job_id":159370447729,"status":"failed metadata assertion after canonical package acceptance",
            "correction":"The pinned full-mode verifier invokes bare lake build using the exact defaultTargets/P196.+ config; explicit module arguments are used only in selected/changed mode."}},
    "scope":"This accepts one original archive package using the pinned canonical gates. All31-package acceptance remains incomplete; prior failure receipts remain historical evidence.",
    "preserved":dict(preserved)}
preserve("validation.json",encode(summary))
head=os.environ["GITHUB_SHA"]
ref=api("/git/ref/heads/"+BRANCH)
require(ref["object"]["sha"]==head,"collector branch advanced before evidence commit")
parent=api("/git/commits/"+head)
tree=api("/git/trees",{"base_tree":parent["tree"]["sha"],"tree":[
    {"path":EVIDENCE+"/"+name,"mode":"100644","type":"blob","sha":identity["git_blob_sha1"]}
    for name,identity in sorted(preserved.items())]})
commit=api("/git/commits",{"message":"Bind the successful source-preserving K7C003 serial archive receipt",
    "tree":tree["sha"],"parents":[head]})
api("/git/refs/heads/"+BRANCH,{"sha":commit["sha"],"force":False},method="PATCH")
result={"status":"passed","collector_commit":head,"evidence_commit":commit["sha"],"evidence_tree":tree["sha"],
    "evidence_prefix":EVIDENCE,"validation_blob":preserved["validation.json"],
    "progress_manifest_blob":preserved["progress/progress/progress-manifest.json"],
    "canonical_receipt_blob":preserved["canonical/receipt.json"],
    "resources_blob":preserved["diagnostics/resource-summary.json"],"transports":transports}
(OUT/"publication.json").write_bytes(encode(result))
print(json.dumps(result,indent=2,sort_keys=True))
