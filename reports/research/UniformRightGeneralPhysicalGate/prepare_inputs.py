"""Reconstruct one new target; never compile/replay old modules."""
from pathlib import Path, PurePosixPath
import gzip,hashlib,io,json,os,subprocess,sys,tarfile
ROOT=Path.cwd()
OLD=ROOT/"reports/research/FixedTraceK4PhysicalGate"
SCOPE=ROOT/"reports/research/UniformRightGeneralPhysicalGate"
BASE="9e9574f7c7ce57c4799163df489e5aa1fc84d4b6"
OLD_MANIFEST="bab11884796a5fb859b76629e941e7fce07024ea098ff875b93909c9ae05dd4c"
OLD_ARCHIVE="741909d1a24f08ec65942eb52ef348d0fb8aee21dbc5817a63cc402b22389caa"
RUNNER="e7dd4ca9334b18ef81f1b823cd78ef054c7f05bdfe89af2cb4c8103cbe2a8f23"
SPECS=[{'module': 'P196.UniformRightCapCorner.GeneralPhysical', 'file': 'GeneralPhysical.lean', 'sha256': '26eb681947293eb70f029e7a4b0835354088f441c21f022c4ad16375bf32e5b1', 'git_blob': '81deb9a044ebe13ca8ec3711720c5ee779c28e61', 'imports': ['P196.UniformCapGluing.HeadPin'], 'endpoints': ['N76UniformRightCapCorner.accepted_shifted_first_three_uniform', 'N76UniformRightCapCorner.accepted_advancing_first_two_uniform']}]
BRANCH="research/05cba-general-physical-retry1"
sha=lambda b:hashlib.sha256(b).hexdigest()
old_bytes=(OLD/"manifest.json").read_bytes()
assert sha(old_bytes)==OLD_MANIFEST
old=json.loads(old_bytes)
assert subprocess.check_output(["git","rev-parse","HEAD^"],text=True).strip()==BASE
assert os.environ["GITHUB_REF_NAME"]==BRANCH
assert sha((OLD/"run_targets.py").read_bytes())==old["runner_sha256"]==RUNNER
assert len(old["archive_parts"])==107 and len(old["archive_files"])==224
assert old["pending_modules"]==["P196.UniformRightCapCorner.EvenArithmetic","P196.UniformRightCapCorner.EvenHead","P196.UniformHeadZeroCut.Arithmetic","P196.UniformHeadZeroCut.Window","P196.UniformHeadZeroCut.Main","P196.UniformHeadZeroCut.Physical"]
assert len(old["modules"])==104
assert old["toolchain"]=="leanprover/lean4:v4.19.0"
assert old["official_checker_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f"
assert old["resource_limits"]=={"one_cpu":True,"lean_threads":1,"address_space_bytes":8589934592,"cpu_seconds_per_command":1200,"wall_seconds_per_command":1200}
for path,want in old["protected_git_blobs"].items():
    assert subprocess.check_output(["git","hash-object",path],text=True).strip()==want,path
for path,want in old["protected_source_pins"].items():
    assert sha((ROOT/path).read_bytes())==want,path
parts=[]
for row in old["archive_parts"]:
    data=(ROOT/row["path"]).read_bytes()
    assert len(data)==row["bytes"] and sha(data)==row["sha256"],row["path"]
    parts.append(data)
packed=b"".join(parts)
assert len(packed)==old["archive_bytes"]
assert sha(packed)==old["archive_sha256"]==OLD_ARCHIVE
files={}
with tarfile.open(fileobj=io.BytesIO(packed),mode="r:gz") as archive:
    for member in archive:
        path=PurePosixPath(member.name)
        assert member.isfile() and not path.is_absolute() and ".." not in path.parts
        assert member.name not in files and member.name in old["archive_files"]
        data=archive.extractfile(member).read()
        assert sha(data)==old["archive_files"][member.name],member.name
        files[member.name]=data
assert set(files)==set(old["archive_files"])
del packed,parts
sys.path.insert(0,str(ROOT/"tools"))
from lean_source import banned_matches,imports,meta_matches,strip
prior=0
for module,row in old["modules"].items():
    stem="overlay/"+module.replace(".","/")
    source=files[stem+".lean"]
    assert sha(source)==row["source_sha256"],module
    text=source.decode()
    assert imports(text)==row["imports"],module
    assert not list(banned_matches(strip(text))) and not list(meta_matches(strip(text))),module
    assert all(d in old["modules"] for d in row["imports"] if d.startswith("P196."))
    if row["status"]=="previously_verified":
        assert sha(files[stem+".olean"])==row["olean_sha256"],module
        prior+=1
    else:
        assert module in old["pending_modules"]
        assert row["status"]=="pending_target" and stem+".olean" not in files
assert prior==98
config=json.loads(old_bytes)
for excluded in old["pending_modules"]:
    del config["modules"][excluded]
    del files["overlay/"+excluded.replace(".","/")+".lean"]
for spec in SPECS:
    module=spec["module"]
    source=(SCOPE/spec["file"]).read_bytes()
    assert sha(source)==spec["sha256"]
    assert subprocess.check_output(["git","hash-object",str(SCOPE/spec["file"])],text=True).strip()==spec["git_blob"]
    text=source.decode()
    assert imports(text)==spec["imports"]
    assert not list(banned_matches(strip(text))) and not list(meta_matches(strip(text)))
    assert module not in config["modules"]
    files["overlay/"+module.replace(".","/")+".lean"]=source
    config["modules"][module]={"status":"pending_target","source_sha256":spec["sha256"],
        "imports":spec["imports"],"expected_endpoints":spec["endpoints"]}
new_names=[spec["module"] for spec in SPECS]
assert len(config["modules"])==99
assert all(r["status"]=="previously_verified" for n,r in config["modules"].items() if n not in new_names)
for module,row in config["modules"].items():
    assert all(d in config["modules"] for d in row["imports"] if d.startswith("P196.")),module
seen=set()
def visit(module):
    for dep in config["modules"][module]["imports"]:
        if dep.startswith("P196.") and dep not in seen:
            seen.add(dep);visit(dep)
visit("P196.UniformRightCapCorner.GeneralPhysical")
assert len(seen)==85 and all(config["modules"][n]["status"]=="previously_verified" for n in seen)
provenance={"status":"EXACT_OLD_INPUTS_VALIDATED_NEW_TARGET_PENDING",
    "old_source_commit":BASE,"new_source_commit":os.environ["GITHUB_SHA"],
    "old_manifest_sha256":OLD_MANIFEST,"old_archive_sha256":OLD_ARCHIVE,
    "old_chunks_checked":107,"old_archive_payloads_checked":224,
    "old_source_modules_checked":104,"unchanged_previously_verified_objects":98,
    "new_targets":SPECS,"runner_sha256":RUNNER,
    "old_module_compiles":0,"old_module_replays":0,"actual_transitive_previous_imports":85,
    "preserved_failed_input_run":51552544794,"excluded_original_pending_modules":old["pending_modules"],
    "original_symbolic1_uploads_untouched":True,"P196_decided":False}
files["evidence/cloud_recovery/ORIGINAL_INPUT_MANIFEST.json"]=old_bytes
files["evidence/cloud_recovery/PROVENANCE.json"]=(json.dumps(provenance,indent=2)+"\n").encode()
buffer=io.BytesIO()
with gzip.GzipFile(fileobj=buffer,mode="wb",mtime=0,compresslevel=6) as compressed:
    with tarfile.open(fileobj=compressed,mode="w|") as archive:
        for name,data in sorted(files.items()):
            info=tarfile.TarInfo(name)
            info.size,info.mode,info.mtime=len(data),0o644,0
            archive.addfile(info,io.BytesIO(data))
packed=buffer.getvalue()
archive_path=SCOPE/"generated-input.tar.gz"
archive_path.write_bytes(packed)
config.update(status="RECONSTRUCTED_INPUTS_PENDING_TARGET_GATE",branch=BRANCH,parent_commit=BASE,
    pending_modules=new_names,already_verified_local_targets=[],current_target_endpoint_count=2,
    archive_sha256=sha(packed),archive_bytes=len(packed),
    archive_parts=[{"path":str(archive_path.relative_to(ROOT)),"sha256":sha(packed),"bytes":len(packed)}],
    archive_files={name:sha(data) for name,data in sorted(files.items())},
    claim_scope="GeneralPhysical only; 98 exact old objects are reused without compilation or replay.",
    cloud_reconstruction_provenance=provenance,P196_decided=False)
manifest_path=SCOPE/"generated-manifest.json"
manifest_path.write_text(json.dumps(config,indent=2)+"\n")
pins=dict(provenance,generated_manifest_sha256=sha(manifest_path.read_bytes()),
    generated_archive_sha256=sha(packed),generated_archive_bytes=len(packed),
    generated_archive_payloads=len(files),generated_manifest_path=str(manifest_path.relative_to(ROOT)),
    target_module_count=1,target_endpoint_count=2)
(SCOPE/"NEW_INPUT_PINS.json").write_text(json.dumps(pins,indent=2)+"\n")
print("P196_GENERALPHYSICAL_INPUT_PINS_BEGIN")
print(json.dumps(pins,indent=2))
print("P196_GENERALPHYSICAL_INPUT_PINS_END")
