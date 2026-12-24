"""Reconstruct the guided UpperControl and UpperArithmetic targets; never compile/replay old modules."""
from pathlib import Path, PurePosixPath
import gzip,hashlib,io,json,os,subprocess,sys,tarfile
ROOT=Path.cwd()
OLD=ROOT/"reports/research/FixedTraceK4PhysicalGate"
SCOPE=ROOT/"reports/research/UniformRightCapUpperGate"
BASE="a8f9894a50f12575a27910137a907fb9a202ff3f"
OLD_MANIFEST="6e7460c614dc449d21433c35005fcd88b52d328e210e7428afaa4bceec46ee4d"
OLD_ARCHIVE="ca7e243077ad3966dcf131100f84d5175ba79180c4ce2ed61db16dc04d54f911"
RUNNER="e7dd4ca9334b18ef81f1b823cd78ef054c7f05bdfe89af2cb4c8103cbe2a8f23"
SPECS=[{'module': 'P196.UniformRightCapCorner.UpperControl', 'file': 'UpperControl.lean', 'sha256': '9da434fb8f4fe9e65c71a7879f9f7bfb1090c6275897678268ad61aa484dbc97', 'git_blob': '57e3d4cab58981d44e6c61465aedb957f1a94b0e', 'imports': ['Lean.Elab.Tactic.Omega'], 'endpoints': ['N76UniformRightCapCorner.parametric_shifted_middle_control']}, {'module': 'P196.UniformRightCapCorner.UpperArithmetic', 'file': 'UpperArithmetic.lean', 'sha256': '2e724f77e7575d8cb309c176b158018651277222612e1c080d71006a2ac64095', 'git_blob': '19aa136b144fdd080035707964975e467b230c0b', 'imports': ['P196.UniformRightCapCorner.UpperControl', 'Lean.Elab.Tactic.Omega'], 'endpoints': ['N76UniformRightCapCorner.parametric_shifted_middle_control', 'N76UniformRightCapCorner.parametric_even_corner_upper']}]
BRANCH="research/05cba-upper-arithmetic-repair1"
sha=lambda b:hashlib.sha256(b).hexdigest()
old_bytes=(OLD/"manifest.json").read_bytes()
assert sha(old_bytes)==OLD_MANIFEST
old=json.loads(old_bytes)
assert subprocess.check_output(["git","rev-parse","HEAD^"],text=True).strip()==BASE
assert os.environ["GITHUB_REF_NAME"]==BRANCH
assert sha((OLD/"run_targets.py").read_bytes())==old["runner_sha256"]==RUNNER
assert len(old["archive_parts"])==113 and len(old["archive_files"])==349
assert old["pending_modules"]==["P196.FixedTraceK4Cut.AllWidth"]
assert len(old["modules"])==130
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
        assert module=="P196.FixedTraceK4Cut.AllWidth"
        assert row["status"]=="pending_target" and stem+".olean" not in files
assert prior==129
config=json.loads(old_bytes)
del config["modules"]["P196.FixedTraceK4Cut.AllWidth"]
del files["overlay/P196/FixedTraceK4Cut/AllWidth.lean"]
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
assert len(config["modules"])==131
assert all(r["status"]=="previously_verified" for n,r in config["modules"].items() if n not in new_names)
provenance={"status":"EXACT_OLD_INPUTS_VALIDATED_NEW_TARGET_PENDING",
    "old_source_commit":BASE,"new_source_commit":os.environ["GITHUB_SHA"],
    "old_manifest_sha256":OLD_MANIFEST,"old_archive_sha256":OLD_ARCHIVE,
    "old_chunks_checked":113,"old_archive_payloads_checked":349,
    "old_source_modules_checked":130,"unchanged_previously_verified_objects":129,
    "new_targets":SPECS,"runner_sha256":RUNNER,
    "original_upper_timeout_run":51549965491, "public_unique_endpoints":2,
    "old_module_compiles":0,"old_module_replays":0,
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
    pending_modules=new_names,already_verified_local_targets=[],current_target_endpoint_count=3,
    archive_sha256=sha(packed),archive_bytes=len(packed),
    archive_parts=[{"path":str(archive_path.relative_to(ROOT)),"sha256":sha(packed),"bytes":len(packed)}],
    archive_files={name:sha(data) for name,data in sorted(files.items())},
    claim_scope="UpperControl and UpperArithmetic targets only; 129 exact old objects are reused without compilation or replay.",
    cloud_reconstruction_provenance=provenance,P196_decided=False)
manifest_path=SCOPE/"generated-manifest.json"
manifest_path.write_text(json.dumps(config,indent=2)+"\n")
pins=dict(provenance,generated_manifest_sha256=sha(manifest_path.read_bytes()),
    generated_archive_sha256=sha(packed),generated_archive_bytes=len(packed),
    generated_archive_payloads=len(files),generated_manifest_path=str(manifest_path.relative_to(ROOT)),
    target_module_count=2,target_endpoint_count=3)
(SCOPE/"NEW_INPUT_PINS.json").write_text(json.dumps(pins,indent=2)+"\n")
print("P196_UPPER_INPUT_PINS_BEGIN")
print(json.dumps(pins,indent=2))
print("P196_UPPER_INPUT_PINS_END")
