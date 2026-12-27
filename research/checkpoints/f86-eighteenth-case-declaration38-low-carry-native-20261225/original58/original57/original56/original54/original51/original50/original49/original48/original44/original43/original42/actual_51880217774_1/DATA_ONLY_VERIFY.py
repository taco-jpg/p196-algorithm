#!/usr/bin/env python3
"""Data-only custody verification of an already-acquired failed Eight17 original.
Never imports or executes any archived/controller/helper/proof code.
"""
from pathlib import Path, PurePosixPath
import base64, collections, hashlib, json, os, re, stat, zipfile, zlib

BASE = Path("/home/agent/audit_eight17_recdepth_custody_0001")
ORIGINAL = Path("/home/agent/root_eight17_recdepth_original_51880217774")
BOOT = Path("/home/agent/root_eight17_recdepth_activation/packet")
OUT = BASE / "publication"
PARENT = "d5f3085b45984e9cd8a0617651c152cc6e2d4231"
PACKET_ROOT = "research/checkpoints/f86-eight17-recursion-diagnostic-native-20261225"
EVIDENCE_ROOT = PACKET_ROOT + "/actual_51880217774_1"
MODULE = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen"
NAME = MODULE.split(".")[-1]
NATIVE = "r64-eight17-native"
RUN_PATH = NATIVE + "/evidence/run.json"
LOG_PATH = NATIVE + "/evidence/" + NAME + ".compile.log"
SRC_PATH = NATIVE + "/lean/" + MODULE.replace(".", "/") + ".lean"
AUD_PATH = NATIVE + "/lean/Audits/" + NAME + ".lean"
OBJ_PATH = NATIVE + "/objects/" + MODULE.replace(".", "/") + ".olean"
EXPORT_PATH = "r64-eight17-native-export-manifest.json"
checks = []
def need(label, condition, evidence=None):
    row = {"check": label, "passed": bool(condition)}
    if evidence is not None:
        row["evidence"] = evidence
    checks.append(row)
    if not condition:
        raise AssertionError(label)
def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}
def simple(raw):
    p = pin(raw)
    return {k:p[k] for k in ("bytes","sha256")}
def dump(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2, ensure_ascii=False) + "\n")
def emit(path, raw):
    target = OUT / path
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(raw)
    os.chmod(target, 0o644)
def safe(name):
    q = PurePosixPath(name)
    return bool(name) and not q.is_absolute() and ".." not in q.parts and "\\" not in name and str(q) == name
def imports(raw):
    # All selected source bodies have literal one-line import declarations.
    result = []
    for line in raw.decode().splitlines():
        match = re.fullmatch(r"\s*import\s+([A-Za-z0-9_. ]+)\s*", line)
        if match:
            result.extend(match.group(1).split())
    return result

OUT.mkdir(parents=True, exist_ok=True)
meta_raw = (ORIGINAL/"ORIGINAL_METADATA.json").read_bytes()
meta = json.loads(meta_raw)
lib_raw = (ORIGINAL/"LIBRARY_RECEIPT.json").read_bytes()
lib = json.loads(lib_raw)
mat_raw = (ORIGINAL/"MATERIALIZED_METADATA.json").read_bytes()
mat = json.loads(mat_raw)
outer_path = ORIGINAL/"P196_Eight17_Recdepth_Original_51880217774.zip"
outer = outer_path.read_bytes()
inner = (ORIGINAL/"ORIGINAL_INNER.zip").read_bytes()
job_raw = (ORIGINAL/"ORIGINAL_JOB.log").read_bytes()
need("outer_exact_identity", simple(outer) == {"bytes":7693810,"sha256":"39593849885ac6f55d65eb1a7ea28c3b4a93a5a40ab8935a61ca20dcd50ca664"})
need("inner_exact_identity", simple(inner) == {"bytes":7892459,"sha256":"2315b00777fe4080cdb81218c6785f7d2309cc239edc168495c74f3b3b29deb2"})
need("original_job_log_exact_identity", simple(job_raw) == {"bytes":415426,"sha256":"15fe3b0c8fa07fd0cf854766bce07f7bdde488b8e12aabf56baa712c1daf613d"})
need("metadata_original_attempt_head", (meta["original_run"]["id"],meta["original_run"]["run_attempt"],meta["original_run"]["head_sha"]) == (51880217774,1,PARENT))
need("metadata_original_job_and_failure", len(meta["original_jobs"]["jobs"]) == 1 and meta["original_jobs"]["jobs"][0]["id"] == 160397577104 and meta["original_jobs"]["jobs"][0]["conclusion"] == "failure")
need("metadata_single_log_and_artifact_acquisition", meta["original_log_requests"] == meta["original_artifact_requests"] == 1)
art = meta["original_artifacts"]["artifacts"]
need("provider_artifact_identity",len(art)==1 and art[0]["id"]==17884807954 and art[0]["size_in_bytes"]==len(outer) and art[0]["digest"]=="sha256:"+pin(outer)["sha256"] and art[0]["workflow_run"]["head_sha"]==PARENT)
need("library_identity_version_zero",lib["status"]=="succeeded" and lib["library_file_id"]=="libfile_476bd6b10cfc8191834eb343e044ea5a" and lib["current_version_number"]==0 and lib["file_size_bytes"]==len(outer))
xattrs = {k:os.getxattr(outer_path,k).decode() for k in os.listxattr(outer_path) if k in ("user.library-file-id","user.library-file-version")}
need("library_xattrs_exact",xattrs == {"user.library-file-id":lib["library_file_id"],"user.library-file-version":"0"},xattrs)
with zipfile.ZipFile(outer_path) as oz:
    need("outer_zip_crc",oz.testzip() is None)
    need("one_outer_member",oz.namelist()==["r64-eight17-native-evidence.zip"])
    need("outer_member_equals_saved_inner",oz.read(oz.namelist()[0])==inner)

z=zipfile.ZipFile(ORIGINAL/"ORIGINAL_INNER.zip")
infos=z.infolist()
need("inner_zip_crc",z.testzip() is None)
need("unique_safe_946_members",len(infos)==len({i.filename for i in infos})==946 and all(safe(i.filename) and not i.is_dir() for i in infos))
need("no_private_transfer_member",all(PurePosixPath(i.filename).name!="TRANSFER_PRIVATE.json" for i in infos))
data = {i.filename:z.read(i) for i in infos}
export = json.loads(data[EXPORT_PATH])
need("manifest_schema_and_failed_job", export["schema"]=="p196-r64-eight17-evidence-export-v1" and export["job_status"]=="failure")
need("manifest_exact_member_set",set(export["members"])==set(data)-{EXPORT_PATH} and len(export["members"])==945)
need("manifest_no_omissions",export["omitted_regular_files"]==[])
need("archive_policy_honest",all(export[k] is False for k in ("old_import_roots_exported","provider_cache_exported","runtime_binary_archive_exported")) and export["allowed_new_objects"]==[OBJ_PATH])
mat_rows = {r["path"]:r for r in mat["members"]}
archive_rows = []
for i in infos:
    n,raw=i.filename,data[i.filename]
    q=pin(raw)
    mode=i.external_attr>>16
    need("archive_member_regular:"+n,stat.S_IFMT(mode) in (0,stat.S_IFREG) and not (i.flag_bits&1))
    need("archive_member_crc:"+n,(zlib.crc32(raw)&0xffffffff)==i.CRC)
    if n!=EXPORT_PATH:
        need("manifest_member:"+n,simple(raw)==export["members"][n])
    need("materialized_member:"+n,(ORIGINAL/"original"/n).read_bytes()==raw)
    mr=mat_rows[n]
    need("materialized_metadata:"+n,all(mr[k]==v for k,v in {"bytes":q["bytes"],"sha256":q["sha256"],"crc32":i.CRC,"zip_mode":mode}.items()))
    archive_rows.append({"path":n,**q,"crc32":format(i.CRC,"08x"),"zip_external_mode":mode,"permission_mode":stat.S_IMODE(mode),"compressed_bytes":i.compress_size,"compression_type":i.compress_type})
need("materialized_counts_exact",mat["inner_members"]==mat["materialized_file_count"]==946 and set(mat_rows)==set(data))

tree_raw=(BASE/"inputs/ACTUAL_BOOTSTRAP_TREE.json").read_bytes()
tree=json.loads(tree_raw)
need("actual_git_tree_untruncated",tree["sha"]=="0a322a497f8cb5adc857d40c1f535815a8bd17da" and tree.get("truncated") is False)
git_rows={r["path"]:r for r in tree["tree"] if r["type"]=="blob"}
local_paths={f.relative_to(BOOT).as_posix() for f in BOOT.rglob("*") if f.is_file()}
zip_boot={n.removeprefix("r64-eight17-bootstrap/") for n in data if n.startswith("r64-eight17-bootstrap/")}
need("bootstrap_858_exact_path_sets",len(git_rows)==858 and set(git_rows)==local_paths==zip_boot)
bootstrap_rows=[]
for name,g in sorted(git_rows.items()):
    f=BOOT/name
    raw=f.read_bytes()
    p=pin(raw)
    need("bootstrap_body:"+name,not f.is_symlink() and stat.S_IMODE(f.stat().st_mode)==0o644 and g["mode"]=="100644" and g["size"]==p["bytes"] and g["sha"]==p["git_blob_sha1"] and data["r64-eight17-bootstrap/"+name]==raw)
    bootstrap_rows.append({"path":name,**p,"git_mode":g["mode"],"local_mode":stat.S_IMODE(f.stat().st_mode),"archive_path":"r64-eight17-bootstrap/"+name})
pins_raw=(BOOT/"gate_pins.json").read_bytes();pins=json.loads(pins_raw)
need("all_857_pins_present",len(pins["files"])==857 and set(pins["files"])==set(git_rows)-{"gate_pins.json"})
for name,h in pins["files"].items(): need("gate_pin:"+name,pin((BOOT/name).read_bytes())["sha256"]==h)
review=json.loads((BOOT/pins["control_review"]["file"]).read_bytes())
need("genuine_control_descriptor",set(pins["control_review"])=={"file","sha256"} and pin((BOOT/pins["control_review"]["file"]).read_bytes())["sha256"]==pins["control_review"]["sha256"])
need("genuine_control_scope",review["schema"]==1 and review["status"]=="PASS_EIGHT17_42_SOURCE_CONTROL_REVIEW_INACTIVE" and review["approved_scope"]==pins["new_scope"]=={"accepted_inputs":42,"new_modules":1,"new_endpoints":1,"native_stages":3})
need("genuine_full_immutable_approval",review["approved_immutable_input_sha256"]=={k:v for k,v in pins["files"].items() if k!=pins["control_review"]["file"]})
for name,h in review["approved_code_sha256"].items():need("genuine_code_approval:"+name,pins["files"][name]==h)
need("genuine_workflow_approval",review["approved_workflow_sha256"]==pin((BOOT/"WORKFLOW.yml").read_bytes())["sha256"])
need("active_workflow_byte_equality",(BASE/"inputs/ACTIVE_WORKFLOW.yml").read_bytes()==(BOOT/"WORKFLOW.yml").read_bytes())
claim=json.loads((BOOT/"ACTUAL_NATIVE_CLAIM.json").read_bytes())["task"]
need("actual_historical_fence3",claim["taskId"]=="p196-r64-eight17-native-42-1-1" and claim["agentNumber"]==64 and claim["owner"]=="bowen" and claim["fence"]==pins["native_task_fence"]==3)
need("enabled_original_finalized",pins["enabled"] is True and pins["activation_blockers"]==[])
limits={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
need("resource_contract",pins["limits"]==review["approved_limits"]==limits)

run=json.loads(data[RUN_PATH])
need("run_head_pins_failed_scope",run["source_commit"]==PARENT and run["pins_sha256"]==pin(pins_raw)["sha256"] and run["status"]=="failed" and run["scope"]==pins["new_scope"])
need("only_one_compile_attempt",len(run["stages"])==1 and run["native_processes_started"]==run["native_launch_attempts"]==1 and run["stages"][0]["module"]==MODULE and run["stages"][0]["stage"]=="compile")
stage=run["stages"][0]
need("compile_actual_failure",stage["status"]=="failed" and stage["returncode"]==1 and stage["seconds"]==5.179838384 and stage["log_sha256"]==pin(data[LOG_PATH])["sha256"])
need("compile_log_exact",simple(data[LOG_PATH])=={"bytes":1327,"sha256":"d66403c42112aa0a62484582485a9a877e533eb139223fb800a9017348543659"})
need("no_accepted_target_or_object",run["targets"]==[] and OBJ_PATH not in data and not any(n.startswith(NATIVE+"/objects/") for n in data))
need("no_old_native_or_key_actions",all(run[k]==0 for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes")) and run["canonical_activation"] is False)
need("no_later_stage_logs",all(NATIVE+"/evidence/"+NAME+"."+suffix+".log" not in data for suffix in ("official_replay","imported_audit")))
cmd=stage["command"]
need("recorded_compile_command",cmd[1:6]==["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"] and cmd[6]=="-o" and cmd[-1]==MODULE.replace(".","/")+".lean")
log=data[LOG_PATH].decode()
need("four_identical_localized_diagnostics",log.count(":418:34: error: tactic 'simp' failed, nested error:")==4 and log.count("maximum recursion depth has been reached")==4)
need("error_recovery_sorry_rejected","sorryAx" in log and run["targets"]==[])
selected=pins["targets"][0]
need("selected_original_source_exact",data[SRC_PATH]==(BOOT/selected["source_file"]).read_bytes() and simple(data[SRC_PATH])=={"bytes":selected["source_bytes"],"sha256":selected["source_sha256"]})
need("selected_original_audit_exact",data[AUD_PATH]==(BOOT/selected["audit_file"]).read_bytes() and simple(data[AUD_PATH])=={"bytes":selected["audit_bytes"],"sha256":selected["audit_sha256"]})
src=data[SRC_PATH].decode();aud=data[AUD_PATH].decode()
endpoint=selected["endpoints"][0];short=endpoint.split(".")[-1]
literal=review["literal_full_type"]
need("reviewed_public_literal_source",("theorem "+short+literal+" := by") in src)
need("reviewed_public_literal_audit",("example"+literal+" := by") in aud)
need("actual_source_error_line",src.splitlines()[417].strip()=="rcases hbc with rfl | rfl <;> simp_all")
need("actual_source_recdepth1024","set_option maxRecDepth 1024" in src and "set_option maxRecDepth 100000" not in src)

accepted_raw=(BOOT/"accepted_imports.json").read_bytes();accepted=json.loads(accepted_raw)
intake=json.loads(data[NATIVE+"/evidence/imports/intake.json"])
need("intake_manifest_and_zero_native",intake["status"]=="passed" and intake["manifest_sha256"]==pin(accepted_raw)["sha256"] and intake["native_commands_run"]==0 and intake["context_conflicts"]==[])
need("original_manifest_copy_exact",data[NATIVE+"/evidence/imports/accepted_imports.json"]==accepted_raw)
need("intake_hash_matches_run",pin(data[NATIVE+"/evidence/imports/intake.json"])["sha256"]==run["intake_sha256"])
a_rows={x["module"]:x for x in accepted["imports"]};i_rows={x["module"]:x for x in intake["modules"]}
need("42_unique_original_inputs",len(a_rows)==len(i_rows)==len(accepted["imports"])==len(intake["modules"])==42 and set(a_rows)==set(i_rows))
need("original_group_counts", [run[k] for k in ("original35_count","accepted91_count","accepted_prior_ten_count","accepted_boundary_count","accepted_eight_count")]==[35,3,2,1,1])
snapshot={m.replace(".","/")+".olean":r["object"]["sha256"] for m,r in a_rows.items()}
need("all42_object_snapshot_links",run["accepted_import_snapshot"]==intake["object_snapshot"]==snapshot and set(run["accepted_import_links"])==set(snapshot))
input_rows=[]
for m,a in a_rows.items():
    i=i_rows[m];rel=m.replace(".","/")
    need("intake_exact_provenance:"+m,i["imports"]==a["imports"] and i["original_acceptance"]==a["original_acceptance"] and i["source_provider"]==a["source"] and i["object_provider"]==a["object"])
    need("intake_source_identity:"+m,i["source_sha256"]==a["source"]["sha256"] and i["source_bytes"]==a["source"]["bytes"])
    need("intake_object_identity:"+m,i["object_sha256"]==a["object"]["sha256"] and i["object_bytes"]==a["object"]["bytes"])
    raw=data[NATIVE+"/evidence/imports/"+rel+".lean"]
    need("archived_original_source_bytes:"+m,simple(raw)=={"bytes":i["source_bytes"],"sha256":i["source_sha256"]} and imports(raw)==a["imports"])
    link=run["accepted_import_links"][rel+".olean"]
    need("original_object_link:"+m,link=={"target":i["object_path"],"object_sha256":i["object_sha256"]})
    input_rows.append({"module":m,"source":simple(raw),"object":{"bytes":i["object_bytes"],"sha256":i["object_sha256"]},"original_source_mode":a["source"].get("original_mode"),"original_object_mode":a["object"].get("original_mode"),"object_link":link,"original_acceptance":a["original_acceptance"],"after_compile_status":"passed","verification_basis":"Exact archived source bytes; original intake object hash/length and original postcompile whole-root/link/mode verification. Old object bytes were intentionally not exported."})
for r in intake["receipts"]:
    n=NATIVE+"/evidence/imports/original-receipts/"+PurePosixPath(r["path"]).name
    need("original_acceptance_receipt:"+n,simple(data[n])=={"bytes":r["bytes"],"sha256":r["sha256"]})
graph={m:a["imports"] for m,a in a_rows.items()}
graph[MODULE]=imports(data[SRC_PATH])
need("exact_actual_source_graph",run["source_graph"]==graph and selected["source_imports"]==graph[MODULE])
need("graph_closed",all(x=="Std" or x in graph for xs in graph.values() for x in xs))
need("all_original_nodes_reachable",set(a_rows).issubset(set(run["source_graph"])))
need("authority_unchanged",run["original_acceptance_authority"]==accepted["authority"])
need("original_unknown_fields_preserved",run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)
for label,post in [("stage",stage["postcheck"]),("latest",run["latest_postcheck"])]:
    need(label+"_full42_preservation",post["status"]=="passed" and post["accepted_import_count"]==post["actual_link_count"]==42 and post["new_object_hashes"]=={} and post["failures"]==post["mode_failures"]==[] and post["restored_objects"]=={"status":"passed","count":42})
need("failure_links_preserved",run["failure_postcheck"]=={"status":"passed","accepted_import_count":42,"actual_link_count":42,"new_object_hashes":{},"failures":[]})
need("failure_modes_preserved",run["failure_import_modes"]=={"status":"passed"})

runtime_raw=data["runtime-evidence/runtime_manifest.json"];runtime=json.loads(runtime_raw)
need("runtime_full_manifest_bytes",runtime_raw==(BOOT/"runtime_manifest.json").read_bytes() and pin(runtime_raw)["sha256"]==pins["runtime"]["inventory"]["sha256"])
expected={r["path"]:r for r in runtime["files"]}
counts=dict(collections.Counter(r["type"] for r in runtime["files"]))
need("runtime_exact_original_record_counts",len(expected)==len(runtime["files"])==5145 and counts=={"file":4672,"directory":461,"symlink":12})
need("runtime_symlink_modes_not_invented",all("mode" not in r for r in runtime["files"] if r["type"]=="symlink"))
need("runtime_identity_exact",run["runtime"]==pins["runtime"] and runtime["lean_sha256"]==pins["runtime"]["compiler_sha256"] and runtime["checker_sha256"]==pins["runtime"]["checker_binary_sha256"])
canon=json.dumps(expected,sort_keys=True,separators=(",",":")).encode()
digest=hashlib.sha256(canon).hexdigest()
for label,post in [("before_native",run["runtime_inventory_before_native"]),("stage",stage["postcheck"]["runtime"]),("latest",run["latest_postcheck"]["runtime"]),("failure",run["failure_runtime_postcheck"])]:
    need("runtime_postcheck:"+label,post["status"]=="passed" and post["declared_records"]==5145 and post["actual_entries"]==5151 and post["declared_regular_files"]==4672 and post["expected_records_sha256"]==post["actual_records_sha256"]==digest and post["missing"]==post["extra"]==post["changed"]==[] and len(post["hydrator_parent_directories"])==6 and all(r["mode"]==493 and r["type"]=="directory" for r in post["hydrator_parent_directories"].values()))
hydration=json.loads(data["r64-eight17-runtime-hydration.json"])
need("runtime_hydration_identity",hydration["status"]=="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH" and hydration["manifest_sha256"]==pin(runtime_raw)["sha256"] and hydration["records_verified"]==5145 and hydration["regular_files_verified"]==4672 and hydration["native_processes_launched"]==hydration["runtime_builds"]==0)
bootstrap=json.loads(data["r64-eight17-bootstrap.log"])
need("bootstrap_check_passed_before_native",bootstrap=={"status":"preflight_passed","scope":pins["new_scope"],"native_processes_started":0})
need("controller_logged_same_stage",json.loads(data["r64-eight17-native-controller.log"].decode().splitlines()[0])==stage)

frames=[]
for line in job_raw.decode().splitlines():
    pos=line.find("P196_EVIDENCE_JSON ")
    if pos<0:continue
    tail=line[pos+len("P196_EVIDENCE_JSON "):]
    try:rec=json.loads(tail)
    except ValueError:continue
    frames.append(rec)
by_kind=collections.Counter(r.get("kind") for r in frames)
need("projection_frame_count",dict(by_kind)=={"file":6,"chunk":16,"complete":1})
complete=next(r for r in frames if r["kind"]=="complete")
file_rows={r["path"]:r for r in frames if r["kind"]=="file"}
need("projection_complete_truthful",complete["transport_complete"] is True and complete["all_expected_members_present"] is False and complete["native_acceptance_claimed"] is False and complete["original_inner_archive"]==simple(inner) and complete["recorded_job_status"]=="failure")
need("projection_index_exact",complete["files"]==[{k:v for k,v in r.items() if k!="kind"} for r in frames if r["kind"]=="file"])
chunk_rows=[]
for n,f in file_rows.items():
    cs=[c for c in frames if c["kind"]=="chunk" and c["path"]==n]
    need("projection_chunks:"+n,len(cs)==f["chunks"] and [c["index"] for c in cs]==list(range(f["chunks"])))
    parts=[]
    for c in cs:
        raw=base64.b64decode(c["base64"],validate=True)
        need("projection_chunk_identity:"+n+":"+str(c["index"]),len(raw)<=24576 and simple(raw)=={"bytes":c["bytes"],"sha256":c["sha256"]} and c["offset"]==24576*c["index"])
        parts.append(raw)
        chunk_rows.append({k:v for k,v in c.items() if k!="base64"})
    raw=b"".join(parts);info=z.getinfo(n)
    need("projection_full_archive_equality:"+n,raw==data[n] and simple(raw)=={"bytes":f["bytes"],"sha256":f["sha256"]} and f["crc32"]==format(info.CRC,"08x") and f["original_zip_mode"]==stat.S_IMODE(info.external_attr>>16))
missing=[NATIVE+"/evidence/"+NAME+".imported_audit.log",NATIVE+"/evidence/"+NAME+".official_replay.log",OBJ_PATH]
need("projection_exact_missing_objects_stages",complete["missing_files"]==[{"path":n,"reason":"absent_from_preserved_original"} for n in missing] and set(complete["expected_paths"])==set(file_rows)|set(missing))
need("projection_no_additional_execution_or_acquisition",all(complete[k]==0 for k in ("native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests")))

selected_originals=[
 EXPORT_PATH,RUN_PATH,LOG_PATH,SRC_PATH,AUD_PATH,NATIVE+"/evidence/imports/intake.json",
 NATIVE+"/evidence/imports/accepted_imports.json","r64-eight17-bootstrap.log",
 "r64-eight17-native-controller.log","r64-eight17-runtime-bootstrap-status.json",
 "r64-eight17-runtime-hydration.json","r64-eight17-runtime-hydration.log",
 "r64-eight17-runtime-parent.log","r64-eight17-runtime-download.log",
 "runtime-evidence/runtime_manifest.json","runtime-evidence/export_receipt.json","runtime-evidence/job_outcomes.json"
]
for n in selected_originals: emit("original/"+n,data[n])
emit("ORIGINAL_JOB.log",job_raw);emit("ORIGINAL_METADATA.json",meta_raw);emit("LIBRARY_RECEIPT.json",lib_raw)
emit("MATERIALIZED_METADATA.json",mat_raw)
emit("ACTUAL_BOOTSTRAP_TREE.json",tree_raw)
emit("DATA_ONLY_VERIFY.py",Path(__file__).read_bytes())
dump(OUT/"ARCHIVE_CHECKS.json",{"schema":1,"outer":pin(outer),"inner":pin(inner),"outer_member":"r64-eight17-native-evidence.zip","inner_member_count":946,"manifest_member_count":945,"omitted_regular_files":[],"all_crc_and_sha_checks_pass":True,"members":archive_rows})
dump(OUT/"BOOTSTRAP_BINDINGS.json",{"schema":1,"head":PARENT,"packet_root":PACKET_ROOT,"actual_packet_tree":tree["sha"],"body_count":858,"all_bytes_modes_blob_identities_match":True,"no_omissions":True,"rows":bootstrap_rows})
dump(OUT/"PROJECTION_CHECKS.json",{"schema":1,"original_job_log":pin(job_raw),"frame_counts":dict(by_kind),"all_six_original_files_match_sealed_archive":True,"complete":complete,"chunks":chunk_rows})
dump(OUT/"INPUT_AND_RUNTIME_CHECKS.json",{"schema":1,"accepted_inputs":42,"source_graph":graph,"project_edges":sum(x.startswith("P196.") for xs in graph.values() for x in xs),"std_edges":sum(x=="Std" for xs in graph.values() for x in xs),"original_inputs":input_rows,"runtime_manifest":pin(runtime_raw),"runtime_counts":counts,"runtime_expected_records_sha256":digest,"original_runtime_symlink_modes":"UNKNOWN: none of the 12 original symlink records contains a mode field.","old_object_bytes_reacquired_or_reexecuted":False,"preservation_basis":"The authenticated original run contains passing before/after whole-root/link/mode/runtime verification; this data-only review verifies those records and all exported source bytes, not a second physical restoration."})
dump(OUT/"CUSTODY.json",{"schema":1,"original_run":51880217774,"original_job":160397577104,"attempt":1,"head":PARENT,"original_acquisition_owner":"root","original_job_log_acquisitions":1,"original_artifact_acquisitions":1,"reviewer_acquisitions":0,"artifact":art[0],"library":lib,"verified_local_xattrs":xattrs,"outer":pin(outer),"inner":pin(inner),"job_log":pin(job_raw),"zip_file_modes":"All archived members carry their exact original ZIP mode; evidence publication uses Git mode100644. Source/object original modes and unknown/null states are preserved separately.","excluded_private_transfer_file_read_or_published":False,"original_custody_preserved":True})
dump(OUT/"OUTCOME.json",{"schema":1,"status":"FAILED_ORIGINAL_CUSTODY_VERIFIED","original_run":51880217774,"original_job":160397577104,"attempt":1,"head":PARENT,"scope":pins["new_scope"],"native_task_snapshot":claim,"source":pin(data[SRC_PATH]),"audit":pin(data[AUD_PATH]),"endpoint":endpoint,"full_literal_type":literal,"stages":run["stages"],"native_processes_started":1,"compile_returncode":1,"compile_seconds":5.179838384,"compile_log":pin(data[LOG_PATH]),"diagnostics":{"count":4,"line":418,"column":34,"private_theorem":"grand_ninth_from_nine","tactic":"simp_all","error":"maximum recursion depth has been reached"},"recovered_axioms":["propext","sorryAx","Classical.choice","Quot.sound"],"recovered_axioms_accepted":False,"new_object":None,"accepted_targets":[],"official_replay_started":False,"imported_audit_started":False,"accepted_input_count":42,"accepted_inputs_and_runtime_preserved":True,"runtime_entries":5151,"old_source_compilations":0,"old_replays":0,"canonical_key_updates":0,"new_acceptance":False,"P196_status":"UNDECIDED","review_role":"Independent data-only examination of the root-acquired original. The current controls were independently reviewed by root at6f974f2879e1921e1d14c49aaf4160c8661551df; prior related source/control work by this reviewer is not renewed or converted into native acceptance here.","limitations":["No archived Python, Lean, checker, controller or helper was invoked.","Old import object/runtime binaries were deliberately omitted by the exporter; original before/after verification receipts are authenticated and compared, not physically rerun.","The four actual diagnostics locate the failed tactic; no unrun repair efficacy is claimed."]})
dump(OUT/"VERIFICATION.json",{"schema":1,"status":"PASS_DATA_CUSTODY_FAILED_ORIGINAL","check_count":len(checks),"failed":[],"checks":checks,"execution":{"data_verifier":1,"Lean":0,"checker":0,"controller":0,"helper":0,"model":0,"provider":0,"artifact_download":0,"ref_mutations":0}})
manifest=[]
for f in sorted(OUT.rglob("*")):
    if f.is_file() and f.name!="PUBLICATION_MANIFEST.json":
        manifest.append({"path":f.relative_to(OUT).as_posix(),**pin(f.read_bytes()),"mode":"100644"})
dump(OUT/"PUBLICATION_MANIFEST.json",{"schema":1,"parent":PARENT,"root":EVIDENCE_ROOT,"files":manifest,"all_source_run_log_bytes_original":True})
summary={"status":"PASS_DATA_CUSTODY_FAILED_ORIGINAL","check_count":len(checks),"files":len(manifest)+1,"root":EVIDENCE_ROOT,"local":str(OUT),"original_nonbootstrap_files_preserved":len(selected_originals),"archive_members":946,"manifest_members":945,"bootstrap_bodies":858,"projection_files":6,"projection_chunks":16,"new_acceptance":False}
dump(BASE/"LOCAL_SUMMARY.json",summary)
print(json.dumps(summary))
