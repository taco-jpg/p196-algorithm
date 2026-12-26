#!/usr/bin/env python3
"""Independent stdlib-only verification of one already acquired native artifact.
This program never imports, executes, or invokes any archived program.
"""
import base64
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import traceback
import zipfile
import zlib

HERE = Path(__file__).resolve().parent
AUTH = HERE / "authority"
OUT = HERE / "publication"
ORIGINAL = Path("/workspace/scratch/f86b97150128/recovery_v132/eight17")
ARCHIVE = ORIGINAL / "P196_Eight17_Explicit_Carry_Original_51889756992.zip"
JOB = ORIGINAL / "ORIGINAL_JOB.log"
BOOT = "r64-eight17-bootstrap/"
NATIVE = "r64-eight17-native/"
MANIFEST = "r64-eight17-native-export-manifest.json"
MODULE = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen"
NAME = MODULE.rsplit(".", 1)[1]
ENDPOINT = MODULE + ".actual196_0001000_ten_eight_four_nine_seventeen"
SOURCE = NATIVE + "lean/" + MODULE.replace(".", "/") + ".lean"
AUDIT = NATIVE + "lean/Audits/" + NAME + ".lean"
OBJECT = NATIVE + "objects/" + MODULE.replace(".", "/") + ".olean"
HEAD = "4b9d9916e70f2fb30631dff2c3be52fe20f84852"
CHECKS = []
OBSERVATIONS = []

def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def check(name, value, details=None):
    row = {"name": name, "passed": bool(value)}
    if details is not None:
        row["details"] = details
    CHECKS.append(row)
    return bool(value)

def emit(path, value):
    target = OUT / path
    target.parent.mkdir(parents=True, exist_ok=True)
    data = value if isinstance(value, bytes) else (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()
    tmp = target.with_name(target.name + ".tmp")
    tmp.write_bytes(data)
    os.replace(tmp, target)
    return pin(data)

def json_at(name):
    return json.loads((AUTH / name).read_bytes())

def imports(body):
    return [part for text in re.findall(r"^import[ \t]+([^\r\n]+)", body.decode(), re.M)
            for part in text.split("--", 1)[0].split()]

def safe_name(name):
    p = PurePosixPath(name)
    return (bool(name) and "\x00" not in name and "\\" not in name and
            not p.is_absolute() and name == p.as_posix() and
            all(part not in ("", ".", "..") for part in p.parts) and
            "TRANSFER_PRIVATE.json" not in p.parts)

def read_zip(raw, label, expected_count, byte_bound):
    z = zipfile.ZipFile(io.BytesIO(raw))
    infos = z.infolist()
    names = [x.filename for x in infos]
    check(label + ".member_count", len(infos) == expected_count, len(infos))
    check(label + ".unique_names", len(names) == len(set(names)))
    check(label + ".uncompressed_bound", sum(x.file_size for x in infos) <= byte_bound)
    check(label + ".no_comment", z.comment == b"")
    data, rows = {}, []
    for entry in infos:
        if not safe_name(entry.filename):
            raise RuntimeError("Unsafe or private archive member name; no member content read: " + entry.filename)
        mode = entry.external_attr >> 16
        check(label + "." + entry.filename + ".regular", not entry.is_dir() and stat.S_IFMT(mode) in (0, stat.S_IFREG))
        check(label + "." + entry.filename + ".not_encrypted", not entry.flag_bits & 1)
        check(label + "." + entry.filename + ".compression", entry.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED))
        body = z.read(entry)
        check(label + "." + entry.filename + ".size", len(body) == entry.file_size)
        check(label + "." + entry.filename + ".crc", zlib.crc32(body) & 0xffffffff == entry.CRC)
        data[entry.filename] = body
        rows.append({"path": entry.filename, **pin(body), "zip_mode": stat.S_IMODE(mode),
                     "zip_file_type": stat.S_IFMT(mode), "crc32": format(entry.CRC, "08x"),
                     "compressed_bytes": entry.compress_size, "compression": entry.compress_type})
    z.close()
    return data, rows

def main():
    OUT.mkdir(parents=True, exist_ok=True)
    outer = ARCHIVE.read_bytes()
    job = JOB.read_bytes()
    check("outer.exact_pin", pin(outer)["bytes"] == 10548079 and pin(outer)["sha256"] == "494c4fee2b461bee6d2238365e0265d1cc454ca9db559d44b70773e1d9e08f25")
    check("job.exact_pin", pin(job)["bytes"] == 3741281 and pin(job)["sha256"] == "c9c83f218aef9a1a9029221812967c5494b423814ee4c03e0f3e2dc29e7871cd")
    outer_data, outer_rows = read_zip(outer, "outer", 1, 12000000)
    check("outer.sole_member", set(outer_data) == {"r64-eight17-native-evidence.zip"})
    inner = outer_data["r64-eight17-native-evidence.zip"]
    check("inner.exact_pin", len(inner) == 10787046 and pin(inner)["sha256"] == "d9c7e8d0a465fc22ccd572a951c209a9c6fc5e3200bcc320d0733182bcf56f94")
    data, archive_rows = read_zip(inner, "inner", 1112, 64000000)
    rows_by_name = {x["path"]: x for x in archive_rows}
    manifest = json.loads(data[MANIFEST])
    check("manifest.schema", manifest["schema"] == "p196-r64-eight17-evidence-export-v1")
    check("manifest.success", manifest["job_status"] == "success")
    check("manifest.1111_payloads", len(manifest["members"]) == 1111)
    check("manifest.exact_complete_set", set(manifest["members"]) == set(data) - {MANIFEST})
    check("manifest.no_omissions", manifest["omitted_regular_files"] == [])
    check("manifest.no_old_roots_or_cache_or_runtime_archive", manifest["old_import_roots_exported"] is False and manifest["provider_cache_exported"] is False and manifest["runtime_binary_archive_exported"] is False)
    check("manifest.sole_new_object", manifest["allowed_new_objects"] == [OBJECT])
    for name, rec in manifest["members"].items():
        got = pin(data[name])
        check("manifest." + name, rec == {"bytes": got["bytes"], "sha256": got["sha256"]})
    boot_tree = json_at("NATIVE_BOOTSTRAP_TREE.json")
    expected_boot = {x["path"]: x for x in boot_tree["tree"] if x["type"] == "blob"}
    actual_boot = {name[len(BOOT):]: body for name, body in data.items() if name.startswith(BOOT)}
    check("bootstrap.remote_tree", boot_tree["sha"] == "629aa2821a3d15ab9e4ea80b7913da71f9ecea55" and boot_tree["truncated"] is False)
    check("bootstrap.exact1021_set", len(actual_boot) == len(expected_boot) == 1021 and set(actual_boot) == set(expected_boot))
    boot_bindings = []
    for name, body in actual_boot.items():
        want = expected_boot[name]
        got = pin(body)
        mode = rows_by_name[BOOT + name]["zip_mode"]
        git_mode = "100755" if mode & 0o111 else "100644"
        check("bootstrap." + name + ".blob", got["git_blob_sha1"] == want["sha"])
        check("bootstrap." + name + ".size", got["bytes"] == want["size"])
        check("bootstrap." + name + ".mode", git_mode == want["mode"] and mode in (0o644, 0o755))
        boot_bindings.append({"path": name, **got, "zip_mode": mode, "git_mode": git_mode, "expected_git_blob": want["sha"]})
    pins = json.loads(actual_boot["gate_pins.json"])
    check("pins.enabled", pins["enabled"] is True)
    check("pins.exact1020_set", len(pins["files"]) == 1020 and set(pins["files"]) == set(actual_boot) - {"gate_pins.json"})
    for name, digest in pins["files"].items():
        check("pin." + name, pin(actual_boot[name])["sha256"] == digest)
    check("active_workflow.exact", actual_boot["WORKFLOW.yml"] == (AUTH / "ACTIVE_WORKFLOW.yml").read_bytes())
    claim = json.loads(actual_boot["ACTUAL_NATIVE_CLAIM.json"])["task"]
    check("claim.original_fence4", claim == {"taskId":"p196-r64-eight17-native-42-1-1","agentNumber":64,"owner":"bowen","fence":4,"expiresAt":1798252493380,"status":"active","resultEventId":None,"updatedAt":1798251593380})
    check("claim.pins_fence4", pins["native_task_fence"] == 4)
    control = json.loads(actual_boot["INDEPENDENT_CONTROL_REVIEW.json"])
    check("control.genuine_status", control["schema"] == 1 and control["status"] == "PASS_EIGHT17_42_SOURCE_CONTROL_REVIEW_INACTIVE")
    check("control.descriptor", set(pins["control_review"]) == {"file", "sha256"} and pins["control_review"]["sha256"] == pin(actual_boot[pins["control_review"]["file"]])["sha256"])
    check("control.exact1019_map", control["approved_immutable_input_sha256"] == {k:v for k,v in pins["files"].items() if k != pins["control_review"]["file"]})
    for name, digest in control["approved_code_sha256"].items():
        check("control.code." + name, pin(actual_boot[name])["sha256"] == digest)
    scope = {"accepted_inputs":42,"new_modules":1,"new_endpoints":1,"native_stages":3}
    limits = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
    check("scope.exact", pins["new_scope"] == control["approved_scope"] == scope)
    check("limits.exact", pins["limits"] == control["approved_limits"] == limits)
    source_review = json_at("GENUINE_SOURCE_REVIEW.json")
    target = pins["targets"][0]
    check("target.exact_single_module", len(pins["targets"]) == 1 and target["module"] == MODULE and target["endpoints"] == [ENDPOINT])
    source, audit, obj = data[SOURCE], data[AUDIT], data[OBJECT]
    check("source.exact_three_boundaries", source == actual_boot[target["source_file"]] == (AUTH / "EXPECTED_SOURCE.lean.txt").read_bytes())
    check("audit.exact_three_boundaries", audit == actual_boot[target["audit_file"]] == (AUTH / "EXPECTED_AUDIT.lean.txt").read_bytes())
    check("source.review_pin", source_review["status"] == "PASS_UNCOMPILED" and source_review["source"]["sha256"] == pin(source)["sha256"] and source_review["audit"]["sha256"] == pin(audit)["sha256"])
    review_spec = pins["source_authorities"][MODULE]
    check("source.genuine_review_body", actual_boot[review_spec["file"]] == (AUTH / "GENUINE_SOURCE_REVIEW.json").read_bytes())
    check("source.genuine_review_authority", review_spec["review_commit"] == "99c3ab709f3f18bc4f643c3596e825ab94647845" and review_spec["candidate_commit"] == source_review["candidate"]["commit"] == pins["current_source_commit"])
    check("source.original17_14", source_review["original_binders"] == 17 and source_review["original_premises"] == 14)
    check("source.exact_audit_text", source_review["full_audit_text"].encode() == audit)
    check("source.literal_type", source_review["full_type"] in source.decode() and source_review["full_literal_type"] in audit.decode())
    check("source.no_holes", not re.search(r"\b(sorry|admit|native_decide|unsafe)\b", source.decode()))
    check("target.source_pin", pin(source)["sha256"] == target["source_sha256"] and len(source) == target["source_bytes"] == 30283)
    check("target.audit_pin", pin(audit)["sha256"] == target["audit_sha256"] and len(audit) == target["audit_bytes"] == 1775)
    accepted_raw = actual_boot["accepted_imports.json"]
    accepted = json.loads(accepted_raw)
    check("accepted42.exact_original_manifest", accepted_raw == (AUTH / "ACCEPTED42.json").read_bytes() == data[NATIVE + "evidence/imports/accepted_imports.json"])
    check("accepted42.closure_descriptor", pins["closure"]["sha256"] == pin(accepted_raw)["sha256"] and pins["closure"]["expected_import_count"] == 42)
    intake_raw = data[NATIVE + "evidence/imports/intake.json"]
    intake = json.loads(intake_raw)
    run_raw = data[NATIVE + "evidence/run.json"]
    run = json.loads(run_raw)
    check("run.schema_head_scope", run["schema"] == "p196-r64-eight17-native-v1-receipt" and run["source_commit"] == HEAD and run["scope"] == scope)
    check("run.status", run["status"] == "passed")
    check("run.pins", run["pins_sha256"] == pin(actual_boot["gate_pins.json"])["sha256"])
    check("run.intake", run["intake_sha256"] == pin(intake_raw)["sha256"])
    check("intake.status", intake["status"] == "passed" and intake["native_commands_run"] == 0 and intake["manifest_sha256"] == pin(accepted_raw)["sha256"])
    check("intake.count42", len(intake["modules"]) == len(accepted["imports"]) == 42)
    check("intake.conflicts", intake["context_conflicts"] == accepted["context_conflicts"])
    expected_objects = {}
    imports_root = "/home/runner/work/_temp/r64-eight17-native-imports/"
    object_root = "/home/runner/work/_temp/r64-eight17-native/objects"
    source_root = "/home/runner/work/_temp/r64-eight17-native/evidence/imports/"
    accepted_bindings = []
    for original in accepted["imports"]:
        module = original["module"]
        row = next(x for x in intake["modules"] if x["module"] == module)
        rel = module.replace(".", "/")
        source_member = NATIVE + "evidence/imports/" + rel + ".lean"
        check("accepted." + module + ".source_bytes", pin(data[source_member])["bytes"] == original["source"]["bytes"] == row["source_bytes"])
        check("accepted." + module + ".source_hash", pin(data[source_member])["sha256"] == original["source"]["sha256"] == row["source_sha256"])
        check("accepted." + module + ".source_provider", row["source_provider"] == original["source"])
        check("accepted." + module + ".object_provider", row["object_provider"] == original["object"])
        check("accepted." + module + ".acceptance_authority", row["original_acceptance"] == original["original_acceptance"])
        check("accepted." + module + ".object_identity", row["object_sha256"] == original["object"]["sha256"] and row["object_bytes"] == original["object"]["bytes"])
        check("accepted." + module + ".imports", row["imports"] == original["imports"] == imports(data[source_member]))
        check("accepted." + module + ".source_root", row["source_path"] == source_root + rel + ".lean")
        check("accepted." + module + ".object_root", row["object_path"] == imports_root + rel + ".olean")
        expected_objects[rel + ".olean"] = original["object"]["sha256"]
        check("accepted." + module + ".exact_link", run["accepted_import_links"][rel + ".olean"] == {"target":imports_root + rel + ".olean","object_sha256":original["object"]["sha256"]})
        accepted_bindings.append({"module":module,"original_source":original["source"],"original_object":original["object"],"original_acceptance":original["original_acceptance"],"intake":row,"source_archive_pin":pin(data[source_member]),"current_readonly_mode":292,"mode_basis":"Frozen controller binds source/object mode 0444 and all original stage postchecks report no mode failures; historical provider modes remain unchanged."})
    check("accepted.complete_snapshots", expected_objects == run["accepted_import_snapshot"] == intake["object_snapshot"])
    check("accepted.complete_links", set(run["accepted_import_links"]) == set(expected_objects))
    check("accepted.no_unexpected_target_alias", run["lean_path"] == object_root and run["project_lean_roots"] == [object_root])
    check("accepted.cohort_counts", [run[k] for k in ["original35_count","accepted91_count","accepted_prior_ten_count","accepted_boundary_count","accepted_eight_count"]] == [35,3,2,1,1])
    check("accepted.original_authority", run["original_acceptance_authority"] == accepted["authority"])
    for i, rec in enumerate(intake["receipts"]):
        path = rec["path"].replace("/home/runner/work/_temp/", "", 1)
        got = pin(data[path])
        check("original_receipt." + str(i), got["bytes"] == rec["bytes"] and got["sha256"] == rec["sha256"])
        check("original_receipt." + str(i) + ".provider_identity", rec["provider"]["bytes"] == rec["bytes"] and rec["provider"]["sha256"] == rec["sha256"])
    graph = {row["module"]: row["imports"] for row in accepted["imports"]}
    graph[MODULE] = imports(source)
    check("graph.exact43", run["source_graph"] == graph and len(graph) == 43)
    project_edges = [(m,n) for m, deps in graph.items() for n in deps if n != "Std"]
    std_edges = [(m,n) for m, deps in graph.items() for n in deps if n == "Std"]
    check("graph.edges79_5", len(project_edges) == 79 and len(std_edges) == 5)
    check("graph.closed", all(n in graph for _,n in project_edges))
    runtime_raw = actual_boot["runtime_manifest.json"]
    runtime = json.loads(runtime_raw)
    check("runtime.manifest_literal_copy", runtime_raw == data["runtime-evidence/runtime_manifest.json"])
    check("runtime.pin", pin(runtime_raw)["sha256"] == pins["runtime"]["inventory"]["sha256"] == "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9")
    original_runtime = {x["path"]:x for x in runtime["files"]}
    expected_fields = {"file":{"bytes","mode","path","sha256","source","type"},"directory":{"mode","path","source","type"},"symlink":{"path","source","source_target","target","type"}}
    type_counts = {kind:sum(x["type"]==kind for x in runtime["files"]) for kind in expected_fields}
    check("runtime.exact_counts", len(original_runtime) == len(runtime["files"]) == 5145 and type_counts == {"file":4672,"directory":461,"symlink":12})
    for path, row in original_runtime.items():
        check("runtime_record." + path, set(row) == expected_fields[row["type"]] and safe_name(path) and row["source"].startswith("/") and (row.get("mode") in (420,493) if row["type"] != "symlink" else "mode" not in row))
    runtime_digest = hashlib.sha256(json.dumps(original_runtime,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    check("runtime.canonical_record_digest", runtime_digest == "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229")
    check("runtime.current_identity", run["runtime"] == pins["runtime"])
    check("runtime.unknowns_preserved", run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None and run["original_unknown_runtime_fields_preserved"] is True)
    hydration = json.loads(data["r64-eight17-runtime-hydration.json"])
    bootstrap_status = json.loads(data["r64-eight17-runtime-bootstrap-status.json"])
    check("runtime.bootstrap_success", bootstrap_status["status"]=="passed" and all(bootstrap_status[k]==0 for k in ["parent_exit","download_exit","hydration_exit","native_processes_started"]))
    check("runtime.hydration_exact", hydration["status"]=="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH" and hydration["records_verified"]==5145 and hydration["regular_files_verified"]==4672 and hydration["manifest_sha256"]==pin(runtime_raw)["sha256"])
    check("runtime.hydration_no_proof", all(hydration[k]==0 for k in ["native_processes_launched","runtime_builds","p196_compilations","p196_replays","proof_acceptance_credit"]))
    expected_parent_names = {"runtime/checker","runtime/toolchain","runtime/system-libraries","runtime/system-libraries/usr","runtime/system-libraries/usr/lib","runtime/system-libraries/usr/lib/x86_64-linux-gnu"}
    def runtime_receipt(label, rec):
        check(label+".passed", rec["status"]=="passed")
        check(label+".counts", rec["declared_records"]==5145 and rec["actual_entries"]==5151 and rec["declared_regular_files"]==4672)
        check(label+".no_changes", rec["missing"]==rec["extra"]==rec["changed"]==[])
        check(label+".exact_hashes", rec["expected_records_sha256"]==rec["actual_records_sha256"]==runtime_digest)
        check(label+".manifest", rec["manifest_sha256"]==pin(runtime_raw)["sha256"])
        parents = rec["hydrator_parent_directories"]
        check(label+".six_parents", set(parents)==expected_parent_names and all(v=={"path":k,"type":"directory","mode":493} for k,v in parents.items()))
    runtime_receipt("runtime.before",run["runtime_inventory_before_native"])
    check("native.only3processes", run["native_processes_started"]==run["native_launch_attempts"]==3 and run["version_probes"]==0)
    check("native.old_proof_and_ledger_zero", run["old_source_compilations"]==run["old_replays"]==run["canonical_key_updates"]==0 and run["canonical_activation"] is False)
    check("native.stage_sequence", [x["stage"] for x in run["stages"]]==["compile","official_replay","imported_audit"])
    check("native.sole_target", len(run["targets"])==1 and run["targets"][0]["module"]==MODULE and run["targets"][0]["status"]=="passed")
    object_pin = pin(obj)
    check("native.raw_object_expected", object_pin["sha256"]=="a5ed353db17d07ffad963a758d4b343a448dd956afc371e21b8b977862a54b40")
    runtime_root = "/workspace/scratch/ffba608bf883/native_runtime/runtime/"
    flags = ["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]
    expected_commands = [
        [runtime_root+"toolchain/bin/lean",*flags,"-o",object_root+"/"+MODULE.replace(".","/")+".olean",MODULE.replace(".","/")+".lean"],
        [runtime_root+"checker/.lake/build/bin/lean4checker",MODULE],
        [runtime_root+"toolchain/bin/lean",*flags,"Audits/"+NAME+".lean"]]
    expected_obj_map = {MODULE.replace(".","/")+".olean":object_pin["sha256"]}
    for i, stage in enumerate(run["stages"]):
        label = "stage."+stage["stage"]
        check(label+".success", stage["returncode"]==0 and stage["status"]=="passed" and stage["module"]==MODULE)
        check(label+".command", stage["command"]==expected_commands[i] and stage["cwd"]=="/home/runner/work/_temp/r64-eight17-native/lean")
        check(label+".log", pin(data[NATIVE+"evidence/"+stage["log"]])["sha256"]==stage["log_sha256"])
        pc=stage["postcheck"]
        check(label+".preservation", pc["status"]=="passed" and pc["accepted_import_count"]==pc["actual_link_count"]==42 and pc["failures"]==pc["mode_failures"]==[] and pc["restored_objects"]=={"status":"passed","count":42})
        check(label+".same_object",pc["new_object_hashes"]==expected_obj_map)
        runtime_receipt(label+".runtime",pc["runtime"])
    latest=run["latest_postcheck"]
    check("final_postcheck",latest==run["stages"][-1]["postcheck"])
    target_receipt=run["targets"][0]
    check("target.receipt_identity",target_receipt["source_sha256"]==pin(source)["sha256"] and target_receipt["audit_sha256"]==pin(audit)["sha256"] and target_receipt["object_sha256"]==object_pin["sha256"])
    check("target.null_trace_key",target_receipt["trace_sha256"] is None and target_receipt["canonical_replay_key"] is None)
    allowed_axioms=["propext","Classical.choice","Quot.sound"]
    for kind in ["compile","imported_audit"]:
        text=data[NATIVE+"evidence/"+NAME+"."+kind+".log"].decode()
        matches=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text,re.S)
        check("axioms."+kind+".single",len(matches)==1 and matches[0][0]==ENDPOINT)
        check("axioms."+kind+".exact_allowed",len(matches)==1 and [x.strip() for x in matches[0][1].split(",")]==allowed_axioms)
        check("axioms."+kind+".no_recovery",not re.search(r"sorryAx|error:|warning:|INTERNAL PANIC|Stack overflow",text,re.I))
    check("axioms.receipt",target_receipt["endpoint_axioms"]=={ENDPOINT:allowed_axioms})
    check("native.replay_empty_original_log",data[NATIVE+"evidence/"+NAME+".official_replay.log"]==b"")
    check("native.no_unexpected_objects",sorted(n for n in data if n.startswith(NATIVE+"objects/"))==[OBJECT])
    check("native.no_unexpected_sources",sorted(n for n in data if n.startswith(NATIVE+"lean/"))==sorted([SOURCE,AUDIT]))
    provider_run=json_at("ACTUAL_RUN.json")
    provider_jobs=json_at("ACTUAL_JOBS.json")
    provider_metadata=json_at("ORIGINAL_METADATA.json")
    check("provider.original_run_identity",provider_run["id"]==51889756992 and provider_run["head_sha"]==HEAD and provider_run["run_attempt"]==1 and provider_run["status"]=="completed" and provider_run["conclusion"]=="success")
    jobs=[x for x in provider_jobs["jobs"] if x["id"]==160428173026]
    check("provider.original_job_identity",len(jobs)==1 and jobs[0]["run_id"]==51889756992 and jobs[0]["head_sha"]==HEAD and jobs[0]["status"]=="completed" and jobs[0]["conclusion"]=="success")
    artifact=provider_metadata["artifact_metadata"]["artifacts"][0]
    check("provider.original_artifact_identity",artifact["id"]==17889182571 and artifact["size_in_bytes"]==len(outer) and artifact["digest"]=="sha256:"+pin(outer)["sha256"] and artifact["workflow_run"]["head_sha"]==HEAD)
    check("provider.original_job_log_identity",provider_metadata["original_log"]["sha256"]==pin(job)["sha256"] and provider_metadata["original_log"]["bytes"]==len(job))
    records=[]
    for line in job.decode().splitlines():
        marker="P196_EVIDENCE_JSON "
        start=line.find(marker)
        if start>=0:
            tail=line[start+len(marker):]
            if tail.startswith("{"):
                records.append(json.loads(tail))
    file_records=[x for x in records if x.get("kind")=="file"]
    chunks=[x for x in records if x.get("kind")=="chunk"]
    completes=[x for x in records if x.get("kind")=="complete"]
    check("projection.exact_record_counts",len(file_records)==9 and len(chunks)==118 and len(completes)==1 and len(records)==128)
    check("projection.no_error",not any(x.get("kind")=="projection_error" for x in records))
    complete=completes[0]
    expected_projection={MANIFEST,"r64-eight17-bootstrap.log",SOURCE,AUDIT,OBJECT,NATIVE+"evidence/run.json",*[NATIVE+"evidence/"+NAME+"."+k+".log" for k in ["compile","official_replay","imported_audit"]]}
    check("projection.exact9paths",set(x["path"] for x in file_records)==expected_projection and len({x["path"] for x in file_records})==9)
    check("projection.complete_flags",complete["transport_complete"] is True and complete["all_expected_members_present"] is True and complete["missing_files"]==[] and set(complete["expected_paths"])==expected_projection)
    check("projection.inner_archive_identity",complete["original_inner_archive"]=={"bytes":len(inner),"sha256":pin(inner)["sha256"]})
    check("projection.no_native_or_network",complete["native_acceptance_claimed"] is False and all(complete[k]==0 for k in ["native_proof_processes","extractor_network_requests","hosted_same_artifact_downloads","original_provider_acquisition_requests"]))
    projection_rows=[]
    for f in file_records:
        name=f["path"]; pieces=sorted([c for c in chunks if c["path"]==name],key=lambda x:x["index"])
        check("projection."+name+".chunk_indices",[c["index"] for c in pieces]==list(range(f["chunks"])))
        recovered=[]
        for c in pieces:
            raw=base64.b64decode(c["base64"],validate=True)
            check("projection."+name+".chunk."+str(c["index"]),len(raw)==c["bytes"] and pin(raw)["sha256"]==c["sha256"] and c["offset"]==c["index"]*24576 and len(raw)<=24576)
            recovered.append(raw)
        raw=b"".join(recovered)
        check("projection."+name+".complete_bytes",raw==data[name])
        check("projection."+name+".identity",f["bytes"]==len(raw) and f["sha256"]==pin(raw)["sha256"])
        check("projection."+name+".zip_metadata",f["crc32"]==rows_by_name[name]["crc32"] and f["original_zip_mode"]==rows_by_name[name]["zip_mode"])
        projection_rows.append({"path":name,**pin(raw),"chunks":len(pieces),"crc32":f["crc32"],"original_zip_mode":f["original_zip_mode"],"exact_archive_equality":True})
    check("projection.complete_index",complete["files"]==[{k:v for k,v in f.items() if k!="kind"} for f in file_records])
    check("projection.total_bound",sum(x["bytes"] for x in projection_rows)==2736667 and sum(x["bytes"] for x in projection_rows)<=16*1024*1024)
    prior_console=json_at("CONSOLE_VERIFICATION.json")
    check("console.prior_stage_rows_exact",prior_console["record_summary"]["stages"]==[{k:s[k] for k in ["stage","returncode","seconds","command","log_sha256"]} for s in run["stages"]])
    check("console.prior_targets_exact",prior_console["record_summary"]["targets"]==run["targets"])
    check("console.prior_pending_preserved",prior_console["full_zip_bytes_verified"] is False and prior_console["new_acceptance"] is None)
    console_tree=json_at("CONSOLE_GIT_TREE.json")
    console_blobs={x["path"]:x for x in console_tree["tree"] if x["type"]=="blob"}
    for name in expected_projection-{OBJECT}:
        want=console_blobs["console/"+name]
        check("console.original_git_projection."+name,pin(data[name])["git_blob_sha1"]==want["sha"] and len(data[name])==want["size"])
    check("console.original_raw_job_git",pin(job)["git_blob_sha1"]==console_blobs["ORIGINAL_JOB.log"]["sha"])
    failures=[x for x in CHECKS if not x["passed"]]
    emit("VERIFICATION.json",{"schema":1,"status":"PASS_COMPLETE_ORIGINAL_CUSTODY" if not failures else "FAILED","check_count":len(CHECKS),"passed":len(CHECKS)-len(failures),"failed":failures,"checks":CHECKS,"reviewer_execution":{"native":0,"model":0,"controller":0,"archived_helper":0,"provider_acquisitions":0,"ref_changes":0}})
    emit("ARCHIVE_BINDINGS.json",{"schema":1,"outer":pin(outer),"outer_members":outer_rows,"inner":pin(inner),"members":archive_rows,"manifest":pin(data[MANIFEST]),"payload_members":1111,"omissions":[],"all_member_CRC_SHA_size_checks_passed":not failures})
    emit("BOOTSTRAP_BINDINGS.json",{"schema":1,"head":HEAD,"packet_tree":boot_tree["sha"],"files":boot_bindings,"exact1021":True,"genuine_control_review":pin(actual_boot["INDEPENDENT_CONTROL_REVIEW.json"]),"historical_claim":claim,"current_task_fence_not_substituted":True})
    emit("ACCEPTED_INPUT_BINDINGS.json",{"schema":1,"original_accepted_count":42,"manifest":pin(accepted_raw),"intake":pin(intake_raw),"rows":accepted_bindings,"object_snapshot":expected_objects,"source_graph":graph,"root_qualification":"Old object binaries and runtime binaries are deliberately absent from this export. Their exact original identities, native restoration receipts, links, modes and complete post-stage preservation results are checked; no old artifact was acquired or old proof rerun."})
    emit("RUNTIME_BINDINGS.json",{"schema":1,"manifest":pin(runtime_raw),"record_count":5145,"actual_runtime_entries":5151,"type_counts":type_counts,"canonical_records_sha256":runtime_digest,"unknown_symlink_modes":[x for x in runtime["files"] if x["type"]=="symlink"],"before":run["runtime_inventory_before_native"],"after_stages":[{"stage":s["stage"],"runtime":s["postcheck"]["runtime"]} for s in run["stages"]],"hydration":hydration,"historical_unknown_fields":{"original_compiler_binary_sha256":None,"original_full_std_inventory":None},"no_runtime_or_helper_execution":True})
    emit("CONSOLE_ARCHIVE_EQUALITY.json",{"schema":1,"original_job":pin(job),"file_count":9,"chunk_count":118,"total_bytes":2736667,"rows":projection_rows,"complete":complete,"same_original_archive":True,"prior_console_commit":"a7c0d034d031a05571e1a704788f91b8ff26409a","no_new_projection_or_provider_request":True})
    if failures:
        print(json.dumps({"status":"FAILED","checks":len(CHECKS),"failed":failures}))
        return 1
    selected=[SOURCE,AUDIT,OBJECT,MANIFEST,NATIVE+"evidence/run.json",NATIVE+"evidence/imports/intake.json",NATIVE+"evidence/imports/accepted_imports.json","r64-eight17-bootstrap.log","r64-eight17-native-controller.log","r64-eight17-runtime-hydration.json","r64-eight17-runtime-bootstrap-status.json",*[NATIVE+"evidence/"+NAME+"."+k+".log" for k in ["compile","official_replay","imported_audit"]]]
    for name in selected: emit("original/"+name,data[name])
    emit("original/ORIGINAL_JOB.log",job)
    for name in ["ACTUAL_RUN.json","ACTUAL_JOBS.json","ORIGINAL_METADATA.json","CONSOLE_PROJECTION.json"]: emit("prior_console/"+name,(AUTH/name).read_bytes())
    emit("original_bootstrap/gate_pins.json",actual_boot["gate_pins.json"])
    emit("original_bootstrap/WORKFLOW.yml",actual_boot["WORKFLOW.yml"])
    emit("original_bootstrap/INDEPENDENT_CONTROL_REVIEW.json",actual_boot["INDEPENDENT_CONTROL_REVIEW.json"])
    emit("original_bootstrap/GENUINE_SOURCE_REVIEW.json",(AUTH/"GENUINE_SOURCE_REVIEW.json").read_bytes())
    emit("review/verify_original.py",Path(__file__).read_bytes())
    emit("review/AUTHORITY_MATERIALIZATION_OBSERVATION.json",(HERE/"AUTHORITY_MATERIALIZATION_OBSERVATION.json").read_bytes())
    summary={"schema":1,"status":"PASS_COMPLETE_ORIGINAL_NATIVE_CUSTODY","run_id":51889756992,"job_id":160428173026,"attempt":1,"head":HEAD,"source":pin(source),"audit":pin(audit),"object":pin(obj),"object_original_mode":rows_by_name[OBJECT]["zip_mode"],"endpoint":ENDPOINT,"original_binders":17,"original_premises":14,"literal_full_type":source_review["full_literal_type"],"native_stages":run["stages"],"targets":run["targets"],"scope":scope,"limits":limits,"archive":{"outer":pin(outer),"inner":pin(inner),"members":1112,"manifest_payload_members":1111,"bootstrap_files":1021,"omissions":0},"projection":{"files":9,"chunks":118,"bytes":2736667,"exact_same_archive":True},"runtime":{"declared_records":5145,"actual_entries":5151,"files":4672,"directories":461,"symlinks":12,"hydrator_parents":6,"unknown_symlink_modes_preserved":True},"original_task":{"taskId":claim["taskId"],"fence":4,"historical_snapshot":claim,"current_root_task_fence":5,"qualification":"Original valid launch used fence4. The historical issuance snapshot is preserved and is not a claim about the current lease; root owns the current fence5 and final ledger recording."},"collection":{"collector":"root64","original_artifact_id":17889182571,"original_log_requests_reported":1,"original_artifact_requests_reported":1,"reviewer_original_requests":0,"library":{"file_id":"libfile_08c410d0b290819191163e0a658b7736","version":0,"backing_file_id":"file_000000001f7491f5bf4adc7187a4c2a9","xattrs_status":"Root reported both xattrs verified; reviewer made no Library/provider call."},"earlier_console_metadata":"Preserved verbatim. Its zero artifact requests and pending custody describe the earlier offline capture, before root's later single acquisition."},"reviewer_role":{"reviewer":"/root/audit_existing","qualification":"The reviewer previously authored earlier inactive Eight17 controls and reviewed related sources, including the separate eleventh consumer. This data-only original-custody verification is separate from those roles. Current source approval99c3 and genuine control approvalf31 are reused unchanged; no old proof or runtime is reexecuted.","current_control_authority_parent":"f31bd285dd8237847547fda7a4855d58980683ea","current_source_review":"99c3ab709f3f18bc4f643c3596e825ab94647845"},"verification":{"checks":len(CHECKS),"passed":len(CHECKS),"failed":[]},"root_checked_acceptance_eligibility":True,"new_ledger_event":None,"P196_status":"UNDECIDED","reviewer_actions":{"Lean":0,"checker":0,"controller":0,"archived_helpers":0,"model":0,"provider":0,"ref_changes":0}}
    emit("OUTCOME.json",summary)
    files=[]
    for path in sorted(OUT.rglob("*")):
        if path.is_file():
            raw=path.read_bytes();files.append({"path":path.relative_to(OUT).as_posix(),**pin(raw),"mode":"100644"})
    (HERE/"PUBLICATION_INDEX.json").write_text(json.dumps({"schema":1,"files":files,"total_bytes":sum(x["bytes"] for x in files)},indent=2)+"\n")
    print(json.dumps({"status":summary["status"],"checks":len(CHECKS),"object":object_pin,"files":len(files),"publication_root":str(OUT)}))
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        OUT.mkdir(parents=True,exist_ok=True)
        emit("VERIFIER_EXCEPTION.json",{"schema":1,"status":"INCOMPLETE_VERIFICATION","error_type":type(exc).__name__,"error":str(exc),"traceback":traceback.format_exc(),"completed_check_count":len(CHECKS),"failed":[x for x in CHECKS if not x["passed"]],"no_native_or_archived_code_execution":True})
        raise
