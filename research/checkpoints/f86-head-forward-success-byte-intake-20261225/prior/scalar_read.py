#!/usr/bin/env python3
"""Read-only byte validation of one completed Scalar audit artifact. No native tools."""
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

MODULE = "P196.Direct196Nongrowth.K3NotNineScalarHeadRefinement"
ENDPOINT = "Direct196Nongrowth.K3NotNineHeadRefinement.scalar_head_cases"
OBJECT_REL = MODULE.replace(".", "/") + ".olean"
SOURCE_REL = MODULE.replace(".", "/") + ".lean"
OBJECT_SHA = "8762559a9ab0e1d98eeda03b7052043f2ec280a86bd7c2d46c572b2dadfc46e5"
SOURCE_SHA = "f3e4bfdda1f655c11ac794db5528fe3f875978418d63eab1295ab2154b2822d4"
AUDIT_SHA = "51a93f2c03ab718396d7e1a9e8914ac1a98ba56130d0386963313a5c1e2a233f"
RUN_SHA_OLD = "9f1c98f3efb54161ebf6b54bc984dd4da26a6281cfdcf0a8bd79fea55764fe8d"
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_ROWS_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
WORK = "r64-k3-scalar-audit-only/"
OLDWORK = "r64-k3-scalar-head-repair1/"
BOOT = "r64-k3-bootstrap/"
REST = WORK + "evidence/original-compiled-replayed/"
MAX_ARCHIVE_MEMBERS = 20000
MAX_MEMBER_BYTES = 16 * 1024 * 1024
MAX_UNCOMPRESSED_BYTES = 128 * 1024 * 1024
MAX_EMITTED_BYTES = 8 * 1024 * 1024
CHUNK_BYTES = 24576

def need(value, message):
    if not value:
        raise RuntimeError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def identity(data):
    return {"bytes":len(data), "sha256":digest(data)}

def unique_pairs(rows):
    out = {}
    for key, value in rows:
        need(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out

def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique_pairs)

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()

def safe_name(name):
    p = PurePosixPath(name)
    need(isinstance(name, str) and name and not p.is_absolute()
         and ".." not in p.parts and "\\" not in name
         and str(p) == name and "\x00" not in name, "Unsafe archive name")
    return name

def archive(data, expected, label):
    need(identity(data) == expected, label + ": outer identity mismatch")
    files, inventory = {}, []
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        infos = z.infolist()
        need(0 < len(infos) <= MAX_ARCHIVE_MEMBERS, label + ": member count")
        need(sum(i.file_size for i in infos) <= MAX_UNCOMPRESSED_BYTES,
             label + ": decompressed bound")
        for info in infos:
            name = safe_name(info.filename)
            mode = info.external_attr >> 16
            need(name not in files and not info.is_dir() and not (info.flag_bits & 1),
                 label + ": duplicate/directory/encrypted entry")
            need(stat.S_IFMT(mode) in (0, stat.S_IFREG), label + ": nonregular entry")
            need(0 <= info.file_size <= MAX_MEMBER_BYTES, label + ": member bound")
            raw = z.read(info)
            need(len(raw) == info.file_size, label + ": member size mismatch")
            files[name] = raw
            inventory.append({"path":name, **identity(raw), "mode":stat.S_IMODE(mode),
                              "zip_crc32":info.CRC, "crc_read_passed":True})
    return files, inventory

def exported(files, manifest_name, schema):
    need(manifest_name in files, "Missing export manifest")
    manifest = parse(files[manifest_name])
    need(manifest.get("schema") == schema and manifest.get("job_status") in ("success","failure"),
         "Unexpected export schema")
    need(set(manifest["members"]) == set(files) - {manifest_name},
         "Export manifest exact membership differs")
    for name, row in manifest["members"].items():
        need(row == identity(files[name]), "Export binding differs: " + name)
    return manifest

def runtime_guard(value, parent_modes=None):
    need(value.get("status") == "passed"
         and value.get("manifest_sha256") == RUNTIME_SHA
         and value.get("declared_records") == 5145
         and value.get("actual_entries") == 5151
         and value.get("declared_regular_files") == 4672, "Recorded runtime scope differs")
    need(value.get("expected_records_sha256") == value.get("actual_records_sha256") == RUNTIME_ROWS_SHA
         and value.get("missing") == value.get("extra") == value.get("changed") == [],
         "Recorded runtime identity did not pass")
    parents = value.get("hydrator_parent_directories")
    need(isinstance(parents, dict) and len(parents) == 6, "Runtime parent inventory missing")
    if parent_modes is not None:
        need(parents == parent_modes, "Recorded runtime parent modes changed")
    return parents

def object_guard(value):
    need(value.get("status") == "passed" and value.get("accepted_import_count") == 210
         and value.get("actual_link_count") == 210 and value.get("failures") == []
         and value.get("new_object_hashes") == {OBJECT_REL:OBJECT_SHA},
         "Recorded 210-input/selected-object guard differs")

def project(module):
    return module.startswith(("P196.", "P196Research13."))


def imports(source):
    clean, depth, i = [], 0, 0
    while i < len(source):
        pair = source[i:i+2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    clean.append("\n")
                i += 1
        elif pair == "/-":
            depth = 1
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            i = len(source) if end == -1 else end
        else:
            clean.append(source[i])
            i += 1
    result = []
    for line in "".join(clean).splitlines():
        line = line.strip()
        if not line or line == "prelude":
            continue
        match = re.match(r"^import\s+(.+)$", line)
        if match is None:
            break
        for name in match.group(1).split():
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name) is None:
                raise RuntimeError("Unsupported header import syntax")
            if not (project(name) or name in ("Init", "Std", "Lean")
                    or name.startswith(("Init.", "Std.", "Lean."))):
                raise RuntimeError("Unbound import namespace: " + name)
            result.append(name)
    return result


def parse_axioms(text, target):
    result = {}
    for name in target["endpoints"]:
        aliases = {name, target["audit_print_names"][name]}
        alternatives = "|".join(re.escape("'" + n + "'") for n in sorted(aliases))
        pattern = r"(?:" + alternatives + r") (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        hits = list(re.finditer(pattern, text))
        if len(hits) != 1:
            raise RuntimeError("Expected exactly one actual axiom report: " + name)
        axioms = [a.strip() for a in (hits[0].group(1) or "").split(",") if a.strip()]
        if set(axioms) - ALLOWED_AXIOMS:
            raise RuntimeError("Forbidden axioms: " + name + " " + repr(axioms))
        result[name] = axioms
    reports = re.findall(r"'[^']+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", text)
    if len(reports) != len(target["endpoints"]):
        raise RuntimeError("Unexpected/duplicate audit axiom report")
    return result


def source_name_from_receipt(path, work):
    parts = PurePosixPath(path).parts
    marker = work.rstrip("/")
    need(parts.count(marker) == 1, "Unexpected original source path")
    return safe_name("/".join(parts[parts.index(marker):]))

def check_sources(files, run, work):
    old_raw = files[work + "evidence/imports/intake.json"]
    add_raw = files[work + "evidence/additional-inputs/intake.json"]
    old, add = parse(old_raw), parse(add_raw)
    need(len(old["modules"]) == 207 and len(add["modules"]) == 3
         and old.get("native_commands_run") == add.get("native_commands_run") == 0,
         "Separate original207/additional3 intake scope differs")
    need(digest(old_raw) == run["intake_sha256"]
         and digest(add_raw) == run["additional_intake_sha256"], "Intake receipt binding differs")
    first, second = run["accepted_import_snapshot"], run["additional_import_snapshot"]
    need(len(first) == 207 and len(second) == 3 and not set(first) & set(second),
         "Separate object snapshot sets differ")
    merged = dict(first)
    merged.update(second)
    need(set(merged) == set(run["accepted_import_links"]), "210-input link set differs")
    rows, graph = [], {}
    for row in old["modules"] + add["modules"]:
        module = row["module"]
        rel = module.replace(".", "/") + ".olean"
        name = source_name_from_receipt(row["source_path"], work)
        data = files[name]
        need(module not in graph, "Duplicate input module")
        need(identity(data) == {"bytes":row["source_bytes"],"sha256":row["source_sha256"]},
             "Old source byte identity differs: " + module)
        need(merged[rel] == run["accepted_import_links"][rel]["object_sha256"]
             == row["object_sha256"], "Old object recorded identity differs: " + module)
        deps = [n for n in imports(data.decode()) if project(n)]
        need(deps == [n for n in row["imports"] if project(n)], "Old source imports differ")
        graph[module] = deps
        rows.append({"module":module,"source_member":name,**identity(data),
                     "object_sha256":row["object_sha256"],
                     "object_payload_independently_read":False,
                     "authority":"original207" if row in old["modules"] else "additional3"})
    need(len(graph) == 210, "Wrong old source count")
    return rows, graph

def emit_files(files):
    need(sum(len(raw) for raw in files.values()) <= MAX_EMITTED_BYTES, "Tagged output bound")
    index = []
    for name, raw in sorted(files.items()):
        safe_name(name)
        count = max(1, (len(raw) + CHUNK_BYTES - 1) // CHUNK_BYTES)
        rec = {"path":name, **identity(raw), "chunks":count}
        index.append(rec)
        print("P196_EVIDENCE_JSON " + json.dumps({"kind":"file", **rec}, separators=(",",":")), flush=True)
        for i in range(count):
            chunk = raw[i*CHUNK_BYTES:(i+1)*CHUNK_BYTES]
            print("P196_EVIDENCE_JSON " + json.dumps({
                "kind":"chunk","path":name,"index":i,"offset":i*CHUNK_BYTES,
                "bytes":len(chunk),"sha256":digest(chunk),
                "base64":base64.b64encode(chunk).decode("ascii")}, separators=(",",":")), flush=True)
    print("P196_EVIDENCE_JSON " + json.dumps({
        "kind":"complete","files":index,"native_proof_processes":0,
        "extractor_network_requests":0,"hosted_same_artifact_downloads":1,
        "original_provider_acquisition_requests":1}, separators=(",",":")), flush=True)

def main():
    need(len(sys.argv) == 6, "Usage: read.py PACKET ORIGINAL_ZIP PROVIDER_RUN_JSON PROVIDER_ARTIFACT_JSON OUTPUT")
    packet, zip_path, run_meta_path, artifact_meta_path, output = map(Path, sys.argv[1:])
    output.mkdir(parents=True, exist_ok=False)
    config = parse((packet / "INPUTS.json").read_bytes())
    need(config["enabled"] is True and config["new_native_proof_processes"] == 0,
         "Data-only intake is disabled or has wrong scope")
    expected_pins_raw = (packet / "EXPECTED_GATE_PINS.json").read_bytes()
    expected_original_raw = (packet / "EXPECTED_ORIGINAL_COMPILED_REPLAYED.json").read_bytes()
    need(digest(expected_pins_raw) == config["expected_gate_pins_sha256"]
         and digest(expected_original_raw) == config["expected_original_authority_sha256"],
         "Expected frozen authorities differ")
    pins, authority = parse(expected_pins_raw), parse(expected_original_raw)
    provider_run, provider_artifact = parse(run_meta_path.read_bytes()), parse(artifact_meta_path.read_bytes())
    need(provider_run["id"] == 51740044466 and provider_run["run_attempt"] == 1
         and provider_run["head_sha"] == config["original_bootstrap"]
         and provider_run["head_branch"] == config["original_branch"]
         and provider_run["status"] == "completed" and provider_run["conclusion"] == "success"
         and provider_run["event"] == "push", "Original provider run differs")
    need(provider_artifact["id"] == 17830422527
         and provider_artifact["name"] == "f86-k3-scalar-audit-only-51740044466-1"
         and provider_artifact["size_in_bytes"] == 10188075
         and provider_artifact["digest"] == "sha256:" + config["original_archive"]["sha256"]
         and provider_artifact["workflow_run"]["id"] == 51740044466
         and provider_artifact["workflow_run"]["head_sha"] == config["original_bootstrap"],
         "Original provider artifact differs")
    outer, outer_inventory = archive(zip_path.read_bytes(), config["original_archive"], "current outer")
    inner_name = config["original_inner_name"]
    need(set(outer) == {inner_name}, "Current outer exact single-member set differs")
    files, inventory = archive(outer[inner_name], config["original_inner"], "current inner")
    export_name = "r64-k3-scalar-audit-only-export-manifest.json"
    export = exported(files, export_name, "p196-r64-k3-scalar-audit-only-evidence-export-v1")
    need(export["job_status"] == "success"
         and export["planned_new_native_stages"] == 1
         and export["selected_module_compilations_planned"] == export["official_replays_planned"] == 0
         and export["new_canonical_replay_key"] is None
         and export["original_compiled_replayed_artifact_id"] == 17828407257
         and export["original_compiled_replayed_artifact_sha256"]
             == authority["providers"]["scalar_outer"]["sha256"], "Current export scope differs")
    for key in ("old_import_roots_exported","provider_cache_exported","runtime_binary_archive_exported"):
        need(export[key] is False, "Unexpected binary scope")
    need(files[BOOT + "gate_pins.json"] == expected_pins_raw, "Exact activated pins differ")
    for name, value in pins["files"].items():
        need(digest(files[BOOT + safe_name(name)]) == value, "Frozen bootstrap file differs: " + name)
    need(files[BOOT + "ORIGINAL_COMPILED_REPLAYED.json"] == expected_original_raw
         and files[REST + "ORIGINAL_COMPILED_REPLAYED.json"] == expected_original_raw,
         "Original authority bytes differ")
    need(pins["limits"] == LIMITS, "Original fixed resource limits changed")

    original_outer_data = files[REST + "ORIGINAL_ARTIFACT.zip"]
    p = authority["providers"]["scalar_outer"]
    oo, oo_inventory = archive(original_outer_data, {"bytes":p["bytes"],"sha256":p["sha256"]},
                               "preserved original compile/replay outer")
    ip = authority["providers"]["scalar_inner"]
    need(set(oo) == {ip["member"]}, "Original outer membership differs")
    original, original_inventory = archive(oo[ip["member"]],
        {"bytes":ip["bytes"],"sha256":ip["sha256"]}, "preserved original compile/replay inner")
    old_export_name = authority["evidence"]["export_record"]["member"]
    old_export = exported(original, old_export_name, "p196-r64-k3-scalar-head-repair1-evidence-export-v1")
    for label, spec in authority["evidence"].items():
        need(identity(original[spec["member"]]) == {"bytes":spec["bytes"],"sha256":spec["sha256"]},
             "Original authority record differs: " + label)
        if label != "object":
            need(files[REST + label + ".bin"] == original[spec["member"]],
                 "Preserved original record copy differs: " + label)
    original_run = parse(original[authority["evidence"]["run"]["member"]])
    original_pins = parse(original[authority["evidence"]["pins"]["member"]])
    need(digest(original[authority["evidence"]["run"]["member"]]) == RUN_SHA_OLD
         and original_run["status"] == "failed" and original_run["targets"] == []
         and original_run["source_commit"] == authority["original_bootstrap"]
         and original_run["failure"] == authority["expected_failure"], "Original disposition differs")
    need(original_run["native_processes_started"] == original_run["native_launch_attempts"] == 3,
         "Original native counts differ")
    need(original_run["pins_sha256"] == digest(original[authority["evidence"]["pins"]["member"]])
         and original_pins["limits"] == LIMITS, "Original pins/limits differ")
    for name, value in original_pins["files"].items():
        need(digest(original[BOOT + safe_name(name)]) == value, "Original bootstrap file differs")
    need([(s["stage"],s["status"],s["returncode"]) for s in original_run["stages"]]
         == [("compile","passed",0),("official_replay","passed",0),("imported_audit","failed",1)],
         "Original stage results differ")
    parents = runtime_guard(original_run["runtime_inventory_before_native"])
    log_labels = {"compile":"compile_log","official_replay":"replay_log","imported_audit":"failed_audit_log"}
    for stage in original_run["stages"]:
        label = log_labels[stage["stage"]]
        need(stage["module"] == MODULE and not stage.get("timeout",False)
             and stage["command"] == authority["original_stage_commands"][stage["stage"]]
             and stage["log_sha256"] == digest(original[authority["evidence"][label]["member"]]),
             "Original exact command/log differs")
        object_guard(stage["postcheck"])
        runtime_guard(stage["postcheck"]["runtime"], parents)
    for key in ("latest_postcheck","failure_postcheck"):
        object_guard(original_run[key])
    runtime_guard(original_run["latest_postcheck"]["runtime"], parents)
    runtime_guard(original_run["failure_runtime_postcheck"], parents)

    run_raw = files[WORK + "evidence/run.json"]
    run = parse(run_raw)
    need(run["status"] == "passed" and run["source_commit"] == config["original_bootstrap"]
         and run["pins_sha256"] == digest(expected_pins_raw)
         and run["canonical_activation"] is False
         and run["native_processes_started"] == run["native_launch_attempts"] == 1
         and run["new_compilations"] == run["new_official_replays"] == 0
         and run["new_canonical_replay_key"] is None
         and run["original_compile_replay_reused"] is True,
         "Current actual one-audit scope differs")
    need(len(run["targets"]) == len(run["stages"]) == 1, "Current stage/target count differs")
    need(run["version_probes"] == 0, "Unexpected version probe/native process")
    need(run["accepted_import_count"] == 210 and run["original207_import_count"] == 207
         and run["additional_import_count"] == 3, "Current separate import counts differ")
    need(run["runtime"] == original_run["runtime"] == original_pins["runtime"] == pins["runtime"],
         "Original/current runtime authority differs")
    runtime_guard(run["runtime_inventory_before_native"], parents)
    stage = run["stages"][0]
    observed = parse((packet / "PROVIDER_OBSERVATIONS.json").read_bytes())
    need(stage == observed["observed_stage"], "Original provider stage output differs from run receipt")
    audit_name = WORK + "evidence/K3NotNineScalarHeadRefinement.imported_audit.log"
    audit_log = files[audit_name]
    need(stage["module"] == MODULE and stage["stage"] == "imported_audit"
         and stage["status"] == "passed" and stage["returncode"] == 0
         and not stage.get("timeout",False)
         and stage["command"] == authority["original_stage_commands"]["imported_audit"]
         and stage["cwd"].endswith("/r64-k3-scalar-audit-only/lean")
         and stage["log"] == "K3NotNineScalarHeadRefinement.imported_audit.log"
         and stage["log_sha256"] == digest(audit_log)
         == "1f420596b5deaf7fa6dc0fbdc40bc832a5eaa2882c08a4eba0918afebdc82e50",
         "Current actual audit command/log differs")
    for guard in (stage["postcheck"],run["latest_postcheck"]):
        object_guard(guard)
        runtime_guard(guard["runtime"], parents)
    need(run["accepted_import_snapshot"] == original_run["accepted_import_snapshot"]
         and run["additional_import_snapshot"] == original_run["additional_import_snapshot"]
         and run["source_graph"] == original_run["source_graph"]
         and len(run["source_graph"]) == 211, "Original/current import contexts differ")
    old_sources, old_graph = check_sources(original, original_run, OLDWORK)
    current_sources, current_graph = check_sources(files, run, WORK)
    project_map = lambda rows: {r["module"]:(r["sha256"],r["bytes"],r["object_sha256"],r["authority"]) for r in rows}
    need(project_map(old_sources) == project_map(current_sources), "Full210 input source/object map differs")
    target = pins["targets"][0]
    source_name, audit_source_name = WORK+"lean/"+SOURCE_REL, WORK+"lean/Audits/K3NotNineScalarHeadRefinement.lean"
    source, audit = files[source_name], files[audit_source_name]
    need(identity(source) == {"bytes":10050,"sha256":SOURCE_SHA}
         and source == original[authority["evidence"]["source"]["member"]]
         and source == files[BOOT + target["source_file"]], "Selected source bytes differ")
    need(identity(audit) == {"bytes":1877,"sha256":AUDIT_SHA}
         and audit == files[BOOT + target["audit_file"]], "Corrected literal audit differs")
    old_audit = original[authority["evidence"]["failed_audit_source"]["member"]]
    qualifier = b"Direct196Nongrowth.DoubleLowGuard"
    need(audit.count(qualifier) == 1 and audit.replace(qualifier,b"DoubleLowGuard",1) == old_audit,
         "Literal audit inverse differs")
    src, aud = source.decode(), audit.decode()
    body = src.split("def HeadCases (a b x z y : Nat) : Prop :=\n")[1].split("\n\nprivate theorem")[0]
    binders = src.split("theorem scalar_head_cases\n")[1].split(" :\n    HeadCases a b x z y := by")[0]
    actual_binders = aud.split("example\n")[1].split(" :\n  (a = 10")[0]
    need(actual_binders.replace("Direct196Nongrowth.DoubleLowGuard","DoubleLowGuard",1) == binders,
         "Full literal binder list differs")
    expanded = aud.split(actual_binders + " :\n")[1].split(" :=\n  Direct196")[0]
    need(re.sub(r"\s+","",expanded) == re.sub(r"\s+","",body), "Expanded literal conclusion differs")
    axioms = parse_axioms(audit_log.decode(), target)
    need(": error:" not in audit_log.decode(), "Error in successful audit log")
    obj_name = WORK + "objects/" + OBJECT_REL
    obj = files[obj_name]
    need(identity(obj) == {"bytes":1375184,"sha256":OBJECT_SHA}
         and obj == original[authority["evidence"]["object"]["member"]],
         "Same original compiled/replayed/audited object differs")
    need([n for n in files if n.endswith(".olean")] == [obj_name],
         "Unexpected direct exported object set")
    current_graph[MODULE] = [n for n in imports(src) if project(n)]
    old_graph[MODULE] = current_graph[MODULE]
    need(current_graph == old_graph == run["source_graph"], "Full source-defined graph differs")
    selected = run["targets"][0]
    receipt_name = REST + "RESTORATION_RECEIPT.json"
    restoration_raw = files[receipt_name]
    restoration = parse(restoration_raw)
    retained = run["retained_original_authority"]
    need(restoration["status"] == "passed" and restoration["native_commands_run"] == 0
         and restoration["current_audit_passed"] is False
         and restoration["original_full_type_audit_passed"] is False
         and restoration["full_endpoint_acceptance_pending_current_audit"] is True,
         "Historical restoration phase was rewritten")
    need(restoration["original_run_sha256"] == RUN_SHA_OLD
         and restoration["original_artifact_sha256"] == authority["providers"]["scalar_outer"]["sha256"]
         and restoration["object_sha256"] == OBJECT_SHA and restoration["object_bytes"] == 1375184
         and restoration["source_graph_nodes"] == 211 and restoration["preserved_current_import_objects"] == 210,
         "Restoration authority differs")
    need(selected["module"] == MODULE and selected["status"] == "passed"
         and selected["source_sha256"] == SOURCE_SHA and selected["audit_sha256"] == AUDIT_SHA
         and selected["object_sha256"] == OBJECT_SHA and selected["endpoint_axioms"] == axioms
         and selected["original_compile_returncode"] == selected["original_official_replay_returncode"]
             == selected["current_imported_audit_returncode"] == 0
         and selected["original_run_sha256"] == retained["original_run_sha256"] == RUN_SHA_OLD
         and selected["restoration_receipt_sha256"] == retained["receipt_sha256"] == digest(restoration_raw)
         and selected["new_canonical_replay_key"] is None,
         "Combined original/current acceptance binding differs")
    need(restoration["original_compile"] == original_run["stages"][0]
         and restoration["original_official_replay"] == original_run["stages"][1]
         and restoration["original_failed_audit"] == original_run["stages"][2],
         "Restoration changed original stage records")
    for label, spec in authority["evidence"].items():
        need(restoration["records"][label]["sha256"] == spec["sha256"]
             and restoration["records"][label]["bytes"] == spec["bytes"]
             and restoration["records"][label]["original_member"] == spec["member"],
             "Restoration record binding differs")

    report = {
        "schema":1,"status":"PASS_DATA_ONLY_EXISTING_SCALAR_ACCEPTANCE",
        "original_run_id":51740044466,"original_job_id":159948584482,"original_attempt":1,
        "original_bootstrap":config["original_bootstrap"],"original_artifact_id":17830422527,
        "outer_archive":config["original_archive"],"inner_archive":config["original_inner"],
        "current_members_verified":len(inventory),"current_export_rows":len(export["members"]),
        "preserved_original_members_verified":len(original_inventory),
        "preserved_original_export_rows":len(old_export["members"]),
        "current_input_pin_count":len(pins["files"]),
        "original_input_pin_count":len(original_pins["files"]),
        "current_runtime_receipt":identity(run_raw),"restoration_receipt":identity(restoration_raw),
        "selected_source":identity(source),"full_literal_audit_source":identity(audit),
        "retained_object":identity(obj),"audit_log":identity(audit_log),
        "original_stages":original_run["stages"],"current_stage":stage,
        "full_literal_binders_and_conclusion_match":True,"endpoint_axioms":axioms,
        "original_compile_and_replay_reused":True,"new_compilations":0,"new_official_replays":0,
        "original_successful_audit_processes":1,"native_processes_by_this_extractor":0,
        "new_canonical_replay_key":None,"trace":None,
        "full_input_sources_verified":210,"separate_original207_and_additional3":True,
        "current_input_source_object_bindings":current_sources,
        "full_source_graph_nodes":211,"full_runtime_recorded_guards_verified":True,
        "old_object_binary_scope":"All210 source bytes and original/current recorded object identities are checked; old object payloads are not included and are not freshly byte-read.",
        "runtime_binary_scope":"The original inventory and all recorded full-runtime postchecks are bound. Runtime binary payloads are absent and are not freshly byte-read.",
        "original_failed_audit_preserved":True,"restoration_pending_phase_preserved":True,
        "hosted_data_intake_read_count":1,"collector_original_provider_request_count":1,
        "collector_completed_local_transfer_count":0,
        "library_custody":"pending; this data-only hosted validation does not perform a Library save",
        "extractor_network_requests":0,"main_or_ref_mutations":0,
        "current_member_inventory":inventory,"original_member_inventory":original_inventory,
        "outer_member_inventory":outer_inventory,"original_outer_member_inventory":oo_inventory
    }
    selected_files = {
        "AUDIT_REPORT.json":json_bytes(report),
        "original/current/run.json":run_raw,
        "original/current/source.lean.txt":source,
        "original/current/audit.lean.txt":audit,
        "original/current/imported_audit.log":audit_log,
        "original/current/restoration.json":restoration_raw,
        "original/current/authority.json":expected_original_raw,
        "original/current/gate_pins.json":expected_pins_raw,
        "original/current/export_manifest.json":files[export_name],
        "original/current/original207_intake.json":files[WORK+"evidence/imports/intake.json"],
        "original/current/additional3_intake.json":files[WORK+"evidence/additional-inputs/intake.json"],
        "original/prior/run.json":original[authority["evidence"]["run"]["member"]],
        "original/prior/compile.log":original[authority["evidence"]["compile_log"]["member"]],
        "original/prior/official_replay.log":original[authority["evidence"]["replay_log"]["member"]],
        "original/prior/failed_audit.log":original[authority["evidence"]["failed_audit_log"]["member"]],
        "original/prior/failed_audit.lean.txt":old_audit,
        "original/prior/original207_intake.json":original[authority["evidence"]["original207_intake"]["member"]],
        "original/prior/additional3_intake.json":original[authority["evidence"]["additional3_intake"]["member"]],
        "original/prior/export_manifest.json":original[old_export_name],
        "provider/run.json":run_meta_path.read_bytes(),
        "provider/artifact.json":artifact_meta_path.read_bytes()
    }
    for name, raw in selected_files.items():
        dest = output / safe_name(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
    dest = output / "retained_object" / OBJECT_REL
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(obj)
    emit_files(selected_files)
    return 0

if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        record = {"status":"DATA_ONLY_VALIDATION_FAILED","error_type":type(exc).__name__,
                  "error":str(exc),"native_proof_processes":0,"traceback":traceback.format_exc()}
        if len(sys.argv) == 6:
            root = Path(sys.argv[5])
            root.mkdir(parents=True, exist_ok=True)
            (root/"FAILURE.json").write_bytes(json_bytes(record))
        print("P196_EVIDENCE_JSON " + json.dumps({"kind":"failure",**record},separators=(",",":")),flush=True)
        raise
