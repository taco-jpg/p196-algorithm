#!/usr/bin/env python3
"""Validate one completed R92 context archive as data; never execute archive code."""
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

RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_ROWS_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
BOOT = "r64-r92-bootstrap/"
WORK = "r64-r92-context/"
OBJECT_ROOT = "r64-r92-compatibility-imports/"
MAX_ARCHIVE_MEMBERS = 20000
MAX_MEMBER_BYTES = 64 * 1024 * 1024
MAX_UNCOMPRESSED_BYTES = 256 * 1024 * 1024
MAX_EMITTED_BYTES = 8 * 1024 * 1024
CHUNK_BYTES = 24576
EMITTED_FILE_COUNT = 45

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

def exact_int(value, expected, label):
    need(type(value) is int and value == expected, label + ": integer differs")

def member_name(module, suffix):
    need(isinstance(module, str)
         and re.fullmatch(r"(?:P196|P196Research13)(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module),
         "Noncanonical project module")
    return module.replace(".", "/") + suffix

def indexed(rows, count, label):
    need(isinstance(rows, list) and len(rows) == count, label + ": row count")
    result = {}
    for row in rows:
        need(isinstance(row, dict) and isinstance(row.get("module"), str), label + ": row kind")
        module = row["module"]
        member_name(module, ".lean")
        need(module not in result, label + ": duplicate module")
        result[module] = row
    return result

def member(files, name):
    safe_name(name)
    need(name in files, "Missing original member: " + name)
    return files[name]

def exported_r92(files, inventory, config):
    raw = member(files, "EXPORT_MANIFEST.json")
    need(digest(raw) == config["original_export_manifest_sha256"],
         "Original export manifest digest differs")
    manifest = parse(raw)
    need(manifest.get("schema") == "p196-r64-r92-context-export-v1"
         and manifest.get("source_commit") == config["original_bootstrap"]
         and manifest.get("run_id") == str(config["original_run"])
         and manifest.get("run_attempt") == "1", "Original export identity differs")
    exact_int(manifest.get("new_theorem_credit"), 0, "Export theorem credit")
    exact_int(manifest.get("canonical_key_updates"), 0, "Export key updates")
    rows = manifest.get("members")
    need(isinstance(rows, dict) and len(rows) == 153
         and set(rows) == set(files) - {"EXPORT_MANIFEST.json"}, "Original 153 payload set differs")
    modes = {r["path"]:r["mode"] for r in inventory}
    for name, row in rows.items():
        need(row == {**identity(files[name]), "mode":modes[name]},
             "Original export bytes/mode binding differs: " + name)
    return manifest, modes

def checked_state(value, parent_modes=None):
    need(value.get("status") == "passed"
         and value.get("accepted_import_count") == 35
         and value.get("actual_link_count") == 35
         and value.get("new_object_hashes") == {}
         and value.get("failures") == [], "Original35 recorded state did not pass")
    need(value.get("restored_objects") == {"status":"passed","object_count":35},
         "Recorded restored-object guard differs")
    need(value.get("guard_scope") ==
         "Original35 byte identity; helper accepted_import_count is not a current-context acceptance claim.",
         "Original guard scope was relabelled")
    return runtime_guard(value["runtime"], parent_modes)

def validate_runtime_manifest(raw, pins):
    need(digest(raw) == RUNTIME_SHA, "Complete recorded runtime manifest differs")
    record = parse(raw)
    need(record.get("schema") == "p196-runtime-export-v1"
         and record.get("toolchain") == "leanprover/lean4:v4.19.0"
         and record.get("lean_sha256") == pins["runtime"]["compiler_sha256"]
         and record.get("checker_sha256") == pins["runtime"]["checker_binary_sha256"]
         and record.get("checker_commit") == pins["runtime"]["checker_source_commit"],
         "Pinned current runtime identity header differs")
    need(record.get("git_metadata_excluded") is True
         and record.get("host_libraries_policy") ==
             "preserved for provenance; no host-library substitution", "Runtime policy differs")
    rows = record.get("files")
    need(isinstance(rows, list) and len(rows) == 5145, "Runtime record count differs")
    by_path, counts = {}, {"file":0,"directory":0,"symlink":0}
    fields = {"file":{"path","type","source","bytes","mode","sha256"},
              "directory":{"path","type","source","mode"},
              "symlink":{"path","type","source","source_target","target"}}
    for row in rows:
        kind, path = row.get("type"), row.get("path")
        need(kind in fields and set(row) == fields[kind], "Original runtime fields differ")
        safe_name(path)
        need(path.startswith("runtime/") and path not in by_path,
             "Runtime path duplicate/out of scope")
        by_path[path], counts[kind] = row, counts[kind] + 1
    need(counts == {"file":4672,"directory":461,"symlink":12},
         "Original full runtime kind counts differ")
    canonical = json.dumps(by_path,sort_keys=True,separators=(",",":")).encode()
    need(digest(canonical) == RUNTIME_ROWS_SHA, "Original complete runtime row digest differs")
    return {"manifest_sha256":RUNTIME_SHA,"record_digest":RUNTIME_ROWS_SHA,
            "declared_records":5145,"regular_files":4672,
            "runtime_binary_payload_reaudited":False,
            "recorded_original_runtime_guards_checked":True}

def validate_original35(files, modes, pins, plan, manifest, physical, current, intake, run):
    old = indexed(manifest["imports"], 35, "Original35")
    prior = indexed(physical["records"], 35, "Original physical35")
    current_rows = indexed(current["imports"], 212, "Current212")
    order = pins["expected_modules"]
    need(isinstance(order, list) and len(order) == len(set(order)) == 35
         and set(order) == set(old) == set(prior), "Original35 ordered scope differs")
    need(plan.get("topological_context") == order and plan.get("context_count") == 35
         and plan.get("target_count") == 24, "Original plan scope differs")
    targets = pins["native_scope"]["official_replay_modules"]
    need(len(targets) == len(set(targets)) == 24
         and targets == plan.get("target_modules"), "Original24 target order differs")
    boundary = set(old) & set(current_rows)
    need(len(boundary) == 11 and set(targets) == set(old) - set(current_rows),
         "Original 35/11/24 boundary differs")
    need(set(targets).isdisjoint({
        "P196.Direct196Nongrowth.IncomingNineEighteen",
        "P196.Actual196NongrowthAdjacency.OneNineGrowthHead"}),
        "An already checked compatibility target was repeated")
    need(physical.get("new_acceptance") is False
         and physical.get("source_or_object_mutation") is False
         and current.get("new_acceptance") is False, "Historical input scope was promoted")
    need(intake.get("schema") == "p196-r64-r92-original35-restoration-v1"
         and intake.get("status") == "EXACT_BYTES_RESTORED_CONTEXT_STILL_PENDING"
         and intake.get("original_archive") == pins["original_archive"]
         and intake.get("context_modules") == 35
         and intake.get("pending_replay_modules") == 24
         and intake.get("source_or_object_mutation") is False
         and intake.get("canonical_key_updates") == 0, "Original intake record differs")
    actual_intake = indexed(intake["modules"], 35, "Original intake")
    need([r["module"] for r in intake["modules"]] == order,
         "Original intake order differs")
    positions = {name:i for i,name in enumerate(order)}
    rows, graph, object_hashes, source_hashes = [], {}, {}, {}
    source_members, object_members, trace_members = set(), set(), set()
    provenance_counts = {"ORIGINAL_BARE_OBJECT_STRICT_NATIVE_ACCEPTANCE":0,
                         "ORIGINAL_LAKE_TRACE_LEDGER_ACCEPTANCE":0}
    edge_count = 0
    for name in order:
        row = old[name]
        need(row == prior[name], "Original metadata aliases differ: " + name)
        source_specs = row["source_records"]
        need(source_specs and all(s["sha256"] == row["source_sha256"]
             and s["bytes"] == source_specs[0]["bytes"] for s in source_specs),
             "Original source aliases differ: " + name)
        src_name = WORK + "evidence/imports/sources/" + member_name(name, ".lean")
        obj_rel = member_name(name, ".olean")
        obj_name = OBJECT_ROOT + obj_rel
        src, obj = member(files, src_name), member(files, obj_name)
        need(identity(src) == {"bytes":source_specs[0]["bytes"],"sha256":row["source_sha256"]},
             "Actual source bytes differ: " + name)
        need(identity(obj) == {"bytes":row["object"]["bytes"],"sha256":row["object"]["sha256"]},
             "Actual original object bytes differ: " + name)
        need(modes[src_name] == 0o644 and modes[obj_name] == 0o444,
             "Original source/read-only object modes differ: " + name)
        need(imports(src.decode("utf-8")) == row["imports"],
             "Original source header imports differ: " + name)
        graph[name] = [d for d in row["imports"] if project(d)]
        need(all(d in positions and positions[d] < positions[name] for d in graph[name]),
             "Original graph is not the exact closed topological context")
        edge_count += len(row["imports"])
        source_members.add(src_name)
        object_members.add(obj_name)
        kind = row["original_acceptance_kind"]
        need(kind in provenance_counts, "Unrecognized original acceptance kind")
        provenance_counts[kind] += 1
        need(row["new_acceptance"] is False and row["new_ledger_membership"] is False
             and row["current212_present"] is (name in boundary),
             "Original metadata classification changed: " + name)
        trace = row["trace"]
        if kind == "ORIGINAL_BARE_OBJECT_STRICT_NATIVE_ACCEPTANCE":
            need(trace is None and row["original_provider_replay_key"] is None,
                 "An absent original trace/key was synthesized")
        else:
            need(isinstance(trace, dict) and re.fullmatch(
                r"[0-9a-f]{64}", row["original_provider_replay_key"]) is not None,
                "Original trace/key provenance missing")
            trace_name = WORK + "evidence/imports/original_traces/" + member_name(name, ".trace")
            need(identity(member(files, trace_name)) ==
                 {"bytes":trace["bytes"],"sha256":trace["sha256"]},
                 "Original trace bytes differ: " + name)
            need(modes[trace_name] == trace["mode"], "Original trace mode differs: " + name)
            trace_members.add(trace_name)
        wanted_intake = {"module":name,"source_sha256":row["source_sha256"],
            "object_sha256":row["object"]["sha256"],"imports":row["imports"],
            "original_acceptance_kind":kind,
            "original_provider_replay_key":row["original_provider_replay_key"],
            "current212_present":row["current212_present"],
            "new_theorem_credit":False,"new_ledger_membership":False}
        need(actual_intake[name] == wanted_intake, "Original intake provenance differs: " + name)
        if name in boundary:
            c = current_rows[name]
            need(c["source"]["sha256"] == row["source_sha256"]
                 and c["object"]["sha256"] == row["object"]["sha256"]
                 and c["object"]["bytes"] == row["object"]["bytes"]
                 and c["imports"] == row["imports"], "Unchanged11 boundary differs: " + name)
        object_hashes[obj_rel] = row["object"]["sha256"]
        source_hashes[name] = row["source_sha256"]
        rows.append({"module":name,"source_member":src_name,
            "source":identity(src),"source_mode":modes[src_name],
            "object_member":obj_name,"object":identity(obj),"object_mode":modes[obj_name],
            "trace":trace,"original_provider_replay_key":row["original_provider_replay_key"],
            "original_acceptance_kind":kind,"current212_present":name in boundary,
            "new_theorem_credit":0,"new_ledger_membership":False})
    need(edge_count == 69 and sum(map(len,graph.values())) == 64,
         "Exact original graph edge count differs")
    need(provenance_counts == {"ORIGINAL_BARE_OBJECT_STRICT_NATIVE_ACCEPTANCE":17,
         "ORIGINAL_LAKE_TRACE_LEDGER_ACCEPTANCE":18} == physical["counts"],
         "Original bare/trace provenance partition differs")
    need({n for n in files if n.startswith(OBJECT_ROOT)} == object_members,
         "Unexpected original object payload")
    need({n for n in files if n.startswith(WORK+"evidence/imports/sources/")} == source_members
         and {n for n in files if n.startswith(WORK+"evidence/imports/original_traces/")} == trace_members,
         "Unexpected original source/trace payload")
    need(run["selected_object_hashes"] == object_hashes
         and run["selected_source_hashes"] == source_hashes
         and run["source_graph"] == graph
         and run["original_acceptance_provenance"] == intake["modules"]
         and run["affected_consumers"] == targets, "Actual selected context identity differs")
    links = run["selected_object_links"]
    need(set(links) == set(object_hashes), "Recorded original object links differ")
    import_root = run["lean_path"]
    need(isinstance(import_root,str) and PurePosixPath(import_root).is_absolute()
         and PurePosixPath(import_root).name == OBJECT_ROOT.rstrip("/"),
         "Recorded physical original object root differs")
    for name, sha in object_hashes.items():
        need(links[name] == {"target":import_root+"/"+name,"object_sha256":sha},
             "Recorded original object link target differs")
    return rows, object_hashes, source_members | object_members | trace_members

def main():
    need(len(sys.argv) == 6,
         "Usage: read.py PACKET ORIGINAL_ZIP PROVIDER_RUN_JSON PROVIDER_ARTIFACT_JSON OUTPUT")
    packet, zip_path, run_meta_path, artifact_meta_path, output = map(Path, sys.argv[1:])
    output.mkdir(parents=True, exist_ok=False)
    config = parse((packet / "INPUTS.json").read_bytes())
    need(config["enabled"] is True and config["new_native_proof_processes"] == 0
         and config["hosted_same_artifact_downloads"] == 1
         and config["original_connector_acquisitions"] == 1,
         "Data-only intake is disabled or has wrong scope")
    expected_pins_raw = (packet / "EXPECTED_GATE_PINS.json").read_bytes()
    need(digest(expected_pins_raw) == config["expected_gate_pins_sha256"],
         "Exact frozen original gate authority differs")
    pins = parse(expected_pins_raw)
    provider_run = parse(run_meta_path.read_bytes())
    provider_artifact = parse(artifact_meta_path.read_bytes())
    need(provider_run["id"] == 51742886431 and provider_run["run_attempt"] == 1
         and provider_run["head_sha"] == config["original_bootstrap"]
         and provider_run["head_branch"] == config["original_branch"]
         and provider_run["path"] == config["original_workflow"]
         and provider_run["repository"]["full_name"] == "taco-jpg/p196-algorithm"
         and provider_run["status"] == "completed" and provider_run["conclusion"] == "success"
         and provider_run["event"] == "push", "Original completed provider run differs")
    need(provider_artifact["id"] == 17832265855
         and provider_artifact["name"] == "f86-r92-context24-51742886431-1"
         and provider_artifact["size_in_bytes"] == 48812058
         and provider_artifact["digest"] == "sha256:" + config["original_archive"]["sha256"]
         and provider_artifact["workflow_run"]["id"] == 51742886431
         and provider_artifact["workflow_run"]["head_sha"] == config["original_bootstrap"]
         and provider_artifact["workflow_run"]["head_branch"] == config["original_branch"],
         "Original provider artifact differs")

    outer, outer_inventory = archive(zip_path.read_bytes(), config["original_archive"], "R92 outer")
    inner_name = config["original_inner_name"]
    need(set(outer) == {inner_name}, "Original outer is not the exact single-member archive")
    files, inventory = archive(outer[inner_name], config["original_inner"], "R92 inner")
    need(len(files) == 154, "Original inner payload plus manifest count differs")
    export, modes = exported_r92(files, inventory, config)
    need(member(files, BOOT+"gate_pins.json") == expected_pins_raw, "Exact activated pins differ")
    for name, sha in pins["files"].items():
        need(digest(member(files, BOOT+safe_name(name))) == sha,
             "Frozen original bootstrap file differs: " + name)
    workflow_raw = member(files, BOOT+pins["workflow"]["file"])
    need(identity(workflow_raw) == {"bytes":pins["workflow"]["bytes"],
         "sha256":pins["workflow"]["sha256"]}, "Original workflow source differs")
    need(pins["limits"] == LIMITS and pins["enabled"] is True
         and pins["activation_blockers"] == [], "Original activated resource/scope pins differ")
    native_scope = pins["native_scope"]
    need(native_scope["context_modules"] == 35
         and native_scope["current_boundary_modules"] == 11
         and native_scope["native_process_limit"] == 24,
         "Original native scope differs")
    for key in ("new_source_compilations","new_theorem_credit","canonical_key_updates"):
        exact_int(native_scope[key], 0, "Original native scope " + key)
    original_archive_raw = member(files, "r64-r92-original.zip")
    original_pin = pins["original_archive"]
    need(identity(original_archive_raw) ==
         {"bytes":original_pin["bytes"],"sha256":original_pin["sha256"]},
         "Embedded original residual ZIP differs")
    # The embedded original ZIP is preserved and hashed, not imported or executed.
    # Its 695 inner entries are not claimed to have been independently re-audited here.

    plan = parse(member(files, BOOT+"CONTEXT_PLAN.json"))
    manifest = parse(member(files, BOOT+"INPUTS35.json"))
    physical = parse(member(files, BOOT+"ORIGINAL_PHYSICAL35.json"))
    current = parse(member(files, BOOT+"CURRENT212_INPUT_BINDINGS.json"))
    old_runtime = parse(member(files, BOOT+"ORIGINAL_RUNTIME_EVIDENCE.json"))
    need(old_runtime["original_compiler_binary_sha256"] is None
         and old_runtime["original_full_std_inventory"] is None
         and old_runtime["current_runtime_binary_equality_inferred"] is False
         and old_runtime["runtime_executed"] is False,
         "Original unknown runtime fields were promoted")
    need(plan["original_compiler_hash"] is None and plan["original_fullStd"] is None
         and plan["original_context_equivalence"] == "UNVERIFIED"
         and plan["actual_result"] is None and plan["native_activation"] is False,
         "Historical preparation record was overwritten")
    runtime_report = validate_runtime_manifest(member(files, BOOT+"runtime_manifest.json"), pins)
    run_raw = member(files, WORK+"evidence/run.json")
    run = parse(run_raw)
    need(run.get("schema") == "p196-r64-r92-context-replay-receipt-v1"
         and run.get("status") == "passed" and "failure" not in run
         and run.get("source_commit") == config["original_bootstrap"]
         and run.get("gate_pins_sha256") == config["expected_gate_pins_sha256"],
         "Original actual run receipt did not pass")
    for field, expected in (("native_processes_started",24),("native_launch_attempts",24),
        ("completed_original_context_targets",24),("pending_original_context_targets",0),
        ("current_boundary_modules",11),("old_source_compilations",0),
        ("new_theorem_credit",0),("canonical_key_updates",0)):
        exact_int(run.get(field), expected, "Original run " + field)
    need(run.get("original_archive") == original_pin and run.get("runtime") == pins["runtime"]
         and run.get("original_compiler_binary_sha256") is None
         and run.get("original_full_std_inventory") is None
         and run.get("original_unknown_runtime_fields_preserved") is True,
         "Original run provenance/runtime scope changed")
    intake_raw = member(files, WORK+"evidence/imports/intake.json")
    need(digest(intake_raw) == run["intake_sha256"], "Actual original intake digest differs")
    intake = parse(intake_raw)
    identities, objects, retained_members = validate_original35(
        files, modes, pins, plan, manifest, physical, current, intake, run)
    parent_modes = checked_state(run["before_native"])
    stages = run["stages"]
    need(isinstance(stages,list) and len(stages) == 24, "Original actual stage count differs")
    targets = native_scope["official_replay_modules"]
    stage_rows, stage_files = [], {}
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    for index, (stage, module) in enumerate(zip(stages,targets), 1):
        log_name = str(index).zfill(2)+"-compatibility-replay.log"
        log = member(files, WORK+"evidence/"+log_name)
        need(stage.get("module") == module and stage.get("command") == [checker,module]
             and stage.get("log") == log_name
             and stage.get("status") == "passed"
             and type(stage.get("returncode")) is int and stage["returncode"] == 0
             and not stage.get("timeout",False) and "launch_error" not in stage,
             "Original same-object stage did not pass: " + module)
        cwd = stage.get("cwd")
        need(isinstance(cwd,str) and PurePosixPath(cwd).is_absolute()
             and PurePosixPath(cwd).parts[-2:] == ("r64-r92-context","lean"),
             "Original stage working directory differs")
        expected_object = objects[member_name(module,".olean")]
        need(stage.get("object_sha256_before") == stage.get("object_sha256_after") == expected_object
             and stage.get("log_sha256") == digest(log), "Original stage object/log differs")
        need(type(stage.get("seconds")) in (int,float) and 0 <= stage["seconds"] < float("inf"),
             "Original stage timing is not a finite nonnegative value")
        checked_state(stage["postcheck"], parent_modes)
        stage_rows.append({"index":index,"module":module,"returncode":0,
            "seconds":stage["seconds"],"object_sha256":expected_object,
            "log_member":WORK+"evidence/"+log_name,"log":identity(log),
            "original35_and_full_runtime_postcheck":"passed"})
        stage_files["original/stages/"+log_name] = log
    checked_state(run["latest_postcheck"], parent_modes)
    checked_state(run["final_postcheck"], parent_modes)
    expected_logs = {WORK+"evidence/"+str(i).zfill(2)+"-compatibility-replay.log" for i in range(1,25)}
    need({n for n in files if n.startswith(WORK+"evidence/")
          and n.endswith("-compatibility-replay.log")} == expected_logs,
         "Unexpected original replay log inventory")
    compatibility = run["context_compatibility"]
    need(compatibility.get("status") == "accepted_original24_in_current_context"
         and compatibility.get("selected_objects") == objects
         and compatibility.get("affected_consumers") == targets
         and compatibility.get("original_keys_relabelled") is False
         and compatibility.get("current_runtime_inventory_sha256") == RUNTIME_SHA
         and compatibility.get("original_runtime_fields_remain_unknown") is True,
         "Original current-context result differs")
    for field in ("old_source_compilations","new_theorem_credit","canonical_key_updates"):
        exact_int(compatibility.get(field),0,"Original context result "+field)

    bootstrap = parse(member(files, "r64-r92-bootstrap-status.json"))
    need(bootstrap.get("status") == "EXACT_SOURCE_AND_SYNTAX_PASS_BEFORE_NATIVE"
         and bootstrap.get("source_commit") == config["original_bootstrap"]
         and bootstrap.get("gate_pins_sha256") == config["expected_gate_pins_sha256"]
         and bootstrap.get("workflow_sha256") == pins["workflow"]["sha256"]
         and bootstrap.get("scope") == native_scope
         and bootstrap.get("native_processes_started") == 0
         and bootstrap.get("source_compilations") == 0, "Original bootstrap receipt differs")
    need(bootstrap.get("code_sha256") == {name:pins["files"][name] for name in
         ("run_context.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py")},
         "Original four executed source pins differ")
    runtime_status = parse(member(files,"r64-r92-runtime-bootstrap-status.json"))
    need(runtime_status.get("status") == "passed"
         and runtime_status.get("parent_exit") == runtime_status.get("download_exit") ==
             runtime_status.get("hydration_exit") == 0
         and runtime_status.get("native_processes_started") == 0,
         "Original runtime preparation did not pass")
    need(runtime_status["files"]["r64-r92-runtime-original.zip"]["sha256"] ==
         pins["runtime"]["provider"]["archive_sha256"], "Original runtime provider hash differs")
    for name,row in runtime_status["files"].items():
        if name != "r64-r92-runtime-original.zip":
            need(identity(member(files,name)) == row, "Original runtime diagnostic differs: "+name)
    original_download = parse(member(files,"r64-r92-original-download-status.json"))
    need(original_download.get("status") == "passed" and original_download.get("download_exit") == 0
         and original_download.get("bytes") == original_pin["bytes"]
         and original_download.get("sha256") == original_pin["sha256"]
         and original_download.get("native_processes_started") == 0
         and original_download.get("source_compilations") == 0, "Original residual download receipt differs")

    archive_report = {"schema":"p196-r64-r92-data-only-archive-inventory-v1",
        "outer":outer_inventory,"inner":inventory,"original_payloads":153,
        "inner_manifest_sha256":digest(files["EXPORT_MANIFEST.json"]),
        "embedded_original_zip_sha256":digest(original_archive_raw),
        "embedded_original_zip_members_reaudited":False,
        "all_outer_and_inner_regular_payloads_crc_size_sha_mode_checked":True}
    identities_report = {"schema":"p196-r64-r92-original35-byte-audit-v1",
        "scope":{"context":35,"unchanged_current_boundary":11,"original_replay_targets":24},
        "records":identities,"objects_read_and_hashed":35,"sources_read_and_hashed":35,
        "traces_read_and_hashed":18,"absent_original_trace_and_key_pairs_preserved":17,
        "read_only_object_mode":0o444,"canonical_key_updates":0,"new_theorem_credit":0}
    stage_report = {"schema":"p196-r64-r92-original24-receipt-audit-v1",
        "stages":stage_rows,"recorded_postcheck_count":27,
        "before_and_after_object_identity":True,"recorded_complete_runtime":runtime_report,
        "completed_original_context_targets":24,"pending_original_context_targets":0,
        "new_native_processes":0}
    report = {"schema":"p196-r64-r92-data-only-audit-v1",
        "status":"PASS_ACTUAL_ORIGINAL_R92_CONTEXT_BYTES_AND_RECEIPTS",
        "original_bootstrap":config["original_bootstrap"],"original_run":51742886431,
        "original_job":159957709645,"original_attempt":1,"original_artifact":17832265855,
        "original_archive":config["original_archive"],"original_inner":config["original_inner"],
        "original_run_receipt":identity(run_raw),"original_export_manifest":identity(files["EXPORT_MANIFEST.json"]),
        "validated_context":35,"validated_boundary":11,"validated_original_stages":24,
        "actual_completed_targets":24,"actual_pending_targets":0,
        "native_proof_processes":0,"extractor_network_requests":0,
        "original_connector_acquisitions":1,"hosted_same_artifact_downloads":1,
        "total_original_archive_transfers_after_hosted_read":2,
        "original_compiler_binary_sha256":None,"original_full_std_inventory":None,
        "original_runtime_unknowns_preserved":True,"runtime_binary_payload_reaudited":False,
        "full_recorded_runtime_guards_validated":True,"old_source_compilations":0,
        "new_theorem_credit":0,"canonical_key_updates":0,"canonical_integration":False,
        "library_save_performed_by_reader":False,
        "existing_connector_file_id":"file_000000006a2c91f58c93d546ef62432c",
        "acceptance_scope":"Existing original objects replayed in this pinned current context; no new theorem, source compilation, original-runtime equivalence, or canonical key is inferred.",
        "limits_of_audit":"All153 exported payloads are hashed with modes. Archived code and Lean objects are treated only as bytes. The embedded old ZIP and runtime provider bytes retain their original recorded provenance."}
    selected = {
        "AUDIT_REPORT.json":json_bytes(report),
        "ARCHIVE_INVENTORY.json":json_bytes(archive_report),
        "ORIGINAL35_IDENTITIES.json":json_bytes(identities_report),
        "STAGE_AUDIT.json":json_bytes(stage_report),
        "original/run.json":run_raw,
        "original/CONTEXT_PLAN.json":member(files,BOOT+"CONTEXT_PLAN.json"),
        "original/INPUTS35.json":member(files,BOOT+"INPUTS35.json"),
        "original/ORIGINAL_PHYSICAL35.json":member(files,BOOT+"ORIGINAL_PHYSICAL35.json"),
        "original/CURRENT212_INPUT_BINDINGS.json":member(files,BOOT+"CURRENT212_INPUT_BINDINGS.json"),
        "original/ORIGINAL_RUNTIME_EVIDENCE.json":member(files,BOOT+"ORIGINAL_RUNTIME_EVIDENCE.json"),
        "original/gate_pins.json":expected_pins_raw,
        "original/intake.json":intake_raw,
        "original/EXPORT_MANIFEST.json":files["EXPORT_MANIFEST.json"],
        "original/runtime_manifest.json":member(files,BOOT+"runtime_manifest.json"),
        "original/runtime-hydration.json":member(files,"r64-r92-runtime-hydration.json"),
        "original/runtime-bootstrap-status.json":member(files,"r64-r92-runtime-bootstrap-status.json"),
        "original/original-download-status.json":member(files,"r64-r92-original-download-status.json"),
        "original/bootstrap-status.json":member(files,"r64-r92-bootstrap-status.json"),
        "original/controller.log":member(files,"r64-r92-context-controller.log"),
        "provider/run.json":run_meta_path.read_bytes(),
        "provider/artifact.json":artifact_meta_path.read_bytes(),
        **stage_files}
    need(len(selected) == EMITTED_FILE_COUNT, "Exact emitted evidence count differs")
    for name,raw in selected.items():
        raw.decode("utf-8")
        dest = output / safe_name(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
    for name in sorted(retained_members):
        dest = output / "retained_original_payloads" / safe_name(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(files[name])
        os.chmod(dest,modes[name])
    emit_files(selected)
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
