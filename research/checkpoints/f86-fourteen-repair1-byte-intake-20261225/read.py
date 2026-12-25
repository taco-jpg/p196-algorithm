#!/usr/bin/env python3
"""DATA ONLY: authenticate the one original repaired fourth14 carrier.
Archive contents are never imported, executed, restored or replayed.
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
import zipfile

MAX_METADATA = 2 * 1024 * 1024
MAX_ARCHIVE = 8 * 1024 * 1024
MAX_MEMBERS = 4000
MAX_MEMBER = 8 * 1024 * 1024
MAX_EXPANDED = 64 * 1024 * 1024
MAX_LOG = 1024 * 1024
MAX_EMITTED_BYTES = 8 * 1024 * 1024
CHUNK_BYTES = 24576
BOOT = "r64-fourteen-bootstrap/"
WORK = "r64-fourteen-native/"
EXPORT = "r64-fourteen-native-export-manifest.json"
MODULE = "P196.Actual196NongrowthAdjacency.OuterElevenFourteenFutureExclusion"
MODULES = (MODULE,)
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_ROWS_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,
          "cpus":1,"stack_bytes":67108864}

def need(value, message):
    if not value:
        raise RuntimeError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def identity(data):
    return {"bytes": len(data), "sha256": digest(data)}

def unique_pairs(rows):
    result = {}
    for key, value in rows:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def read_json(path):
    need(path.is_file() and not path.is_symlink(), "Missing/nonregular JSON input")
    need(path.stat().st_size <= MAX_METADATA, "JSON input exceeds bound")
    return json.loads(path.read_bytes().decode("utf-8"), object_pairs_hook=unique_pairs)

def safe_name(name):
    need(isinstance(name, str) and name, "Empty archive name")
    path = PurePosixPath(name)
    need(not path.is_absolute() and str(path) == name
         and all(part not in ("", ".", "..") for part in path.parts)
         and "\\" not in name and ":" not in name
         and all(ord(ch) >= 32 and ord(ch) != 127 for ch in name),
         "Unsafe archive name")
    return name

def inventory(archive, label):
    infos = archive.infolist()
    need(0 < len(infos) <= MAX_MEMBERS, label + ": member-count bound")
    result, expanded = {}, 0
    for info in infos:
        name = safe_name(info.filename)
        need(info.orig_filename == info.filename, label + ": altered archive name")
        mode = info.external_attr >> 16
        need(name not in result, label + ": duplicate member")
        need(not info.is_dir() and not (info.external_attr & 0x10)
             and stat.S_IFMT(mode) in (0, stat.S_IFREG),
             label + ": nonregular member")
        need(not (info.flag_bits & 1), label + ": encrypted member")
        need(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
             label + ": unsupported compression")
        need(0 <= info.file_size <= MAX_MEMBER
             and 0 <= info.compress_size <= MAX_ARCHIVE,
             label + ": individual member bound")
        expanded += info.file_size
        need(expanded <= MAX_EXPANDED, label + ": expanded-byte bound")
        result[name] = info
    return result, {"members": len(result), "declared_expanded_bytes": expanded,
                    "all_names_unique_safe_regular": True,
                    "all_member_crc_checks": False}

def bounded_member(archive, info, cap):
    need(info.file_size <= cap, "Selected member exceeds bound")
    chunks, total = [], 0
    with archive.open(info, "r") as stream:
        while True:
            data = stream.read(min(65536, cap - total + 1))
            if not data:
                break
            total += len(data)
            need(total <= cap, "Selected member exceeded streamed bound")
            chunks.append(data)
    data = b"".join(chunks)
    need(len(data) == info.file_size, "Selected member size differs")
    return data

def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique_pairs)

def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False) + "\n").encode()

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
    need(type(value) is int and value == expected, label)

def metadata(raw, label):
    need(len(raw) <= MAX_METADATA, label + ": metadata bound")
    return parse(raw)

def module_rel(name, suffix):
    need(isinstance(name, str) and project(name)
         and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", name),
         "Invalid project module name")
    return name.replace(".", "/") + suffix

def read_archive(raw, expected, label):
    need(identity(raw) == expected, label + ": archive identity differs")
    files, rows = {}, []
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        infos, scan = inventory(z, label)
        for name, info in infos.items():
            data = bounded_member(z, info, MAX_MEMBER)
            files[name] = data
            rows.append({"path":name, **identity(data),
                         "archive_mode":info.external_attr >> 16,
                         "permission_bits":stat.S_IMODE(info.external_attr >> 16),
                         "zip_external_attr":info.external_attr,
                         "zip_create_system":info.create_system,
                         "zip_crc32":info.CRC,
                         "zip_compression":info.compress_type,
                         "crc_read_passed":True})
    scan["all_member_crc_checks"] = True
    scan["all_member_sha256_checks"] = True
    return files, rows, scan

def preserve_selected(out, selected, source_modes):
    for name, raw in selected.items():
        name = safe_name(name)
        target = out / name
        target.parent.mkdir(parents=True, exist_ok=True)
        need(not target.exists() and not target.is_symlink(), "Output member already exists")
        target.write_bytes(raw)
        original = source_modes.get(name)
        mode = stat.S_IMODE(original) if original is not None else 0o644
        if mode == 0:
            mode = 0o644
        need(not mode & 0o7000, "Unexpected special permission bits in selected member")
        target.chmod(mode)
    return {name:{"original_archive_mode":source_modes.get(name),
                  "retained_permission_bits":stat.S_IMODE((out/name).stat().st_mode),
                  "normalization_if_original_unspecified":
                      source_modes.get(name) is None or stat.S_IMODE(source_modes[name]) == 0}
            for name in selected}

def verify_export(files, allowed_objects):
    raw = files[EXPORT]
    value = metadata(raw, "Original export manifest")
    need(value.get("schema") == "p196-r64-fourteen-exclusion-evidence-export-v1"
         and value.get("job_status") == "success", "Original export schema/status differs")
    need(value.get("old_import_roots_exported") is False
         and value.get("provider_cache_exported") is False
         and value.get("runtime_binary_archive_exported") is False,
         "Original export scope differs")
    need(value.get("allowed_new_objects") == sorted(allowed_objects),
         "Original selected object allowlist differs")
    members = value.get("members")
    need(isinstance(members, dict) and set(members) == set(files) - {EXPORT},
         "Original export exact coverage differs")
    for name, pin in members.items():
        need(pin == identity(files[name]), "Original export member identity differs: " + name)
    need({n for n in files if n.endswith(".olean")} == allowed_objects,
         "Unexpected direct object payload")
    return value

def authority_file(packet, cfg, name):
    spec = cfg["authority_files"][name]
    path = Path(safe_name(spec["path"]))
    need(path.is_file() and not path.is_symlink(), "Missing regular frozen authority")
    raw = path.read_bytes()
    need(identity(raw) == {"bytes":spec["bytes"],"sha256":spec["sha256"]},
         "Frozen authority identity differs: " + name)
    return raw

def original_printed_stages(raw):
    need(len(raw) <= MAX_METADATA, "Original job log exceeds data bound")
    result = []
    for line in raw.decode("utf-8", errors="strict").splitlines():
        match = re.match(r"^\ufeff?\d{4}-\d{2}-\d{2}T\S+ (.*)$", line)
        if not match:
            continue
        text = match.group(1)
        if text.startswith('{"module":'):
            value = parse(text.encode("utf-8"))
            if value.get("module") in MODULES and value.get("stage") in (
                    "compile", "official_replay", "imported_audit"):
                result.append(value)
    need(len(result) == 3, "Original completed job log stage count differs")
    return result


def main():
    need(len(sys.argv) == 6, "Expected packet, ZIP, provider run, provider artifact, output")
    packet, original, run_path, artifact_path, out = map(Path, sys.argv[1:])
    out.mkdir(parents=True, exist_ok=False)
    cfg = read_json(packet / "INPUTS.json")
    need(cfg["enabled"] is True and cfg["new_native_proof_processes"] == 0,
         "Disabled or non-data input")
    need(os.environ.get("GITHUB_REPOSITORY") == cfg["repository"]
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + cfg["proposed_branch"],
         "Unexpected reader context")
    provider_run, artifact = read_json(run_path), read_json(artifact_path)
    need(provider_run["id"] == cfg["original_run_id"]
         and provider_run["run_attempt"] == 1
         and provider_run["head_sha"] == cfg["original_bootstrap"]
         and provider_run["head_branch"] == cfg["original_branch"]
         and provider_run["event"] == "push"
         and provider_run["status"] == "completed"
         and provider_run["conclusion"] == "success"
         and provider_run["workflow_id"] == cfg["original_workflow_id"],
         "Original provider run differs")
    need(artifact["id"] == cfg["original_artifact_id"]
         and artifact["name"] == cfg["original_artifact_name"]
         and artifact["size_in_bytes"] == cfg["outer"]["bytes"]
         and artifact["digest"] == "sha256:" + cfg["outer"]["sha256"]
         and artifact["expired"] is False
         and artifact["workflow_run"]["id"] == cfg["original_run_id"]
         and artifact["workflow_run"]["head_sha"] == cfg["original_bootstrap"],
         "Original provider artifact differs")
    jobs = metadata(authority_file(packet, cfg, "jobs"), "Original jobs")["jobs"]
    need(len(jobs) == 1 and jobs[0]["id"] == cfg["original_job_id"]
         and jobs[0]["run_id"] == cfg["original_run_id"]
         and jobs[0]["status"] == "completed"
         and jobs[0]["conclusion"] == "success"
         and all(s["conclusion"] == "success" for s in jobs[0]["steps"]),
         "Frozen original job differs")
    need(original.is_file() and not original.is_symlink()
         and original.stat().st_size == cfg["outer"]["bytes"] <= MAX_ARCHIVE,
         "Original archive path/size differs")
    outer_raw = original.read_bytes()
    outer, outer_rows, outer_scan = read_archive(outer_raw, cfg["outer"], "outer")
    need(set(outer) == {cfg["inner_member"]}, "Outer exact member differs")
    files, inner_rows, inner_scan = read_archive(outer[cfg["inner_member"]], cfg["inner"], "inner")
    modes = {x["path"]:x["archive_mode"] for x in inner_rows}
    object_rel = module_rel(MODULE, ".olean")
    object_member = WORK + "objects/" + object_rel
    export = verify_export(files, {object_member})
    pins_raw = authority_file(packet, cfg, "gate_pins")
    need(files[BOOT+"gate_pins.json"] == pins_raw, "Archived gate pins differ")
    pins = metadata(pins_raw, "Original gate pins")
    need(pins["enabled"] is True and pins["limits"] == LIMITS
         and pins["new_scope"] == {"accepted_inputs":40,"new_modules":1,
                                  "new_endpoints":3,"native_stages":3},
         "Original native scope differs")
    exact_int(len(pins["files"]), cfg["original_pin_count"], "Original file pin count")
    for name, wanted in pins["files"].items():
        need(digest(files[BOOT+safe_name(name)]) == wanted,
             "Original immutable bootstrap file differs: " + name)
    need(pins["files"]["run_gate.py"] == cfg["original_controller_sha256"]
         and pins["files"]["WORKFLOW.yml"] == cfg["original_workflow_sha256"]
         and digest(files[BOOT+"runtime_manifest.json"]) == RUNTIME_SHA,
         "Original controller/workflow/runtime differs")
    run_member = WORK + "evidence/run.json"
    run_raw = files[run_member]
    need(run_raw == authority_file(packet, cfg, "run"), "Original run bytes differ")
    run = metadata(run_raw, "Original run")
    need(run["status"] == "passed" and run["source_commit"] == cfg["original_bootstrap"]
         and run["pins_sha256"] == digest(pins_raw)
         and run["scope"] == pins["new_scope"] and run["runtime"] == pins["runtime"]
         and run["canonical_activation"] is False and "failure" not in run,
         "Original accepted receipt differs")
    for field, expected in (("native_processes_started",3),("native_launch_attempts",3),
                            ("version_probes",0),("accepted_import_count",40),
                            ("original35_count",35),("accepted91_count",5),
                            ("old_source_compilations",0),("old_replays",0),
                            ("canonical_key_updates",0)):
        exact_int(run.get(field), expected, field)
    need(run["original_compiler_binary_sha256"] is None
         and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True,
         "Historical original35 runtime unknowns changed")
    need(run["stages"] == original_printed_stages(authority_file(packet, cfg, "job_log")),
         "Original printed stage records differ")
    parent_modes = runtime_guard(run["runtime_inventory_before_native"])
    manifest = metadata(files[BOOT+"accepted_imports.json"], "Original accepted40")
    need(digest(files[BOOT+"accepted_imports.json"]) == pins["closure"]["sha256"],
         "Original closure identity differs")
    records = manifest["imports"]
    need(len(records) == 40 and len({x["module"] for x in records}) == 40,
         "Original40 source count differs")
    graph, snapshot, source_rows = {}, {}, []
    for rec in records:
        module = rec["module"]
        member = WORK + "evidence/imports/" + module_rel(module, ".lean")
        raw = files[member]
        need(identity(raw) == {"bytes":rec["source"]["bytes"],
                               "sha256":rec["source"]["sha256"]},
             "Original accepted source differs: " + module)
        need(imports(raw.decode("utf-8")) == rec["imports"],
             "Original accepted import header differs: " + module)
        graph[module] = rec["imports"]
        rel = module_rel(module, ".olean")
        snapshot[rel] = rec["object"]["sha256"]
        need(run["accepted_import_links"][rel]["object_sha256"] == snapshot[rel],
             "Recorded old object identity differs")
        source_rows.append({"module":module,"member":member,**identity(raw),
                            "original_source_mode":rec["source"]["original_mode"],
                            "original_object":rec["object"],
                            "original_acceptance":rec["original_acceptance"]})
    need(run["accepted_import_snapshot"] == snapshot
         and set(run["accepted_import_links"]) == set(snapshot),
         "Original40 recorded object inventory differs")
    need(len(pins["targets"]) == len(run["targets"]) == 1, "Target count differs")
    target, result = pins["targets"][0], run["targets"][0]
    need(target["module"] == result["module"] == MODULE
         and result["status"] == "passed" and len(target["endpoints"]) == 3,
         "Original target differs")
    source_member = WORK + "lean/" + module_rel(MODULE, ".lean")
    audit_member = WORK + "lean/Audits/" + MODULE.rsplit(".",1)[1] + ".lean"
    source, audit, obj = files[source_member], files[audit_member], files[object_member]
    need(source == authority_file(packet, cfg, "source")
         and source == files[BOOT+target["source_file"]]
         and digest(source) == target["source_sha256"] == result["source_sha256"],
         "Exact original source differs")
    need(audit == authority_file(packet, cfg, "audit")
         and audit == files[BOOT+target["audit_file"]]
         and digest(audit) == target["audit_sha256"] == result["audit_sha256"]
         and imports(audit.decode("utf-8")) == target["audit_imports"],
         "Exact original full audit differs")
    need(digest(obj) == cfg["expected_object_sha256"] == result["object_sha256"],
         "Original object bytes differ")
    need(result["trace_sha256"] is None and result["canonical_replay_key"] is None,
         "Original null trace/key fields changed")
    endpoint_raw = files[BOOT+"ENDPOINTS.json"]
    need(endpoint_raw == authority_file(packet, cfg, "endpoints"), "Endpoint inventory differs")
    endpoints = metadata(endpoint_raw, "Original endpoints")["endpoints"]
    need([e["endpoint"] for e in endpoints] == target["endpoints"], "Endpoint list differs")
    for item in endpoints:
        literal = item["literal_type"]
        need(digest(literal.encode()) == item["literal_type_sha256"]
             and "example"+literal+" :=" in audit.decode("utf-8"),
             "Original literal full type differs")
    graph[MODULE] = imports(source.decode("utf-8"))
    need(graph[MODULE] == target["source_imports"] and graph == run["source_graph"],
         "Original41 source graph differs")
    visited, active = set(), set()
    def visit(name):
        if name == "Std":
            return
        need(name in graph and name not in active, "Missing/cyclic project dependency")
        if name in visited:
            return
        active.add(name)
        for child in graph[name]:
            visit(child)
        active.remove(name)
        visited.add(name)
    visit(MODULE)
    need(len(graph) == len(visited) == 41, "Original41 graph reachability differs")
    intake_member = WORK+"evidence/imports/intake.json"
    need(digest(files[intake_member]) == run["intake_sha256"], "Original import receipt differs")
    selected = {"original/"+run_member:run_raw,"original/"+EXPORT:files[EXPORT],
                "original/"+BOOT+"gate_pins.json":pins_raw,
                "original/"+BOOT+"ENDPOINTS.json":endpoint_raw,
                "original/"+source_member:source,"original/"+audit_member:audit,
                "original/"+object_member:obj,"original/"+intake_member:files[intake_member]}
    flags = ["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    cwd = "/home/runner/work/_temp/r64-fourteen-native/lean"
    expected_commands = [
        [compiler,*flags,"-o","/home/runner/work/_temp/r64-fourteen-native/objects/"+object_rel,
         module_rel(MODULE,".lean")],
        [checker,MODULE],
        [compiler,*flags,"Audits/"+MODULE.rsplit(".",1)[1]+".lean"]]
    need(len(run["stages"]) == 3, "Original stage count differs")
    for index, label in enumerate(("compile","official_replay","imported_audit")):
        stage = run["stages"][index]
        need(stage["module"] == MODULE and stage["stage"] == label
             and stage["status"] == "passed" and stage["returncode"] == 0
             and stage["command"] == expected_commands[index] and stage["cwd"] == cwd
             and stage.get("timeout",False) is False and "launch_error" not in stage,
             "Original native stage differs")
        log_member = WORK+"evidence/"+safe_name(stage["log"])
        need(len(files[log_member]) <= MAX_LOG
             and digest(files[log_member]) == stage["log_sha256"],
             "Original log identity differs")
        selected["original/"+log_member] = files[log_member]
        post = stage["postcheck"]
        need(post["status"] == "passed" and post["accepted_import_count"] == 40
             and post["actual_link_count"] == 40 and post["failures"] == []
             and post["mode_failures"] == []
             and post["restored_objects"] == {"status":"passed","count":40}
             and post["new_object_hashes"] == {object_rel:digest(obj)},
             "Original input/mode/object guard differs")
        runtime_guard(post["runtime"], parent_modes)
    need(run["latest_postcheck"] == run["stages"][-1]["postcheck"],
         "Final recorded guard differs")
    axioms = parse_axioms(files[WORK+"evidence/"+run["stages"][-1]["log"]].decode("utf-8"), target)
    need(axioms == result["endpoint_axioms"], "Actual original axiom lists differ")
    selected["provider/run.json"] = run_path.read_bytes()
    selected["provider/artifact.json"] = artifact_path.read_bytes()
    inventory_record = {"schema":1,"outer":outer_rows,"inner":inner_rows,
                        "outer_scan":outer_scan,"inner_scan":inner_scan,
                        "all_member_crc_sha256_bytes_checked":True,
                        "original_modes_are_zip_metadata":True}
    selected["ARCHIVE_INVENTORY.json"] = json_bytes(inventory_record)
    report = {"schema":1,"status":"PASS_DATA_ONLY_ORIGINAL_FOURTEEN_ACCEPTANCE_BYTES",
              "original_run_id":cfg["original_run_id"],"original_job_id":cfg["original_job_id"],
              "original_bootstrap":cfg["original_bootstrap"],"original_attempt":1,
              "original_artifact_id":cfg["original_artifact_id"],
              "outer_actual":identity(outer_raw),"inner_actual":identity(outer[cfg["inner_member"]]),
              "inner_member":cfg["inner_member"],"original_inner_members":len(files),
              "exact_original_export_rows":len(export["members"]),
              "original_bootstrap_files_checked":len(pins["files"]),
              "scope":{"accepted_inputs":40,"new_modules":1,"new_endpoints":3,
                       "original_native_stages":3,"new_native_proof_processes":0},
              "selected_source":identity(source),"selected_audit":identity(audit),
              "selected_object":{**identity(obj),"member":object_member,
                                 "archive_mode":modes[object_member]},
              "original_run_receipt":identity(run_raw),"original_export_record":identity(files[EXPORT]),
              "actual_three_stages":run["stages"],"actual_endpoint_axioms":axioms,
              "literal_type_inventory":endpoints,"accepted_source_rows":source_rows,
              "source_graph":{"nodes":41,"all_project_edges_closed":True,"external":["Std"]},
              "full_runtime_manifest_sha256":RUNTIME_SHA,
              "original35_runtime_unknowns_preserved":True,
              "old_object_binary_scope":"Original40 source bytes and recorded old object identities checked; original old-object roots were omitted from the carrier.",
              "runtime_binary_scope":"Recorded complete7154 runtime guards and manifest checked; runtime binaries are absent and not restored.",
              "original_trace_sha256":None,"original_canonical_replay_key":None,
              "original_peak_memory_bytes":None,
              "custody":{"existing_file_id":cfg["existing_original_file_id"],
                         "original_connector_acquisition_requests":1,
                         "this_authorized_hosted_carrier_read":1,
                         "collector_local_transfers":0,"Library":"PENDING_OFFLINE"},
              "archive_members_executed_or_imported":False,
              "new_native_proof_processes":0,"source_or_ref_mutations":0,
              "new_proof_acceptance_claim":False,"canonical_publication_claim":False}
    selected["AUDIT_REPORT.json"] = json_bytes(report)
    need(len(selected) == cfg["emitted_file_count"] == 15, "Exact output count differs")
    need(set(selected) == set(cfg["emitted_paths"]), "Exact output paths differ")
    selected_modes = {name:modes.get(name[len("original/"):])
                      for name in selected if name.startswith("original/")}
    retained_modes = preserve_selected(out, selected, selected_modes)
    (out/"RETAINED_MODES.json").write_bytes(json_bytes(retained_modes))
    emit_files(selected)
    return 0

if __name__ == "__main__":
    sys.exit(main())
