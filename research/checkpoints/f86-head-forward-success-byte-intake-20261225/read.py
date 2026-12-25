#!/usr/bin/env python3
"""DATA ONLY: validate the one original successful Head/Forward carrier.
Archive members are data. No member is imported, executed, restored, or replayed.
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
MAX_ARCHIVE = 32 * 1024 * 1024
MAX_MEMBERS = 20000
MAX_MEMBER = 32 * 1024 * 1024
MAX_EXPANDED = 512 * 1024 * 1024
MAX_LOG = 1024 * 1024
MAX_EMITTED_BYTES = 16 * 1024 * 1024
CHUNK_BYTES = 24576
BOOT = "r64-k3-bootstrap/"
WORK = "r64-k3-split-head-forward/"
EXPORT = "r64-k3-split-head-forward-export-manifest.json"
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_ROWS_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,
          "cpus":1,"stack_bytes":67108864}
MODULES = ("P196.Direct196Nongrowth.K3NotNineHeadRefinement",
           "P196.Direct196Nongrowth.K3NotNineForwardRefinement")
SCALAR = "P196.Direct196Nongrowth.K3NotNineScalarHeadRefinement"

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

def source_name_from_receipt(path, work):
    parts = PurePosixPath(path).parts
    marker = work.rstrip("/")
    need(parts.count(marker) == 1, "Unexpected original source path")
    return safe_name("/".join(parts[parts.index(marker):]))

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

def verify_export(files, allowed_objects):
    raw = files[EXPORT]
    value = metadata(raw, "Original export manifest")
    need(value.get("schema") == "p196-r64-k3-split-head-forward-evidence-export-v1"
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

def object_guard(value, objects):
    need(value.get("status") == "passed" and value.get("failures") == []
         and value.get("new_object_hashes") == objects,
         "Original selected-object postcheck differs")
    exact_int(value.get("accepted_import_count"), 213, "Original accepted-input count")
    exact_int(value.get("actual_link_count"), 213, "Original object-link count")

def authority_file(packet, cfg, name):
    spec = cfg["authority_files"][name]
    path = packet / safe_name(spec["path"])
    need(path.is_file() and not path.is_symlink(), "Missing regular frozen authority")
    raw = path.read_bytes()
    need(identity(raw) == {"bytes":spec["bytes"],"sha256":spec["sha256"]},
         "Frozen authority identity differs: " + name)
    return raw

def check_sources(files, run, pins):
    specifications = [
        ("original207", 207, WORK+"evidence/imports/intake.json",
         "intake_sha256", "accepted_import_snapshot", "original207_import_count",
         metadata(files[BOOT+pins["closure"]["file"]], "Original207 manifest")["imports"],
         WORK+"evidence/imports/"),
        ("additional5", 5, WORK+"evidence/additional-inputs/intake.json",
         "additional_intake_sha256", "additional_import_snapshot", "additional_import_count",
         metadata(files[BOOT+pins["additional_imports"]["file"]], "Additional5 manifest")["imports"],
         WORK+"evidence/additional-inputs/"),
    ]
    scalar = metadata(files[BOOT+pins["scalar_import"]["file"]], "Scalar manifest")
    need(scalar["module"] == SCALAR and scalar["ready"] is True
         and scalar["trace"] is None and scalar["replay_key"] is None
         and scalar["new_canonical_replay_key"] is None,
         "Original standalone Scalar authority changed")
    scalar_spec = {"module":scalar["module"],"imports":scalar["imports"],
                   "source":scalar["records"]["audit_source"],
                   "object":scalar["records"]["audit_object"],
                   "acceptance_kind":scalar["acceptance_kind"]}
    specifications.append(
        ("scalar1", 1, WORK+"evidence/scalar-input/intake.json",
         "scalar_intake_sha256", "scalar_import_snapshot", "scalar_import_count",
         [scalar_spec], WORK+"evidence/scalar-input/"))
    rows, graph, joined_snapshot, retained_intakes = [], {}, {}, {}
    for group, count, member, receipt_key, snapshot_key, count_key, specs, source_base in specifications:
        raw = files[member]
        intake = metadata(raw, group+" intake")
        need(digest(raw) == run[receipt_key] and intake.get("status") == "passed",
             "Original intake status/hash differs: " + group)
        exact_int(intake.get("native_commands_run"), 0, "Importer executed native tools")
        exact_int(run.get(count_key), count, "Original import subset count differs")
        actual = intake.get("modules")
        need(isinstance(actual, list) and len(actual) == count and len(specs) == count,
             "Original intake module count differs")
        indexed = {r["module"]:r for r in specs}
        need(len(indexed) == count and {r["module"] for r in actual} == set(indexed),
             "Original intake module identities differ")
        snapshot = run[snapshot_key]
        need(isinstance(snapshot, dict) and len(snapshot) == count
             and not set(snapshot) & set(joined_snapshot),
             "Original import snapshots overlap or differ")
        expected_snapshot = {}
        for row in actual:
            module = row["module"]
            need(module not in graph, "Duplicate accepted source")
            spec = indexed[module]
            source_member = source_base + module_rel(module, ".lean")
            need(source_name_from_receipt(row["source_path"], WORK) == source_member,
                 "Original source receipt path differs")
            raw_source = files[source_member]
            need(identity(raw_source) == {"bytes":spec["source"]["bytes"],
                                          "sha256":spec["source"]["sha256"]}
                 and row["source_bytes"] == spec["source"]["bytes"]
                 and row["source_sha256"] == spec["source"]["sha256"],
                 "Original accepted source bytes differ: " + module)
            need(row["imports"] == spec["imports"]
                 and imports(raw_source.decode("utf-8")) == row["imports"],
                 "Original accepted import header differs: " + module)
            rel = module_rel(module, ".olean")
            link = run["accepted_import_links"][rel]
            need(row["object_sha256"] == spec["object"]["sha256"]
                 and row["object_bytes"] == spec["object"]["bytes"]
                 and snapshot[rel] == row["object_sha256"]
                 and link == {"target":row["object_path"],
                              "object_sha256":row["object_sha256"]},
                 "Original recorded object identity differs: " + module)
            if group == "original207":
                need(row["original_acceptance"] == spec["original_acceptance"]
                     and row["source_provider"] == spec["source"]
                     and row["object_provider"] == spec["object"],
                     "Original207 acceptance/source/object metadata changed")
                preserved = row["original_acceptance"]
            elif group == "additional5":
                need(row["original_trace"] == spec["trace"]
                     and row["original_replay_key"] == spec["replay_key"]
                     and row["original_acceptance_kind"] == spec["acceptance_kind"],
                     "Additional original trace/key/null fields changed")
                preserved = {"trace":row["original_trace"],
                             "replay_key":row["original_replay_key"],
                             "acceptance_kind":row["original_acceptance_kind"]}
            else:
                need(row["original_trace"] is None and row["original_replay_key"] is None
                     and row["original_acceptance_kind"] == spec["acceptance_kind"],
                     "Scalar standalone trace/key fields changed")
                preserved = {"trace":None,"replay_key":None,
                             "acceptance_kind":row["original_acceptance_kind"]}
            trace_observation = None
            if "original_trace_path" in row:
                trace_member = source_name_from_receipt(row["original_trace_path"], WORK)
                trace_raw = files[trace_member]
                wanted = row.get("original_trace_sha256")
                if group == "additional5":
                    wanted = spec["trace"]["sha256"]
                    need(len(trace_raw) == spec["trace"]["bytes"], "Original trace size differs")
                need(isinstance(wanted, str) and digest(trace_raw) == wanted,
                     "Original retained trace bytes differ")
                trace_observation = {"member":trace_member, **identity(trace_raw)}
            graph[module] = [n for n in row["imports"] if project(n)]
            expected_snapshot[rel] = row["object_sha256"]
            rows.append({"module":module,"authority_group":group,
                         "source_member":source_member,**identity(raw_source),
                         "recorded_object_sha256":row["object_sha256"],
                         "recorded_object_bytes":row["object_bytes"],
                         "old_object_payload_freshly_read":False,
                         "original_acceptance":preserved,
                         "retained_trace_byte_observation":trace_observation})
        need(snapshot == expected_snapshot, "Original snapshot exact mapping differs")
        if group == "original207":
            need(intake["object_snapshot"] == snapshot and intake["context_conflicts"] == [],
                 "Original207 receipt snapshot/conflicts differ")
        else:
            need(intake["snapshot"] == snapshot, "Original additional/Scalar snapshot differs")
            acceptance_key = ("additional_original_acceptance"
                              if group == "additional5" else "scalar_original_acceptance")
            need(intake["acceptance"] == run[acceptance_key],
                 "Original additional/Scalar acceptance receipt differs")
        joined_snapshot.update(snapshot)
        retained_intakes[group] = {"member":member,**identity(raw)}
    need(len(graph) == len(joined_snapshot) == 213
         and set(joined_snapshot) == set(run["accepted_import_links"]),
         "Original closed 213-input inventory differs")
    return rows, graph, retained_intakes

def verify_graph(graph, targets, files, run, pins):
    for target in targets:
        module = target["module"]
        source = files[WORK+"lean/"+module_rel(module, ".lean")]
        need(module not in graph, "New target already accepted as an input")
        need(imports(source.decode("utf-8")) == target["source_imports"],
             "New target source import header differs")
        graph[module] = [n for n in target["source_imports"] if project(n)]
    expected = metadata(files[BOOT+"EXACT_SOURCE_CLOSURE.json"], "Exact source graph")
    normalized = {n:[d for d in ds if project(d)] for n,ds in expected["graph"].items()}
    need(graph == run["source_graph"] == normalized and len(graph) == 215,
         "Original exact 215-node source graph differs")
    need(expected["targets"] == list(MODULES)
         and set(expected["accepted_import_names"]) == set(graph) - set(MODULES),
         "Original source graph boundary differs")
    exact_int(expected["required_accepted_imports"], 213, "Expected source closure count")
    reached, active = set(), set()
    def walk(module):
        need(module in graph and module not in active, "Missing/cyclic source dependency")
        if module in reached:
            return
        active.add(module)
        for dep in graph[module]:
            walk(dep)
        active.remove(module)
        reached.add(module)
    for module in MODULES:
        walk(module)
    need(reached == set(graph), "Source graph has unreachable accepted imports")
    return {"nodes":215,"accepted_inputs":213,"targets":list(MODULES),
            "all_edges_closed":True,"all_nodes_reachable":True}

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
    need(len(result) == 6, "Original completed job log stage count differs")
    return result

def main():
    need(len(sys.argv) == 6, "Expected packet, original ZIP, run JSON, artifact JSON, output")
    packet, original, run_path, artifact_path, out = map(Path, sys.argv[1:])
    out.mkdir(parents=True, exist_ok=False)
    cfg = read_json(packet / "INPUTS.json")
    need(cfg["enabled"] is True and cfg["new_native_proof_processes"] == 0,
         "Disabled or non-data scope")
    need(os.environ.get("GITHUB_REPOSITORY") == cfg["repository"]
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + cfg["proposed_branch"],
         "Unexpected reader execution context")
    provider_run, artifact = read_json(run_path), read_json(artifact_path)
    need(provider_run["id"] == cfg["original_run_id"]
         and provider_run["run_attempt"] == 1
         and provider_run["head_sha"] == cfg["original_bootstrap"]
         and provider_run["head_branch"] == cfg["original_branch"]
         and provider_run["event"] == "push" and provider_run["status"] == "completed"
         and provider_run["conclusion"] == "success"
         and provider_run["workflow_id"] == cfg["original_workflow_id"],
         "Original successful run identity differs")
    need(artifact["id"] == cfg["original_artifact_id"]
         and artifact["name"] == cfg["original_artifact_name"]
         and artifact["size_in_bytes"] == cfg["outer"]["bytes"]
         and artifact["digest"] == "sha256:" + cfg["outer"]["sha256"]
         and artifact["expired"] is False
         and artifact["workflow_run"]["id"] == cfg["original_run_id"]
         and artifact["workflow_run"]["head_sha"] == cfg["original_bootstrap"],
         "Original artifact metadata differs")
    frozen_jobs = metadata(authority_file(packet, cfg, "provider_jobs"), "Frozen original jobs")
    matches = [j for j in frozen_jobs["jobs"] if j["id"] == cfg["original_job_id"]]
    need(len(matches) == 1 and matches[0]["run_id"] == cfg["original_run_id"]
         and matches[0]["run_attempt"] == 1
         and matches[0]["head_sha"] == cfg["original_bootstrap"]
         and matches[0]["head_branch"] == cfg["original_branch"]
         and matches[0]["status"] == "completed" and matches[0]["conclusion"] == "success",
         "Frozen original completed job differs")
    pins_raw = authority_file(packet, cfg, "gate_pins")
    pins = metadata(pins_raw, "Frozen original gate pins")
    observed_stages = metadata(authority_file(packet, cfg, "observed_stages"),
                               "Frozen observed six native stages")
    expected = metadata(authority_file(packet, cfg, "selected_identities"),
                        "Frozen selected identities")
    need(original_printed_stages(authority_file(packet, cfg, "original_job_log")) == observed_stages,
         "Frozen stage projection differs from the complete original job log")
    need(pins.get("enabled") is True and pins.get("limits") == LIMITS
         and pins.get("new_scope") == {"accepted_inputs":213,"new_modules":2,
                                      "new_endpoints":2,"native_stages":6},
         "Original enabled native scope differs")
    need(tuple(t["module"] for t in pins["targets"]) == MODULES
         and all(len(t["endpoints"]) == 1 for t in pins["targets"])
         and len(observed_stages) == 6 and len(expected["targets"]) == 2,
         "Original target/stage count differs")
    need(original.is_file() and not original.is_symlink(), "Original ZIP is not regular")
    need(original.stat().st_size == cfg["outer"]["bytes"] <= MAX_ARCHIVE,
         "Original ZIP size differs")
    outer_raw = original.read_bytes()
    outer_files, outer_rows, outer_scan = read_archive(outer_raw, cfg["outer"], "outer")
    need(set(outer_files) == {cfg["inner_member"]}, "Outer ZIP exact member differs")
    inner_raw = outer_files[cfg["inner_member"]]
    need(identity(inner_raw) == cfg["inner"], "Original inner ZIP identity differs")
    files, inner_rows, inner_scan = read_archive(inner_raw, cfg["inner"], "inner")
    archive_rows = {row["path"]:row for row in inner_rows}
    objects_expected = {module_rel(t["module"], ".olean"):t["object_sha256"]
                        for t in expected["targets"]}
    allowed_objects = {WORK+"objects/"+name for name in objects_expected}
    export = verify_export(files, allowed_objects)
    need(files[BOOT+"gate_pins.json"] == pins_raw, "Archived original gate pins differ")
    exact_int(len(pins["files"]), 389, "Original operative file pin count differs")
    for name, wanted in pins["files"].items():
        member = BOOT + safe_name(name)
        need(member in files and digest(files[member]) == wanted,
             "Archived original bootstrap pin differs: " + name)
    need(pins["files"]["run_gate.py"] == cfg["original_controller_sha256"]
         and pins["files"]["WORKFLOW.yml"] == cfg["original_workflow_sha256"],
         "Original controller/workflow pin differs")
    need(digest(files[BOOT+"runtime_manifest.json"]) == RUNTIME_SHA,
         "Original full runtime manifest bytes differ")
    run_member = WORK+"evidence/run.json"
    run_raw = files[run_member]
    run = metadata(run_raw, "Original native run")
    need(run.get("status") == "passed"
         and run.get("source_commit") == cfg["original_bootstrap"]
         and run.get("pins_sha256") == digest(pins_raw)
         and run.get("source_ancestry") == pins["source_ancestry"]
         and run.get("canonical_activation") is False
         and "failure" not in run,
         "Original completed controller receipt differs")
    exact_int(run.get("native_processes_started"), 6, "Original native process count differs")
    exact_int(run.get("native_launch_attempts"), 6, "Original native launch count differs")
    exact_int(run.get("version_probes"), 0, "Unexpected original version probe")
    exact_int(run.get("accepted_import_count"), 213, "Original accepted-input count differs")
    need(run.get("stages") == observed_stages,
         "Complete original stage records differ from the observed original job log")
    need(run.get("runtime") == pins["runtime"], "Original runtime identity contract differs")
    parents = runtime_guard(run["runtime_inventory_before_native"])
    source_rows, graph, intake_pins = check_sources(files, run, pins)
    graph_summary = verify_graph(graph, pins["targets"], files, run, pins)
    target_rows = run.get("targets")
    need(isinstance(target_rows, list) and len(target_rows) == 2,
         "Original completed target records differ")
    selected = {"original/"+run_member:run_raw,
                "original/"+EXPORT:files[EXPORT],
                "original/"+BOOT+"gate_pins.json":pins_raw}
    selected_modes = {name:archive_rows[name[len("original/"):]]["archive_mode"]
                      for name in selected}
    for item in intake_pins.values():
        name = item["member"]
        selected["original/"+name] = files[name]
        selected_modes["original/"+name] = archive_rows[name]["archive_mode"]
    new_objects, selected_bindings, audit_results = {}, [], {}
    for index, (target, spec, result) in enumerate(
            zip(pins["targets"], expected["targets"], target_rows)):
        module = target["module"]
        need(spec["module"] == module and spec["source_sha256"] == target["source_sha256"]
             and spec["audit_sha256"] == target["audit_sha256"],
             "Frozen source/audit identities differ")
        short = module.rsplit(".", 1)[1]
        source_member = WORK+"lean/"+module_rel(module, ".lean")
        audit_member = WORK+"lean/Audits/"+short+".lean"
        object_member = WORK+"objects/"+module_rel(module, ".olean")
        source, audit, obj = files[source_member], files[audit_member], files[object_member]
        need(identity(source) == {"bytes":spec["source_bytes"],
                                  "sha256":target["source_sha256"]}
             and source == files[BOOT+target["source_file"]],
             "Selected original source bytes differ")
        need(identity(audit) == {"bytes":spec["audit_bytes"],
                                 "sha256":target["audit_sha256"]}
             and audit == files[BOOT+target["audit_file"]]
             and imports(audit.decode("utf-8")) == target["audit_imports"],
             "Selected original full-type audit bytes/imports differ")
        need(digest(obj) == spec["object_sha256"], "Selected original object bytes differ")
        need(spec["object_bytes"] is None, "Unobserved original object size was prefilled")
        rel = module_rel(module, ".olean")
        new_objects[rel] = digest(obj)
        for offset, stage_name in enumerate(("compile","official_replay","imported_audit")):
            stage = run["stages"][index*3+offset]
            need(stage["module"] == module and stage["stage"] == stage_name
                 and stage["status"] == "passed", "Original stage order/status differs")
            exact_int(stage["returncode"], 0, "Original native stage did not succeed")
            need(stage.get("timeout", False) is False and "launch_error" not in stage,
                 "Original stage timed out or failed to launch")
            log_member = WORK+"evidence/"+short+"."+stage_name+".log"
            need(stage["log"] == short+"."+stage_name+".log", "Original stage log path differs")
            log = files[log_member]
            need(len(log) <= MAX_LOG and digest(log) == stage["log_sha256"],
                 "Original stage log identity differs")
            object_guard(stage["postcheck"], new_objects)
            runtime_guard(stage["postcheck"]["runtime"], parents)
            selected["original/"+log_member] = log
            selected_modes["original/"+log_member] = archive_rows[log_member]["archive_mode"]
        audit_log = files[WORK+"evidence/"+short+".imported_audit.log"]
        audit_text = audit_log.decode("utf-8", errors="strict")
        need(": error:" not in audit_text, "Error in original successful imported audit")
        axioms = parse_axioms(audit_text, target)
        need(result == {"module":module,"status":"passed",
                        "source_sha256":target["source_sha256"],
                        "audit_sha256":target["audit_sha256"],
                        "object_sha256":digest(obj),"endpoint_axioms":axioms},
             "Original complete source/object/type/axiom target binding differs")
        audit_results[module] = axioms
        for name in (source_member, audit_member, object_member):
            selected["original/"+name] = files[name]
            selected_modes["original/"+name] = archive_rows[name]["archive_mode"]
        selected_bindings.append({
            "module":module,"endpoint":target["endpoints"][0],
            "source":{"member":source_member,**identity(source)},
            "full_type_audit":{"member":audit_member,**identity(audit)},
            "object":{"member":object_member,**identity(obj),
                      "archive_mode":archive_rows[object_member]["archive_mode"]},
            "endpoint_axioms":axioms,"original_trace":None,"original_replay_key":None,
            "trace_key_scope":"The original standalone target receipt issued no trace or ledger key."
        })
    need(new_objects == objects_expected, "Original selected object set differs")
    object_guard(run["latest_postcheck"], new_objects)
    runtime_guard(run["latest_postcheck"]["runtime"], parents)
    selected["provider/run.json"] = run_path.read_bytes()
    selected["provider/artifact.json"] = artifact_path.read_bytes()
    inventories = {"schema":1,"outer":outer_rows,"inner":inner_rows,
                   "outer_scan":outer_scan,"inner_scan":inner_scan,
                   "original_modes_are_zip_metadata":True,
                   "all_member_crc_sha256_bytes_checked":True}
    inventory_raw = json_bytes(inventories)
    selected["ARCHIVE_INVENTORY.json"] = inventory_raw
    need(len(selected) == 21, "Unexpected pre-report emitted file scope")
    need(sum(map(len, selected.values())) <= MAX_EMITTED_BYTES,
         "Selected raw output exceeds bounded emission")
    retained_modes = preserve_selected(out, selected, selected_modes)
    report = {
        "schema":1,"status":"PASS_DATA_ONLY_ORIGINAL_HEAD_FORWARD_ACCEPTANCE_BYTES",
        "original_bootstrap":cfg["original_bootstrap"],
        "original_run_id":cfg["original_run_id"],"original_job_id":cfg["original_job_id"],
        "original_attempt":1,"original_artifact_id":cfg["original_artifact_id"],
        "outer_expected":cfg["outer"],"outer_actual":identity(outer_raw),
        "inner_member":cfg["inner_member"],
        "inner_expected":cfg["inner"],"inner_actual":identity(inner_raw),
        "original_run_receipt":identity(run_raw),"original_export_manifest":identity(files[EXPORT]),
        "complete_archive_inventory":identity(inventory_raw),
        "original_inner_members":len(files),"exact_original_export_rows":len(export["members"]),
        "original_bootstrap_files_checked":389,
        "scope":{"accepted_inputs":213,"new_modules":2,"new_endpoints":2,
                 "original_native_stages":6,"new_native_proof_processes":0},
        "actual_selected_source_object_audit_bindings":selected_bindings,
        "actual_six_stages":run["stages"],"actual_endpoint_axioms":audit_results,
        "same_original_objects_at_compile_replay_audit":True,
        "old_input_sources_checked":source_rows,
        "original207_additional5_scalar1_separate":True,
        "original_trace_key_null_metadata_preserved":True,
        "old_object_binary_scope":
            "The 213 source payloads and their original recorded object identities are checked. "
            "Original old-object import roots were excluded by the native export recipe; "
            "no fresh old-object binary validation or context replay is performed.",
        "full_source_graph":graph_summary,"original_intake_receipts":intake_pins,
        "full_runtime_manifest_sha256":RUNTIME_SHA,
        "full_runtime_recorded_guards_verified":True,
        "runtime_binary_scope":
            "The original inventory and recorded full-runtime guards are checked as data. "
            "The native runtime binaries are not present in this carrier and are not restored.",
        "original_resource_limits":LIMITS,"original_peak_memory_bytes":None,
        "peak_memory_scope":"Not recorded by the original native controller.",
        "new_canonical_replay_keys":None,"new_trace_files":None,
        "canonical_registry_or_main_publication_claim":False,
        "archive_members_executed_or_imported":False,
        "new_proof_acceptance_claim":False,
        "original_six_stage_acceptance_revalidated_as_data":True,
        "retained_output_modes":retained_modes,
        "emitted_file_count":22,
        "custody":{"original_connector_acquisition_requests":1,
                  "existing_original_file_id":cfg["existing_original_file_id"],
                  "this_separately_authorized_hosted_carrier_read":1,
                  "collector_completed_local_transfers_before_reader":0,
                  "Library_custody":"pending; this reader does not save to Library"},
        "extractor_network_requests":0,"native_proof_processes_by_reader":0,
        "source_or_ref_mutations":0
    }
    report_raw = json_bytes(report)
    need(sum(map(len, selected.values())) + len(report_raw) <= MAX_EMITTED_BYTES,
         "Complete emitted payload exceeds bounded console scope")
    selected["AUDIT_REPORT.json"] = report_raw
    preserve_selected(out, {"AUDIT_REPORT.json":report_raw}, {})
    emit_files(selected)
    return 0

if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as error:
        failure = {"status":"FAILED_DATA_ONLY_HEAD_FORWARD_INTAKE",
                   "error_type":type(error).__name__,"error":str(error),
                   "native_proof_processes_by_reader":0,"new_acceptance_claim":False}
        if len(sys.argv) == 6:
            target = Path(sys.argv[5])
            target.mkdir(parents=True, exist_ok=True)
            (target/"FAILURE.json").write_bytes(json_bytes(failure))
        print("P196_EVIDENCE_JSON " + json.dumps({"kind":"failure",**failure},
              separators=(",",":")), file=sys.stderr, flush=True)
        raise SystemExit(1)
