#!/usr/bin/env python3
"""Data-only intake for the frozen original Global3/9 gate.

No network, subprocess, Lean, checker, or imported controller execution.
An actual final reviewed packet and an explicit observed-run binding are required.
All output directories must be new. Failed runs never become whole-gate acceptance.
"""
import argparse
import hashlib
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import zipfile

CONTRACT_SHA256 = "8d546f31db852ea96a164bbf1cf5263a35bbdb3b1a14c7af6703c77eb2f60b82"
PROVIDER_KINDS = {"repository_file", "artifact", "archive_member", "nested_archive"}
RUNTIME_PARENTS = {
    "runtime/checker", "runtime/toolchain", "runtime/system-libraries",
    "runtime/system-libraries/usr", "runtime/system-libraries/usr/lib",
    "runtime/system-libraries/usr/lib/x86_64-linux-gnu",
}


class EvidenceError(RuntimeError):
    pass


def require(condition, message):
    if not condition:
        raise EvidenceError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def exact_int(value, expected=None):
    return type(value) is int and (expected is None or value == expected)


def unique_pairs(items):
    out = {}
    for key, value in items:
        require(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_pairs)


def relative(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "Invalid relative evidence path")
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and p.as_posix() == name,
            "Noncanonical evidence path: " + name)
    return name


def file_identity(path):
    p = Path(path)
    require(p.is_file() and not p.is_symlink(), "Missing regular file: " + str(p))
    with p.open("rb") as stream:
        value = hashlib.file_digest(stream, "sha256").hexdigest()
    return {"path": str(p.resolve()), "bytes": p.stat().st_size, "sha256": value}


def match(raw, expected, label):
    require(sha(raw) == expected["sha256"], label + ": SHA256 mismatch")
    if "bytes" in expected:
        require(len(raw) == expected["bytes"], label + ": size mismatch")


def canonical_sha(value):
    return sha(json.dumps(value, sort_keys=True, separators=(",", ":")).encode())


def checked_archive(raw):
    z = zipfile.ZipFile(io.BytesIO(raw))
    infos = z.infolist()
    require(len(infos) == len({x.filename for x in infos}), "Duplicate ZIP member")
    for entry in infos:
        relative(entry.filename)
        require(not entry.is_dir(), "Unexpected directory ZIP member")
        require(stat.S_IFMT(entry.external_attr >> 16) in (0, stat.S_IFREG),
                "Symlink or special ZIP member")
    return z


def walk_providers(value, pointer=""):
    if isinstance(value, dict):
        if value.get("kind") in PROVIDER_KINDS:
            yield pointer, value
            return
        for key, child in value.items():
            yield from walk_providers(child, pointer + "/" + key.replace("~", "~0").replace("/", "~1"))
    elif isinstance(value, list):
        for index, child in enumerate(value):
            yield from walk_providers(child, pointer + "/" + str(index))


def contains(value, expected):
    if value == expected:
        return True
    children = value.values() if isinstance(value, dict) else value if isinstance(value, list) else ()
    return any(contains(child, expected) for child in children)


def project(name):
    return name.startswith(("P196.", "P196Research13."))


def module_path(name, suffix):
    require(isinstance(name, str) and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+", name),
            "Invalid module name")
    return name.replace(".", "/") + suffix


def source_imports(raw):
    text = raw.decode("utf-8-sig")
    masked, depth, quoted, i = [], 0, False, 0
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1; masked.extend("  "); i += 2
            elif pair == "-/":
                depth -= 1; masked.extend("  "); i += 2
            else:
                masked.append("\n" if text[i] == "\n" else " "); i += 1
        elif quoted:
            if text[i] == "\\" and i + 1 < len(text):
                masked.extend("  "); i += 2
            elif text[i] == '"':
                quoted = False; masked.append(" "); i += 1
            else:
                masked.append("\n" if text[i] == "\n" else " "); i += 1
        elif pair == "/-":
            depth = 1; masked.extend("  "); i += 2
        elif pair == "--":
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            masked.extend(" " * (end - i)); i = end
        elif text[i] == '"':
            quoted = True; masked.append(" "); i += 1
        else:
            masked.append(text[i]); i += 1
    require(not depth and not quoted, "Unterminated original source comment/string")
    result = []
    for line in "".join(masked).splitlines():
        found = re.match(r"^[ \t]*import[ \t]+(.+?)\s*$", line)
        if found:
            result.extend(found.group(1).split())
    return result


def parse_axioms(raw, target, allowed):
    text = raw.decode("utf-8")
    result = {}
    for endpoint in target["endpoints"]:
        aliases = {endpoint, target["audit_print_names"][endpoint]}
        names = "|".join(re.escape("'" + name + "'") for name in sorted(aliases))
        pattern = r"(?:" + names + r") (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        hits = list(re.finditer(pattern, text))
        require(len(hits) == 1, "Missing or duplicate actual axiom report: " + endpoint)
        axioms = [x.strip() for x in (hits[0].group(1) or "").split(",") if x.strip()]
        require(not (set(axioms) - set(allowed)), "Forbidden actual axioms: " + endpoint)
        result[endpoint] = axioms
    reports = re.findall(r"'[^']+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", text)
    require(len(reports) == len(target["endpoints"]), "Unexpected extra axiom report")
    return result


def runtime_state(row, contract, parents=None):
    require(row.get("status") == "passed", "Actual runtime guard did not pass")
    require(row.get("manifest_sha256") == contract["runtime"]["inventory"]["sha256"],
            "Runtime manifest identity differs")
    for key, count in [("declared_records", 5145), ("actual_entries", 5151), ("declared_regular_files", 4672)]:
        require(exact_int(row.get(key), count), "Runtime count differs: " + key)
    require(row.get("expected_records_sha256") == row.get("actual_records_sha256") == contract["runtime_records_sha256"],
            "Full runtime record representation differs")
    require(row.get("missing") == row.get("extra") == row.get("changed") == [], "Runtime mutated")
    actual = row.get("hydrator_parent_directories", {})
    require(set(actual) == RUNTIME_PARENTS, "Six runtime parent directories differ")
    for name, entry in actual.items():
        require(set(entry) == {"path", "type", "mode"} and entry["path"] == name
                and entry["type"] == "directory" and exact_int(entry["mode"]), "Runtime parent representation differs")
    if parents is not None:
        require(actual == parents, "Runtime parent modes changed")
    return actual


def object_state(row, objects, contract, parents=None, permitted_failures=(), with_runtime=True):
    require(exact_int(row.get("accepted_import_count"), 207)
            and exact_int(row.get("actual_link_count"), 207), "Global import/link count differs")
    require(row.get("new_object_hashes") == objects, "Actual new-object snapshot differs")
    failures = row.get("failures")
    require(isinstance(failures, list) and set(failures) <= set(permitted_failures), "Source/object/link guard failed")
    require(row.get("status") == ("failed" if failures else "passed"), "Guard status disagrees with failures")
    if with_runtime:
        require("runtime" in row, "Complete runtime postcheck is missing")
        return runtime_state(row["runtime"], contract, parents)
    return parents


class ActualArchive:
    def __init__(self, raw):
        self.zip = checked_archive(raw)
        self.names = set(self.zip.namelist())
        self.seen = set()

    def read(self, name):
        relative(name)
        require(name in self.names, "Missing actual evidence member: " + name)
        self.seen.add(name)
        return self.zip.read(name)

    def obj(self, name):
        return parse(self.read(name))

    def optional(self, name):
        return self.read(name) if name in self.names else None


def packet_inventory(root):
    result = {}
    for path in sorted(root.rglob("*")):
        require(not path.is_symlink(), "Linked reviewed packet entry")
        if path.is_file():
            name = path.relative_to(root).as_posix()
            require("__pycache__" not in path.parts and path.suffix not in (".pyc", ".pyo", ".olean", ".ilean"),
                    "Packet directory is not the exact published source packet")
            raw = path.read_bytes()
            result[name] = {"bytes": len(raw), "sha256": sha(raw)}
    return result


def load_inputs(args):
    c_raw = args.contract.read_bytes()
    require(sha(c_raw) == CONTRACT_SHA256, "Original3/9 evidence contract changed")
    contract = parse(c_raw)
    binding = parse(args.run_binding.read_bytes())
    require(binding.get("schema") == "p196-r71-global-actual-run-binding-v1", "Actual run binding schema differs")
    require(exact_int(binding.get("actual_run_id")) and binding["actual_run_id"] > 0
            and exact_int(binding.get("run_attempt")) and binding["run_attempt"] > 0,
            "An actual positive run ID and attempt are required")
    require(re.fullmatch(r"[0-9a-f]{40}", binding.get("source_commit") or ""), "Actual source commit is unbound")
    for name in ("pins_sha256", "packet_inventory_sha256", "active_workflow_sha256"):
        require(re.fullmatch(r"[0-9a-f]{64}", binding.get(name) or ""), "Actual binding absent: " + name)
    require(binding.get("expected_outcome") in ("success", "failure"), "Expected actual outcome is unbound")
    for name in ("workflow_path", "workflow_name", "publisher_branch", "event"):
        require(isinstance(binding.get(name), str) and binding[name], "Actual identity absent: " + name)
    require(binding["event"] == "push", "Unexpected launch event")
    match(args.active_workflow.read_bytes(), {"sha256": binding["active_workflow_sha256"]}, "Reviewed active workflow")
    inventory = packet_inventory(args.packet)
    require(canonical_sha(inventory) == binding["packet_inventory_sha256"], "Actual reviewed packet inventory differs")
    p_raw = (args.packet / "gate_pins.json").read_bytes()
    match(p_raw, {"sha256": binding["pins_sha256"]}, "Actual final gate pins")
    pins = parse(p_raw)
    require(pins.get("enabled") is True and pins.get("schema") == 1
            and pins.get("toolchain") == "leanprover/lean4:v4.19.0", "Final gate is disabled or mismatched")
    require(pins["targets"] == contract["targets"] and pins["source_ancestry"] == contract["source_ancestry"],
            "Original three source/audit/type contracts changed")
    require(pins["runtime"] == contract["runtime"], "Original runtime pins changed")
    for name, expected in pins["files"].items():
        relative(name)
        require(inventory.get(name, {}).get("sha256") == expected, "Final packet input pin differs: " + name)
    for name, field in [("run_gate.py", "controller_sha256"), ("restore_imports.py", "restorer_sha256"),
                        ("consumer_runtime_hydrate.py", "hydrator_sha256")]:
        require(pins["files"][name] == contract[field], "Reviewed executable helper changed: " + name)
    for target in contract["targets"]:
        for kind in ("source", "audit"):
            require(inventory[target[kind + "_file"]]["sha256"] == target[kind + "_sha256"], "Original source/audit bytes changed")
        require((args.packet / target["audit_file"]).read_text() == contract["original_audit_texts"][target["module"]],
                "Original complete expected-type audit changed")
    for field in ("closure", "dependency_bindings"):
        spec = pins[field]
        require(pins["files"].get(spec["file"]) == spec["sha256"] == inventory[spec["file"]]["sha256"],
                "Final closure/dependency descriptor is not pinned")
    manifest = parse((args.packet / pins["closure"]["file"]).read_bytes())
    groups = parse((args.packet / pins["dependency_bindings"]["file"]).read_bytes())
    require(pins["context_conflicts"] == [] and manifest.get("enabled") is True
            and manifest.get("pending_roots") == [] and manifest.get("context_conflicts") == [],
            "Final old-import closure remains pending")
    require(exact_int(pins["closure"]["expected_import_count"], 207)
            and exact_int(manifest.get("expected_import_count"), 207)
            and len(manifest.get("imports", [])) == 207, "Actual final207 imports are missing")
    require(groups.get("enabled") is True and groups.get("status") == "original_acceptances_bound"
            and set(groups["groups"]) == set(contract["required_dependency_groups"]), "Original dependency acceptance is incomplete")
    require(all(g.get("status") == "accepted" and g.get("scope") == "original_acceptance"
                and g.get("modules") for g in groups["groups"].values()), "A dependency group remains unaccepted")
    cc = groups["context_compatibility"]
    require(cc.get("status") == "accepted_same_object_context" and cc.get("unresolved_conflicts") == []
            and cc["acceptance_receipt"]["sha256"] == contract["compatibility_receipt_sha256"]
            and cc["independent_review"]["sha256"] == contract["compatibility_review_sha256"]
            and cc["expected_selected_modules"] == contract["compatibility_selection"], "Original compatibility binding differs")
    return contract, binding, inventory, pins, manifest, groups


def verify_metadata(args, binding, contract, observed):
    metadata = {}
    for key, name in [("run", "run-metadata.json"), ("jobs", "jobs-metadata.json"), ("artifacts", "artifacts-metadata.json")]:
        raw = (args.actual / name).read_bytes()
        (observed / name).write_bytes(raw)
        metadata[key] = parse(raw)
    job_log = args.actual / "original-job.log"
    require(job_log.is_file() and not job_log.is_symlink(), "Original actual job log is missing")
    (observed / job_log.name).write_bytes(job_log.read_bytes())
    run = metadata["run"]
    jobs = metadata["jobs"].get("jobs", [metadata["jobs"]])
    artifacts = metadata["artifacts"].get("artifacts", [metadata["artifacts"]])
    require(len(jobs) == len(artifacts) == 1, "Expected exactly one actual job and artifact")
    job, artifact = jobs[0], artifacts[0]
    require(run.get("id") == binding["actual_run_id"] and run.get("run_attempt") == binding["run_attempt"]
            and run.get("head_sha") == binding["source_commit"], "Actual run/attempt/source differs")
    require(run.get("path", "").split("@")[0] == binding["workflow_path"]
            and run.get("name") == binding["workflow_name"] and run.get("head_branch") == binding["publisher_branch"]
            and run.get("event") == binding["event"], "Actual workflow identity differs")
    require(run.get("status") == job.get("status") == "completed" and job.get("run_id") == run["id"],
            "Actual job/run is not completed or does not match")
    require(run.get("conclusion") == job.get("conclusion") == binding["expected_outcome"],
            "Actual run/job conclusion differs from the explicit observed binding")
    if job.get("head_sha") is not None:
        require(job["head_sha"] == run["head_sha"], "Job source commit differs")
    ar = artifact.get("workflow_run", {})
    require(ar.get("id") == run["id"] and ar.get("head_sha") == run["head_sha"]
            and ar.get("head_branch") == run["head_branch"], "Artifact run/source differs")
    expected_name = contract["layout"]["artifact_name_prefix"] + "-" + str(run["id"]) + "-" + str(run["run_attempt"])
    require(artifact.get("name") == expected_name, "Artifact name/attempt differs")
    original = args.actual / "original-artifact.zip"
    identity = file_identity(original)
    require(artifact.get("digest") == "sha256:" + identity["sha256"]
            and artifact.get("size_in_bytes") == identity["bytes"], "Original archive differs from actual artifact metadata")
    outer = checked_archive(original.read_bytes())
    require(outer.namelist() == [contract["layout"]["inner_zip_name"]], "Original outer artifact structure differs")
    inner = outer.read(contract["layout"]["inner_zip_name"])
    return run, job, artifact, identity, inner


def verify_export(archive, contract, binding, packet_files):
    layout = contract["layout"]
    export = archive.obj(layout["export_manifest"])
    require(export.get("schema") == "p196-r71-global-original-evidence-export-v1", "Evidence export schema differs")
    require(export.get("job_status") == binding["expected_outcome"], "Export-time job status differs")
    for key in ("old_import_roots_exported", "provider_cache_exported", "runtime_binary_archive_exported"):
        require(export.get(key) is False, "Unexpected archive export scope: " + key)
    allowed = sorted(layout["work_prefix"] + "objects/" + module_path(t["module"], ".olean") for t in contract["targets"])
    require(export.get("allowed_new_objects") == allowed, "New-object export scope differs")
    members = export.get("members")
    require(isinstance(members, dict) and set(members) | {layout["export_manifest"]} == archive.names,
            "Complete export manifest/member set differs")
    for name, spec in members.items():
        match(archive.zip.read(name), spec, "Actual exported member " + name)
        require(not name.endswith((".olean", ".ilean")) or name in allowed, "Old/unexpected object payload exported")
        require(not name.startswith(("r71-global39-imports/", "r71-global39-cache/")), "Old import/cache root exported")
    for item in export.get("omitted_regular_files", []):
        name = relative(item["path"])
        require(item.get("reason") == "python_cache"
                and ("__pycache__" in PurePosixPath(name).parts or name.endswith((".pyc", ".pyo"))),
                "An unexpected regular object was omitted from the evidence")
    actual_bootstrap = {name[len(layout["bootstrap_prefix"]):] for name in archive.names if name.startswith(layout["bootstrap_prefix"])}
    require(actual_bootstrap == set(packet_files), "Published packet and exported bootstrap membership differ")
    for name, spec in packet_files.items():
        match(archive.read(layout["bootstrap_prefix"] + name), spec, "Original bootstrap file " + name)
    return export


def verify_runtime_export(archive, contract):
    rt = contract["runtime_export"]
    raw = archive.read("runtime-evidence/runtime_manifest.json")
    require(sha(raw) == rt["manifest_sha256"], "Original runtime manifest changed")
    require(raw == archive.read(contract["layout"]["bootstrap_prefix"] + "runtime_manifest.json"), "Bootstrap/runtime inventory mismatch")
    inventory = parse(raw)
    rows = {x["path"]: x for x in inventory["files"]}
    require(len(rows) == len(inventory["files"]) == 5145, "Original complete runtime record count differs")
    fields = {"file": {"path", "type", "bytes", "mode", "sha256", "source"},
              "directory": {"path", "type", "mode", "source"},
              "symlink": {"path", "type", "source", "source_target", "target"}}
    require(all(set(row) == fields[row["type"]] for row in rows.values()), "Runtime representation field set differs")
    require(canonical_sha(rows) == contract["runtime_records_sha256"], "Original complete runtime record digest differs")
    require({kind: sum(row["type"] == kind for row in rows.values()) for kind in fields}
            == {"file": 4672, "directory": 461, "symlink": 12}, "Runtime kind counts differ")
    eraw = archive.read("runtime-evidence/export_receipt.json")
    require(sha(eraw) == rt["export_receipt_sha256"], "Original runtime receipt differs")
    export = parse(eraw)
    require(export["status"] == "PASS_TOOL_EXPORT" and export["bundle_sha256"] == rt["bundle_sha256"]
            and export["bundle_bytes"] == rt["bundle_bytes"] and export["manifest_sha256"] == rt["manifest_sha256"],
            "Original runtime bundle binding differs")
    outcomes = archive.obj("runtime-evidence/job_outcomes.json")
    require(outcomes["run_id"] == str(rt["run_id"]) and outcomes["commit"] == "f4f212529c90473e67ab365a992af37a9d9d5df9"
            and outcomes["outcomes"]["PACKAGE_OUTCOME"] == "success"
            and outcomes["outcomes"]["CATALOG_OUTCOME"] == "failure", "Original runtime outcome provenance changed")
    hydration = archive.obj("r71-runtime-hydration.json")
    expected = {
        "status": "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH", "artifact_id": rt["artifact_id"],
        "workflow_run": rt["run_id"], "artifact_sha256": rt["artifact_sha256"], "bundle_sha256": rt["bundle_sha256"],
        "manifest_sha256": rt["manifest_sha256"], "export_receipt_sha256": rt["export_receipt_sha256"],
        "destination": "/workspace/scratch/ffba608bf883/native_runtime", "records_verified": 5145,
        "regular_files_verified": 4672, "native_processes_launched": 0, "runtime_builds": 0,
        "p196_compilations": 0, "p196_replays": 0, "proof_acceptance_credit": 0,
        "source_workflow_catalogue_failure_preserved": True,
    }
    require(all(hydration.get(k) == v for k, v in expected.items()) and hydration["source_workflow_outcomes"] == outcomes,
            "Actual runtime hydration receipt differs")
    require(parse(archive.read("r71-runtime-hydration.log").strip()) == hydration, "Runtime hydration stdout/receipt differ")
    status = archive.obj("r71-runtime-bootstrap-status.json")
    require(status.get("status") == "passed" and exact_int(status.get("parent_exit"), 0)
            and exact_int(status.get("download_exit"), 0) and exact_int(status.get("hydration_exit"), 0)
            and exact_int(status.get("native_processes_started"), 0), "Actual runtime bootstrap did not pass")
    require(set(status["files"]) == {"r71-runtime-original.zip", "r71-runtime-parent.log", "r71-runtime-download.log", "r71-runtime-hydration.log"},
            "Runtime bootstrap file set differs")
    for name, spec in status["files"].items():
        if name == "r71-runtime-original.zip":
            require(spec == {"bytes": rt["artifact_bytes"], "sha256": rt["artifact_sha256"]}, "Original runtime download binding differs")
        else:
            match(archive.read(name), spec, "Actual runtime bootstrap log " + name)
    return {"records": 5145, "parent_directories": 6, "original_outcomes_preserved": True}


def verify_imports(archive, contract, pins, manifest, bindings, receipt, work, import_root):
    prefix = contract["layout"]["work_prefix"] + "evidence/imports/"
    iraw = archive.read(prefix + "intake.json")
    intake = parse(iraw)
    require(receipt.get("intake_sha256") == sha(iraw), "Actual import-intake hash differs")
    require(intake.get("schema") == "p196-r71-import-intake-v1" and intake.get("status") == "passed"
            and exact_int(intake.get("native_commands_run"), 0) and intake.get("context_conflicts") == [],
            "Old-import restoration did not pass without native work")
    require(intake["manifest_sha256"] == pins["closure"]["sha256"], "Actual final207 manifest differs")
    expected_manifest = archive.read(contract["layout"]["bootstrap_prefix"] + pins["closure"]["file"])
    require(archive.read(prefix + "accepted_imports.json") == expected_manifest, "Preserved import manifest changed")
    indexed = {row["module"]: row for row in manifest["imports"]}
    require(len(indexed) == 207 and len(intake["modules"]) == 207, "Final207 identity count differs")
    require([row["module"] for row in intake["modules"]] == [row["module"] for row in manifest["imports"]],
            "Original dependency row order differs")
    snapshot = {module_path(name, ".olean"): row["object"]["sha256"] for name, row in indexed.items()}
    require(intake.get("object_snapshot") == receipt.get("accepted_import_snapshot") == snapshot,
            "Complete original object snapshot differs")
    require(exact_int(receipt.get("accepted_import_count"), 207), "Recorded old-import count differs")
    expected_links = {name: {"target": str(import_root / name), "object_sha256": value} for name, value in snapshot.items()}
    require(receipt.get("accepted_import_links") == expected_links, "Actual original object links/targets differ")
    graph = {}
    for item in intake["modules"]:
        name, row = item["module"], indexed[item["module"]]
        require(item["source_provider"] == row["source"] and item["object_provider"] == row["object"]
                and item["original_acceptance"] == row["original_acceptance"] and item["imports"] == row["imports"],
                "Original provider/acceptance provenance changed: " + name)
        for role in ("source", "object"):
            require(item[role + "_sha256"] == row[role]["sha256"] and item[role + "_bytes"] == row[role]["bytes"],
                    "Original source/object identity differs: " + name)
        require(item["object_path"] == str(import_root / module_path(name, ".olean"))
                and item["source_path"] == str(work / "evidence" / "imports" / module_path(name, ".lean")),
                "Original source/object literal path differs: " + name)
        source = archive.read(prefix + module_path(name, ".lean"))
        match(source, row["source"], "Original imported source " + name)
        require(source_imports(source) == row["imports"], "Original full import header differs: " + name)
        graph[name] = [d for d in row["imports"] if project(d)]
    records = {}
    require(len(intake["records"]) == len(manifest["records"]), "Original acceptance-record count differs")
    for item, spec in zip(intake["records"], manifest["records"]):
        name = "original-records/" + spec["id"] + ".json"
        raw = archive.read(prefix + name)
        match(raw, spec, "Original acceptance record")
        require(item["id"] == item["sha256"] == spec["id"] == spec["sha256"] and item["provider"] == spec
                and item["path"] == str(work / "evidence" / "imports" / name), "Acceptance record locator differs")
        require(spec["id"] not in records, "Duplicate original acceptance-record identity")
        records[spec["id"]] = parse(raw)
    for name, row in indexed.items():
        original = row["original_acceptance"]
        if "record_sha256" in original:
            require(original["record_sha256"] in records
                    and contains(records[original["record_sha256"]], original["record_module_entry"]),
                    "Original module binding absent from preserved raw record: " + name)
    specs = [(pointer, spec) for pointer, spec in walk_providers(manifest)
             if not (pointer.startswith("/providers/") or pointer.startswith("/records/")
                     or re.fullmatch(r"/imports/[0-9]+/(source|object)", pointer))]
    require(len(specs) == len(intake["receipts"]), "Original raw receipt/trace count differs")
    for item, (pointer, spec) in zip(intake["receipts"], specs):
        name = "original-receipts/" + spec["sha256"] + ".bin"
        raw = archive.read(prefix + name)
        match(raw, spec, "Original raw receipt/trace")
        require(item["manifest_pointer"] == pointer and item["provider"] == spec
                and item["sha256"] == spec["sha256"] and item["bytes"] == len(raw)
                and item["path"] == str(work / "evidence" / "imports" / name), "Original raw receipt locator differs")
    for group in bindings["groups"].values():
        require(set(group["modules"]) <= set(indexed), "Accepted group is absent from restored closure")
        for field in ("original_receipt", "independent_review"):
            match(archive.read(prefix + relative(group[field]["file"])), group[field], "Pinned original group " + field)
    cc = bindings["context_compatibility"]
    for spec in cc["records"]:
        match(archive.read(prefix + relative(spec["file"])), spec, "Original compatibility evidence")
    compat = archive.obj(prefix + cc["acceptance_receipt"]["file"])
    review = archive.obj(prefix + cc["independent_review"]["file"])
    require(compat.get("status") == "passed" and review.get("compatibility_accepted") is True
            and review.get("run_receipt_sha256") == contract["compatibility_receipt_sha256"],
            "Genuine original compatibility acceptance is absent")
    selected_sources = {x["module"]: x["source_sha256"] for x in contract["compatibility_selection"]}
    selected_objects = {module_path(x["module"], ".olean"): x["object_sha256"] for x in contract["compatibility_selection"]}
    selected_graph = {x["module"]: [d for d in x["imports"] if project(d)] for x in contract["compatibility_selection"]}
    require(all(indexed[x["module"]]["source"]["sha256"] == x["source_sha256"]
                and indexed[x["module"]]["object"]["sha256"] == x["object_sha256"]
                and indexed[x["module"]]["imports"] == x["imports"] for x in contract["compatibility_selection"]),
            "Actual restored closure differs from the accepted seven-input context")
    summary = receipt.get("compatibility_binding", {})
    require(summary == {
        "status": "passed", "original_receipt_sha256": contract["compatibility_receipt_sha256"],
        "independent_review_sha256": contract["compatibility_review_sha256"],
        "original_source_commit": "5ed6d1cd1f5301666c571dac19234bedafa77132", "original_run_id": 51678517819,
        "original_job_id": 159747960743, "original_artifact_id": 17806625378,
        "restored_import_count": 207, "selected_source_hashes": selected_sources,
        "selected_object_hashes": selected_objects, "selected_project_graph": selected_graph,
        "original_replay_stages": contract["compatibility_targets"], "old_source_compilations": 0,
        "new_theorem_credit": 0, "canonical_key_updates": 0,
    }, "Actual controller compatibility summary differs from original evidence")
    for target in contract["targets"]:
        require(target["module"] not in indexed, "A new Global target was reused as an old accepted object")
        require(not any(name.startswith(target["module"] + ".") for name in indexed), "Additional old checker-prefix target")
        graph[target["module"]] = [d for d in target["source_imports"] if project(d)]
    reached, active = set(), set()
    def visit(name):
        if name in reached:
            return
        require(name in graph and name not in active, "Missing or cyclic source dependency")
        active.add(name)
        for child in graph[name]:
            visit(child)
        active.remove(name); reached.add(name)
    for target in contract["targets"]:
        visit(target["module"])
    require(reached == set(graph) and len(reached) == 210 and receipt.get("source_graph") == graph,
            "Actual source dependency graph is not the exact final closure")
    return snapshot, {"original_source_count": 207, "original_record_count": len(records),
                      "raw_receipt_trace_entries": len(specs), "complete_source_graph_nodes": 210}


def verify_stages(archive, contract, receipt, work, object_root, binding):
    prefix = contract["layout"]["work_prefix"]
    source_root = work / "lean"
    expected_order = []
    for target in contract["targets"]:
        name = target["module"]
        source = archive.read(prefix + "lean/" + module_path(name, ".lean"))
        audit_name = "Audits/" + name.split(".")[-1] + ".lean"
        audit = archive.read(prefix + "lean/" + audit_name)
        match(source, {"sha256": target["source_sha256"]}, "Actual original target source")
        match(audit, {"sha256": target["audit_sha256"]}, "Actual original imported audit")
        require(source_imports(source) == target["source_imports"] and source_imports(audit) == target["audit_imports"],
                "Original target/audit import headers differ")
        require(audit.decode() == contract["original_audit_texts"][name], "Original fully expanded audit differs")
        commands = {
            "compile": [contract["compiler_path"], *contract["strict_compiler_flags"], "-o",
                        str(object_root / module_path(name, ".olean")), module_path(name, ".lean")],
            "official_replay": [contract["checker_path"], name],
            "imported_audit": [contract["compiler_path"], *contract["strict_compiler_flags"], audit_name],
        }
        for kind in ("compile", "official_replay", "imported_audit"):
            expected_order.append((target, kind, commands[kind]))
    stages = receipt.get("stages")
    require(isinstance(stages, list) and len(stages) <= 9, "Unexpected Global native stage count")
    require(exact_int(receipt.get("native_launch_attempts"), len(stages)), "Actual native launch count differs")
    require(exact_int(receipt.get("version_probes"), 0), "Unreviewed native version probe")
    parents = runtime_state(receipt["runtime_inventory_before_native"], contract)
    objects, stage_logs, stage_summaries = {}, {}, []
    native_started, failed_index, partial_object = 0, None, None
    for index, (stage, (target, kind, command)) in enumerate(zip(stages, expected_order)):
        name = target["module"]
        relative_object = module_path(name, ".olean")
        log = name.split(".")[-1] + "." + kind + ".log"
        require(stage.get("module") == name and stage.get("stage") == kind and stage.get("command") == command
                and stage.get("cwd") == str(source_root) and stage.get("log") == log,
                "Strict actual compiler/checker/audit argv, order, or cwd differs")
        require(failed_index is None, "Native execution continued after an actual failed stage")
        raw_log = archive.read(prefix + "evidence/" + log)
        require(sha(raw_log) == stage.get("log_sha256"), "Actual stage log digest differs")
        seconds = stage.get("seconds")
        require(type(seconds) in (int, float) and math.isfinite(seconds) and seconds >= 0, "Invalid actual stage timing")
        rc = stage.get("returncode")
        if stage.get("status") == "launch_failed":
            require(rc is None and isinstance(stage.get("launch_error"), str)
                    and index == len(stages) - 1, "Unbound or nonterminal launch failure")
            failed_index = index
        else:
            native_started += 1
            require(exact_int(rc), "Native exit status must be an actual integer")
            require(stage.get("status") == ("passed" if rc == 0 else "failed"), "Actual exit/status disagree")
            require("launch_error" not in stage, "Native stage also claims launch failure")
            if rc == 0:
                require(stage.get("timeout", False) is False, "Passed stage claims a timeout")
                if kind == "compile":
                    require(relative_object not in objects, "A fresh target was compiled more than once")
                    raw_object = archive.read(prefix + "objects/" + relative_object)
                    objects[relative_object] = sha(raw_object)
            else:
                require(index == len(stages) - 1, "Nonterminal failed native stage")
                failed_index = index
                if kind == "compile" and prefix + "objects/" + relative_object in archive.names:
                    raw_partial = archive.read(prefix + "objects/" + relative_object)
                    partial_object = {"module": name, "path": relative_object, "bytes": len(raw_partial),
                                      "sha256": sha(raw_partial), "acceptance": False}
            require("postcheck" in stage, "Actual stage source/object/link/runtime postcheck is missing")
            parents = object_state(stage["postcheck"], objects, contract, parents)
        stage_logs[(name, kind)] = raw_log
        stage_summaries.append({"module": name, "stage": kind, "returncode": rc,
                                "seconds": seconds, "log_sha256": sha(raw_log), "log_bytes": len(raw_log),
                                "status": stage["status"]})
    require(exact_int(receipt.get("native_processes_started"), native_started), "Started-native counter differs")
    parents = object_state(receipt["latest_postcheck"], objects, contract, parents)
    if binding["expected_outcome"] == "failure":
        require(receipt.get("status") == "failed" and isinstance(receipt.get("failure"), str)
                and receipt["failure"], "Actual failed run lacks its original controller failure")
        allowed = ["unexpected-entry:" + partial_object["path"]] if partial_object else []
        object_state(receipt["failure_postcheck"], objects, contract, parents,
                     permitted_failures=allowed, with_runtime=False)
        parents = runtime_state(receipt["failure_runtime_postcheck"], contract, parents)
    else:
        require(receipt.get("status") == "passed" and "failure" not in receipt
                and len(stages) == native_started == 9 and failed_index is None, "Whole Global gate did not pass all nine stages")
    expected_objects = {prefix + "objects/" + name for name in objects}
    if partial_object:
        expected_objects.add(prefix + "objects/" + partial_object["path"])
    actual_objects = {name for name in archive.names if name.startswith(prefix + "objects/")}
    require(actual_objects == expected_objects, "Unexpected, missing, or unreached target object was exported")
    completed, audit_errors = [], {}
    recorded = receipt.get("targets")
    require(isinstance(recorded, list) and len(recorded) <= 3, "Actual completed-target records differ")
    for i, target in enumerate(contract["targets"]):
        triple = stages[3 * i:3 * i + 3]
        if len(triple) != 3 or not all(s.get("status") == "passed" and exact_int(s.get("returncode"), 0) for s in triple):
            break
        try:
            axioms = parse_axioms(stage_logs[(target["module"], "imported_audit")], target, contract["allowed_axioms"])
        except EvidenceError as exc:
            audit_errors[target["module"]] = str(exc)
            break
        if i >= len(recorded):
            break
        target_hash = objects[module_path(target["module"], ".olean")]
        expected = {"module": target["module"], "status": "passed", "source_sha256": target["source_sha256"],
                    "audit_sha256": target["audit_sha256"], "object_sha256": target_hash, "endpoint_axioms": axioms}
        require(recorded[i] == expected, "Recorded target acceptance differs from actual three-stage evidence")
        completed.append(expected)
    require(len(recorded) == len(completed), "A recorded target lacks complete same-object replay/type/axiom evidence")
    if binding["expected_outcome"] == "success":
        require(len(completed) == 3 and not audit_errors, "Whole gate lacks all original nine verified endpoints")
    states = []
    for i, target in enumerate(contract["targets"]):
        triple = stages[3 * i:3 * i + 3]
        if i < len(completed):
            status = "VERIFIED_SOURCE_REPLAY_ORIGINAL_TYPE_AXIOMS"
        elif not triple:
            status = "UNREACHED_NO_ACCEPTANCE"
        elif triple[0].get("returncode") == 0:
            status = "REPLAYED_WITHOUT_COMPLETE_AUDIT_NO_ACCEPTANCE" if len(triple) > 1 and triple[1].get("returncode") == 0 else "COMPILED_ONLY_NO_ACCEPTANCE"
        else:
            status = "FAILED_OR_NOT_COMPILED_NO_ACCEPTANCE"
        states.append({"module": target["module"], "status": status, "accepted": i < len(completed)})
    return {"completed_targets": completed, "target_states": states, "stage_results": stage_summaries,
            "native_processes_started": native_started, "native_launch_attempts": len(stages),
            "compiled_objects": objects, "unaccepted_partial_object": partial_object, "audit_errors": audit_errors,
            "final_runtime_guards_passed": True}


def verify(args, output):
    contract, binding, packet_files, pins, manifest, groups = load_inputs(args)
    observed = output / "observed"
    observed.mkdir()
    for source, name in [(args.contract, "GLOBAL_EVIDENCE_CONTRACT.json"),
                         (args.run_binding, "ACTUAL_RUN_BINDING.json"), (args.active_workflow, "active-workflow.yml")]:
        (observed / name).write_bytes(source.read_bytes())
    run, job, artifact, outer_identity, inner_raw = verify_metadata(args, binding, contract, observed)
    archive = ActualArchive(inner_raw)
    verify_export(archive, contract, binding, packet_files)
    layout = contract["layout"]
    run_path = layout["work_prefix"] + "evidence/run.json"
    raw_receipt = archive.optional(run_path)
    receipt = parse(raw_receipt) if raw_receipt is not None else None
    before_native_failure = (binding["expected_outcome"] == "failure"
                             and (receipt is None or
                                  (receipt.get("status") == "failed" and receipt.get("stages") == []
                                   and exact_int(receipt.get("native_processes_started"), 0)
                                   and exact_int(receipt.get("native_launch_attempts", 0), 0))))
    if before_native_failure:
        if receipt is not None:
            require(receipt.get("source_commit") == binding["source_commit"]
                    and receipt.get("pins_sha256") == binding["pins_sha256"], "Failed controller receipt identity differs")
            (observed / "run.json").write_bytes(raw_receipt)
        for name in archive.names:
            if name.endswith(".log"):
                path = observed / "logs" / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(archive.zip.read(name))
        return {
            "schema": "p196-r71-global-actual-independent-review-v1",
            "status": "VERIFIED_PRE_NATIVE_FAILURE_UNACCEPTED" if receipt is not None else "VERIFIED_WORKFLOW_FAILURE_NO_CONTROLLER_ACCEPTANCE",
            "global_three_nine_accepted": False, "fully_verified_prefix_modules": 0, "verified_endpoint_count": 0,
            "actual_run_id": run["id"], "actual_job_id": job["id"], "actual_artifact_id": artifact["id"],
            "source_commit": run["head_sha"], "actual_run_conclusion": run["conclusion"],
            "actual_job_conclusion": job["conclusion"], "outer_artifact": outer_identity,
            "inner_evidence": {"bytes": len(inner_raw), "sha256": sha(inner_raw), "members": len(archive.names)},
            "complete_archive_export_hashes_verified": True, "bootstrap_matches_reviewed_final_packet": True,
            "actual_controller_receipt_sha256": sha(raw_receipt) if raw_receipt is not None else None,
            "original_controller_failure": receipt.get("failure") if receipt is not None else None,
            "native_processes_started": 0 if receipt is not None else None,
            "dependency_restoration_or_runtime_acceptance_claimed": False,
            "native_proof_processes_by_verifier": 0, "network_requests_by_verifier": 0,
            "original_inputs_untouched": True, "p196_status": "UNRESOLVED",
        }
    require(raw_receipt is not None, "Actual run has no Global controller receipt; no target acceptance")
    (observed / "run.json").write_bytes(raw_receipt)
    require(receipt.get("source_commit") == binding["source_commit"]
            and receipt.get("source_ancestry") == contract["source_ancestry"]
            and receipt.get("pins_sha256") == binding["pins_sha256"]
            and receipt.get("canonical_activation") is False, "Actual controller identity or integration scope differs")
    steps = {item["name"]: item for item in job["steps"]}
    for key in ("bootstrap_step", "runtime_step", "export_step", "upload_step"):
        require(steps[layout[key]]["conclusion"] == "success", "Actual evidence/runtime step did not succeed: " + layout[key])
    require(steps[layout["controller_step"]]["conclusion"] == binding["expected_outcome"], "Actual controller-step outcome differs")
    bootstrap_log = archive.read("r71-bootstrap.log")
    controller_log = archive.read("r71-global39-controller.log")
    runtime_summary = verify_runtime_export(archive, contract)
    roots = receipt.get("project_lean_roots")
    require(isinstance(roots, list) and len(roots) == 2 and all(isinstance(x, str) for x in roots), "Actual two-root search path is absent")
    object_root, import_root = map(PurePosixPath, roots)
    for p, name in [(object_root, roots[0]), (import_root, roots[1])]:
        require(p.is_absolute() and ".." not in p.parts and p.as_posix() == name, "Actual project root is noncanonical")
    work = object_root.parent
    require(object_root.name == "objects" and work.name == "r71-global39"
            and import_root.name == layout["import_root_name"] and import_root.parent == work.parent
            and receipt.get("lean_path") == roots[0] + ":" + roots[1], "Actual project root order or layout differs")
    require(receipt.get("runtime") == contract["runtime"], "Actual runtime pin object differs")
    _, import_summary = verify_imports(archive, contract, pins, manifest, groups, receipt, work, import_root)
    stage_summary = verify_stages(archive, contract, receipt, work, object_root, binding)
    require(archive.names == archive.seen, "Unexpected or unverified evidence member: " + repr(sorted(archive.names - archive.seen)))
    for name in archive.names:
        if name.endswith(".log"):
            path = observed / "logs" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(archive.zip.read(name))
    success = binding["expected_outcome"] == "success"
    complete = stage_summary["completed_targets"]
    status = "PASS_ACTUAL_GLOBAL_THREE_NINE" if success else "VERIFIED_FAILURE_WITH_VERIFIED_PREFIX" if complete else "VERIFIED_FAILURE_UNACCEPTED"
    return {
        "schema": "p196-r71-global-actual-independent-review-v1", "status": status,
        "global_three_nine_accepted": success, "fully_verified_prefix_modules": len(complete),
        "verified_endpoint_count": sum(len(row["endpoint_axioms"]) for row in complete),
        "actual_run_id": run["id"], "actual_job_id": job["id"], "actual_artifact_id": artifact["id"],
        "run_attempt": run["run_attempt"], "source_commit": run["head_sha"],
        "actual_run_conclusion": run["conclusion"], "actual_job_conclusion": job["conclusion"],
        "outer_artifact": outer_identity, "inner_evidence": {"bytes": len(inner_raw), "sha256": sha(inner_raw), "members": len(archive.names)},
        "actual_controller_receipt_sha256": sha(raw_receipt), "pins_sha256": binding["pins_sha256"],
        "packet_inventory_sha256": binding["packet_inventory_sha256"], "active_workflow_sha256": binding["active_workflow_sha256"],
        "contract_sha256": CONTRACT_SHA256, "runtime": runtime_summary, "original_dependency_reuse": import_summary,
        **stage_summary, "original_controller_failure": receipt.get("failure"),
        "bootstrap_log_sha256": sha(bootstrap_log), "controller_log_sha256": sha(controller_log),
        "old_source_compilations": 0, "old_object_replays": 0, "version_probes": 0,
        "old_object_payload_exported": False, "canonical_repository_activation": False,
        "compiled_only_and_unreached_targets_credited": False,
        "native_proof_processes_by_verifier": 0, "network_requests_by_verifier": 0,
        "original_inputs_untouched": True, "p196_status": "UNRESOLVED",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--actual", type=Path, required=True, help="Original artifact ZIP plus raw run/jobs/artifacts metadata and job log")
    parser.add_argument("--packet", type=Path, required=True, help="Exact final published source packet, not a working directory with extra files")
    parser.add_argument("--run-binding", type=Path, required=True, help="Explicit observed run/final packet identities; null template values are rejected")
    parser.add_argument("--active-workflow", type=Path, required=True)
    parser.add_argument("--contract", type=Path, default=Path(__file__).with_name("GLOBAL_EVIDENCE_CONTRACT.json"))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    try:
        result = verify(args, args.output)
        exit_code = 0 if result["global_three_nine_accepted"] else 2
    except Exception as exc:
        result = {"schema": "p196-r71-global-actual-independent-review-v1", "status": "UNACCEPTED_EVIDENCE_AUDIT_ERROR",
                  "global_three_nine_accepted": False, "fully_verified_prefix_modules": 0,
                  "verified_endpoint_count": 0, "failure": {"type": type(exc).__name__, "message": str(exc)},
                  "native_proof_processes_by_verifier": 0, "network_requests_by_verifier": 0,
                  "original_inputs_untouched": True, "p196_status": "UNRESOLVED"}
        for name in ("original-artifact.zip", "run-metadata.json", "jobs-metadata.json", "artifacts-metadata.json", "original-job.log"):
            path = args.actual / name
            if path.is_file() and not path.is_symlink():
                result.setdefault("preserved_original_inputs", {})[name] = file_identity(path)
        exit_code = 1
    raw = (json.dumps(result, indent=2) + "\n").encode()
    review_path = args.output / "ACCEPTANCE_REVIEW.json"
    review_path.write_bytes(raw)
    print(json.dumps({"status": result["status"], "global_three_nine_accepted": result["global_three_nine_accepted"],
                      "fully_verified_prefix_modules": result["fully_verified_prefix_modules"],
                      "review": str(review_path), "sha256": sha(raw), "failure": result.get("failure")}))
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
