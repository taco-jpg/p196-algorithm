#!/usr/bin/env python3
"""Audit one original frontier artifact; never execute Lean, a checker, or a network call."""
import argparse
from datetime import datetime
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys
import zipfile

MODULE = "P196Research70.BFrontierMiddleAdapter"
ENDPOINT = MODULE + ".actual_B_frontier_middle_contract"
SOURCE = "7799dec37b5dc69b36d694118f78132fd717b57ecbc8aebb4cc31bbf811eba5e"
HARNESS = "2ebde19f0dee753c149a0703aaa290ef7f4bfd954d4a9c292571d69702660ab9"
REVIEWED_PINS = "0a9f24de2d26d7e41832d3df9e0aabb06ab89598f2b7ce5b2896a1575d3fa335"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ZERO_COUNTERS = [
    "dependency_proof_compilations", "dependency_replays",
    "original_dependency_compilations", "original_dependency_replays",
    "accepted_research_dependency_compilations", "accepted_research_dependency_replays",
    "legacy_recovery_compilations", "legacy_recovery_replays",
    "legacy_imported_audit_compilations",
]

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(raw):
    return {"bytes": len(raw), "sha256": digest(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def require(condition, label):
    if not condition:
        raise ValueError(label)

def axioms(raw):
    text = raw.decode()
    pattern = r"'([^']+)' depends on axioms: \[([^\]]*)\]"
    matches = list(re.finditer(pattern, text, re.S))
    require(len(matches) == 1 and re.sub(pattern, "", text, flags=re.S).strip() == "",
            "expected exactly one printed axiom result without other diagnostics")
    return {matches[0][1]: [x.strip() for x in matches[0][2].split(",") if x.strip()]}

def run(args, result, inventory):
    zip_raw = args.artifact_zip.read_bytes()
    result["archive"] = dict(path=str(args.artifact_zip), **identity(zip_raw))
    require(digest(zip_raw) == args.zip_sha256, "original downloaded ZIP hash differs from external observation")
    with zipfile.ZipFile(args.artifact_zip) as archive:
        entries = [x for x in archive.infolist() if not x.is_dir()]
        require(len({x.filename for x in entries}) == len(entries), "duplicate ZIP member")
        data = {}
        for entry in sorted(entries, key=lambda x: x.filename):
            path = PurePosixPath(entry.filename)
            require(not path.is_absolute() and ".." not in path.parts, "unsafe ZIP path")
            raw = archive.read(entry)
            data[entry.filename] = raw
            inventory.append(dict(path=entry.filename, **identity(raw)))
    def raw(name):
        require(name in data, "missing original artifact member: " + name)
        return data[name]
    def doc(name):
        return json.loads(raw(name))
    r, p = doc("gate/receipt.json"), doc("gate/pins.json")
    result["actual_receipt"] = identity(raw("gate/receipt.json"))
    result["actual_reported_status"] = r.get("status")
    result["observed_native_stages"] = [
        {key: step.get(key) for key in ["label", "exit", "status", "log_sha256", "command"]}
        for step in r.get("steps", [])]
    result["actual_reported_error"] = r.get("error")
    reviewed_raw = args.reviewed_pins.read_bytes()
    require(digest(reviewed_raw) == REVIEWED_PINS, "reviewed held pins are not the independently inspected packet")
    reviewed = json.loads(reviewed_raw)
    stable = ["schema", "profile", "gate_namespace", "toolchain", "runtime", "scope",
              "dependencies", "dependency_count", "accepted_A6", "accepted_Gate5",
              "accepted_Gate12", "accepted_R13", "accepted_generic", "accepted_padded",
              "upstream_modules", "generic_module", "padded_module", "modules",
              "module_count", "allowed_axioms", "claims", "shared_helpers",
              "workflow_file", "workflow_ref", "resource_limits"]
    require(all(p[key] == reviewed[key] for key in stable), "released pins alter an unreviewed proof or dependency field")
    require({k: v for k, v in p["prepared_files"].items() if k != "README.md"} ==
            {k: v for k, v in reviewed["prepared_files"].items() if k != "README.md"},
            "released executable/source/harness bytes differ from reviewed packet")
    require(r["schema"] == p["schema"] == "p196-r70-frontier-middle-adapter-v1"
            and r["profile"] == "frontier_adapter", "wrong actual gate schema")
    require(str(r["workflow_run"]) == str(args.run_id) and r["workflow_commit"] == args.head
            and str(r["workflow_attempt"]) == "1", "actual run/head/attempt mismatch")
    require(r["pins_sha256"] == digest(raw("gate/pins.json")), "actual receipt does not bind frozen pins")
    require(not p["preparation_hold"] and r["preparation_hold"] is False, "held packet is not acceptance")
    require(r["status"] == "R70_FRONTIER_ADAPTER_GATE_PASSED" and r["phase"] == "complete"
            and r["all_requested_module_gates_passed"] is True, "actual frontier gate did not finish successfully")
    require(r["canonical_whole_project_pass"] is False and r["p196_proved_or_disproved"] is False,
            "unexpected broader mathematical claim")
    require(r["dedup"] == {"current_run": args.run_id, "prior_runs": 0,
                          "gate_namespace": p["gate_namespace"]}, "fresh finite-run dedup evidence differs")
    for path, sha in p["prepared_files"].items():
        require(digest(raw("gate/frozen_packet/" + path)) == sha, "frozen packet mismatch: " + path)
    for name, sha in p["shared_helpers"].items():
        require(digest(raw("gate/frozen_packet/shared_helpers/" + name)) == sha, "shared helper mismatch")
    require(r["runner_sha256"] == p["prepared_files"]["runner.py"] and
            r["reviewed_runner_sha256"] == p["shared_helpers"]["reviewed_runner.py"], "actual controller/helper identities")
    release = doc("release_check/receipt.json")
    require(release["status"] == "RELEASE_PREFLIGHT_ONLY_NO_NATIVE" and
            release["steps"] == [] and release["native_processes_started"] == 0 and
            raw("release_check/pins.json") == raw("gate/pins.json"), "release preflight is not the same zero-native input")
    for name in data:
        if name.startswith("release_check/frozen_packet/"):
            require(data[name] == raw(name.replace("release_check/", "gate/", 1)), "release/native frozen input mismatch")
    require(len(p["modules"]) == len(r["modules"]) == 1, "not one fresh target")
    row, state = p["modules"][0], r["modules"][0]
    require(row["module"] == state["module"] == MODULE and row["audited_endpoints"] == [ENDPOINT],
            "wrong target or endpoint scope")
    source = raw("gate/frozen_packet/" + row["source_file"])
    harness = raw("gate/frozen_packet/" + row["audit_file"])
    require(args.source_sha256 == digest(source) == row["source_sha256"] == state["source_sha256"] == SOURCE
            and len(source) == 2223, "original statement-preserving source changed")
    require(digest(harness) == row["audit_sha256"] == HARNESS and len(harness) == 1096,
            "independently reviewed full intended-type harness changed")
    obj = raw("gate/candidate_objects/" + MODULE.replace(".", "/") + ".olean")
    require(len(obj) > 0 and state["same_object"] is True and
            all(state[k] == digest(obj) for k in
                ["object_sha256_before_replay", "object_sha256_after_replay", "object_sha256_after_audit"]),
            "emitted object is not identical through compile/replay/imported audit")
    require(state["status"] == "COMPILE_REPLAY_IMPORTED_AUDIT_PASSED" and
            state["compile_mode"] == "fresh_compile", "target is not freshly accepted")
    steps = r["steps"]
    require(len(steps) == r["native_processes_started"] == 3 and
            [s["label"] for s in steps] ==
            ["frontier_00_" + MODULE + "_" + k for k in ["compile", "replay", "imported_audit"]],
            "not exactly the three new target stages")
    require(all(r[k] == 1 for k in ["proof_module_compilations", "mathematical_module_replays",
                                    "imported_audit_compilations"]) and all(r[k] == 0 for k in ZERO_COUNTERS)
            and r["legacy_modules"] == [] and r["ledger_created_or_modified"] is False,
            "extra dependency/recovery work or changed acceptance ledger")
    object_root = steps[0]["cwd"]
    sysroot = steps[0]["environment"]["LEAN_SYSROOT"]
    compiler = sysroot + "/bin/lean"
    require(steps[0]["command"] == [compiler, "-j1", "-DwarningAsError=true",
            "--root=" + object_root, "-o", object_root + "/" + MODULE.replace(".", "/") + ".olean",
            object_root + "/" + MODULE.replace(".", "/") + ".lean"], "strict target compilation command")
    require(steps[1]["command"] == [str(PurePosixPath(sysroot).parent / "lean4checker"), MODULE]
            and steps[1]["cwd"] == object_root, "official checker does not target exactly the emitted module")
    require(steps[2]["command"] == [compiler, "-j1", "-DwarningAsError=true",
            "--root=" + steps[2]["cwd"], steps[2]["cwd"] + "/" + MODULE.replace(".", "_") +
            "ImportedAudit.lean"], "strict imported full-type/axiom command")
    expected_env = {"LEAN_PATH": object_root, "LEAN_SYSROOT": sysroot, "LEAN_NUM_THREADS": "1",
                    "KERNEL_REPLAY_JOBS": "1", "KERNEL_REPLAY_BATCH_SIZE": "1"}
    for i, step in enumerate(steps):
        require(step["exit"] == 0 and step["status"] == "PASSED" and not step["wall_timeout"],
                "actual native failure: " + step["label"])
        require(step["environment"] == expected_env and step["limits"] == p["resource_limits"],
                "native namespace, thread count, or resource limits differ")
        require(digest(raw("gate/logs/" + step["label"] + ".log")) == step["log_sha256"], "raw native log mismatch")
        require(datetime.fromisoformat(step["started_at_utc"]) <= datetime.fromisoformat(step["finished_at_utc"]),
                "native timestamp order")
        if i:
            require(datetime.fromisoformat(steps[i-1]["finished_at_utc"]) <=
                    datetime.fromisoformat(step["started_at_utc"]), "overlapping native stages")
    findings = axioms(raw("gate/logs/" + steps[2]["label"] + ".log"))
    require(findings == state["axioms"] == axioms(raw("gate/logs/" + steps[0]["label"] + ".log"))
            and set(findings) == {ENDPOINT} and set(findings[ENDPOINT]) <= ALLOWED,
            "wrong imported endpoint or nonstandard axioms")
    require(r["accepted_dependencies"] == p["dependencies"] and len(p["dependencies"]) == 78,
            "original dependency records differ")
    snapshot = {f["path"].removeprefix("lean/"): f["sha256"]
                for dep in p["dependencies"] for f in dep["files"]}
    components = {x["module"]: x for x in r["accepted_components"]}
    specs = [x for group in ["accepted_R13", "accepted_generic"] for x in p[group]["components"]]
    specs.append(dict(p["accepted_padded"], module=p["padded_module"]["module"]))
    require(len(components) == len(r["accepted_components"]) == len(specs) == 5, "not exactly five accepted research imports")
    for spec in specs:
        name = spec["module"]
        require(name in components, "missing accepted research component")
        for ext, field, size in [(".lean", "source_sha256", "source_bytes"),
                                 (".olean", "object_sha256", "object_bytes")]:
            contents = raw("gate/accepted_component_objects/" + name.replace(".", "/") + ext)
            require(digest(contents) == spec[field] == components[name][field]
                    and len(contents) == spec[size], "accepted research source/object identity changed")
            snapshot[name.replace(".", "/") + ext] = spec[field]
    require(len(snapshot) == 244 and snapshot == r["dependency_snapshot_before_native"] ==
            r["dependency_snapshot_after_native"], "complete 244-file original namespace changed")
    padded = p["accepted_padded"]
    for filename, key in [("receipt.json", "receipt_sha256"), ("pins.json", "pins_sha256")]:
        require(digest(raw("gate/component_provenance/accepted_padded/" + filename)) == padded[key],
                "actual accepted padded origin bytes changed")
    padded_record = components[p["padded_module"]["module"]]
    require(padded_record["new_native_stages"] == 0 and
            padded_record["accepted_original_namespace_files"] == 242 and
            padded_record["original_gate_status"] == "R70_PADDED_GATE_PASSED", "padded reuse is not exact accepted reuse")
    rows = p["dependencies"] + p["upstream_modules"] + [p["generic_module"], p["padded_module"]] + p["modules"]
    graph = {x["module"]: x["imports"] for x in rows}
    require(len(graph) == len(rows) == 84, "wrong full project namespace")
    seen, pending = set(), [MODULE]
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        require(name in graph, "unknown project import")
        seen.add(name)
        pending.extend(graph[name])
    require(seen == set(graph) and r["exact_transitive_dependency_count"] == 83 and
            r["original_accepted_objects_reused"] == 78 and r["accepted_research_objects_reused"] == 5,
            "wrong exact transitive dependency closure")
    require(r["scope"] == p["scope"] and r["candidate_module_count"] == r["audited_declaration_count"] == 1,
            "actual scope counters differ")
    for field in ["compiler_sha256", "checker_sha256", "checker_source_commit", "checker_bundle_sha256"]:
        require(r["runtime_reuse"][field] == p["runtime"][field], "actual runtime identity differs")
    for name, key in [("runtime-files.json", "runtime_files_sha256"), ("MANIFEST.json", "manifest_sha256"),
                       ("lean4checker-source.bundle", "checker_bundle_sha256")]:
        require(digest(raw("gate/runtime_provenance/" + name)) == p["runtime"][key], "original runtime provenance hash differs")
    require(not r["runtime_reuse"]["runtime_rebuilt"] and not r["runtime_reuse"]["checker_rebuilt"],
            "unexpected runtime rebuild")
    result["job_identity"] = {"job_id": args.job_id, "basis": "parent-supplied observation",
                              "independently_checked_from_raw_metadata": False}
    if args.run_json:
        run_raw = args.run_json.read_bytes()
        run_meta = json.loads(run_raw)
        require(run_meta["id"] == args.run_id and run_meta["head_sha"] == args.head and
                run_meta["run_attempt"] == 1 and run_meta["status"] == "completed" and
                run_meta["conclusion"] == "success", "raw workflow metadata does not match actual acceptance")
        result["raw_run_metadata"] = dict(path=str(args.run_json), **identity(run_raw))
    if args.jobs_json:
        jobs_raw = args.jobs_json.read_bytes()
        jobs_meta = json.loads(args.jobs_json.read_text())
        jobs = jobs_meta["jobs"] if "jobs" in jobs_meta else [jobs_meta]
        selected = [j for j in jobs if j["id"] == args.job_id]
        require(len(selected) == 1 and selected[0]["run_id"] == args.run_id and
                selected[0]["status"] == "completed" and selected[0]["conclusion"] == "success",
                "raw job metadata does not match actual acceptance")
        result["job_identity"].update(basis="supplied raw GitHub job metadata; its run_id is checked",
                                       independently_checked_from_raw_metadata=True)
        result["raw_jobs_metadata"] = dict(path=str(args.jobs_json), **identity(jobs_raw))
    if args.artifacts_json:
        artifacts_raw = args.artifacts_json.read_bytes()
        artifacts_meta = json.loads(artifacts_raw)
        selected = [a for a in artifacts_meta["artifacts"] if a["id"] == args.artifact_id]
        require(len(selected) == 1, "raw artifact metadata does not identify one exact original artifact")
        item = selected[0]
        require(item["workflow_run"]["id"] == args.run_id and
                item["workflow_run"]["head_sha"] == args.head and
                item["workflow_run"]["head_branch"] == p["workflow_ref"].removeprefix("refs/heads/") and
                item["name"] == "p196-serotine70-frontier-adapter-" + str(args.run_id) + "-1" and
                item["digest"] == "sha256:" + args.zip_sha256 and
                item["size_in_bytes"] == len(zip_raw), "raw artifact run/head/digest/size binding differs")
        result["artifact_identity"] = {"artifact_id": args.artifact_id,
            "run_id": item["workflow_run"]["id"], "head_sha": item["workflow_run"]["head_sha"],
            "digest": item["digest"], "size_in_bytes": item["size_in_bytes"],
            "independently_checked_from_raw_metadata": True}
        result["raw_artifacts_metadata"] = dict(path=str(args.artifacts_json), **identity(artifacts_raw))
    result.update(status="INDEPENDENT_ACTUAL_FRONTIER_ACCEPTANCE_VERIFIED", acceptance_verified=True,
                  source=identity(source), full_type_harness=identity(harness), emitted_object=identity(obj),
                  endpoint=ENDPOINT, axioms=findings, actual_native_stages=3,
                  full_type_assertion_checked_by_actual_imported_process=True,
                  accepted_dependencies=83, project_namespace_modules=84,
                  unchanged_dependency_file_bindings=244, dependency_native_stages=0,
                  runtime_binary_rehash_performed_by_this_auditor=False,
                  original_core_raw_files_rehashed_by_this_auditor=False)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact-zip", type=Path, required=True)
    parser.add_argument("--run-id", type=int, required=True)
    parser.add_argument("--job-id", type=int, required=True)
    parser.add_argument("--head", required=True)
    parser.add_argument("--artifact-id", type=int, required=True)
    parser.add_argument("--zip-sha256", required=True)
    parser.add_argument("--source-sha256", default=SOURCE)
    parser.add_argument("--reviewed-pins", type=Path, required=True)
    parser.add_argument("--run-json", type=Path)
    parser.add_argument("--jobs-json", type=Path)
    parser.add_argument("--artifacts-json", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    result = {"schema": "p196-r70-independent-actual-frontier-audit-v1",
              "status": "NO_ACCEPTANCE_ESTABLISHED", "acceptance_verified": False,
              "expected_run": args.run_id, "expected_job": args.job_id, "expected_head": args.head,
              "artifact_id_from_parent": args.artifact_id,
              "native_proof_processes_started_by_auditor": 0, "network_queries": 0,
              "original_artifact_mutations": 0, "p196_proved_or_disproved": False,
              "canonical_middle_claim": False}
    inventory = []
    code = 0
    try:
        run(args, result, inventory)
    except Exception as exc:
        result.update(status="AUDIT_REJECTED_NO_ACCEPTANCE", acceptance_verified=False,
                      audit_error=type(exc).__name__ + ": " + str(exc))
        code = 1
    args.output.mkdir(parents=True, exist_ok=True)
    inventory_path = args.output / "original_artifact_inventory.json"
    inventory_raw = (json.dumps({"archive": result.get("archive"), "files": inventory,
                                "original_file_count": len(inventory)}, indent=2, sort_keys=True) + "\n").encode()
    inventory_path.write_bytes(inventory_raw)
    result["inventory"] = dict(path=str(inventory_path), **identity(inventory_raw))
    result["original_file_count"] = len(inventory)
    result["verification_scope"] = (
        "Original artifact bytes and completed native-stage records only. Existing accepted proofs are not rerun. "
        "Core dependency triples are checked through exact frozen tuples and unchanged actual snapshots; "
        "the five exported research source/object pairs are rehashed. Runtime binaries are not duplicated in this artifact.")
    audit_path = args.output / "independent_actual_audit.json"
    audit_raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    audit_path.write_bytes(audit_raw)
    print(json.dumps({"status": result["status"], "audit": dict(path=str(audit_path), **identity(audit_raw)),
                      "original_file_count": len(inventory)}, indent=2))
    return code

if __name__ == "__main__":
    sys.exit(main())
