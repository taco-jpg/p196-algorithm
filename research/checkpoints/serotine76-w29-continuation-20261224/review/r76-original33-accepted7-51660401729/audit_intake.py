#!/usr/bin/env python3
"""Read-only independent audit of the retained original33 seven-endpoint gate.

This program runs no Lean/compiler/checker and treats the combined workflow as failed.
It reads the original artifact and writes only its own independent JSON report.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import zipfile

MODULE = "P196.Direct196History100.PredecessorCompletion"
SOURCE_SHA = "42079830e30c202929e2188b0d960e5c2105cbbc8f6265b13c8136b3955dd348"
AUDIT_SHA = "29dc9c3bc8f6ecaea67d3af242a072d7ba1a8a3a7bee7962f7efed7ad60805ee"
OBJECT_SHA = "db7e2345df3561896c951c6f07e8352cb4d249920adc674d76da139b96d0f1fc"
ARTIFACT_SHA = "ebaeb8d06ade84e055b01e2bcd38d414dc26abfabca3fa8ee31eb2030122c194"
BINDINGS_SHA = "cd61d8bdcbb0ef2dadddba29d65c2a76a7c37b5ae062aa6c783da170f1e8f4cc"
CARRIER = "263ee29175e066ac30cb04f59eed88392056e32e"
CONTROL_PINS = {
    "hosted-config.json.txt": "fa99dd938acc394f01511fabe73f270ca59a4732dc0025c5dc7e6323390c36fc",
    "hosted_predecessor_w29.py": "2577d229f71527173e228aa83d50719dc2191bf5defd03bb05bddc695922546d",
    "input-manifest.json.txt": "e1b084d57d49f09286ffa345833782d54231fb6d9d8859e4af324f8719f59694",
}
ENDPOINTS = ["Direct196History100." + x for x in (
    "nongrowth_predecessor_outer_five_or_six", "overflow_predecessor_outer_nine",
    "overflow_predecessor_second_alphabet", "canonical_0100_outer",
    "canonical_1100_prefix", "actual196_0100_outer", "actual196_1100_prefix")]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
LIMITS = {"address_space_bytes": 2147483648, "cpu_count": 1, "cpu_seconds": 1200,
          "file_bytes": 268435456, "stack_bytes": 67108864, "threads": 1,
          "wall_seconds": 1200}
FLAGS = ["-j1", "-s65536", "-DwarningAsError=true", "-DautoImplicit=false", "-DElab.async=false"]


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def identity(path: Path) -> dict:
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": sha(data)}


def read(path: Path):
    return json.loads(path.read_text(encoding="utf-8"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def imports(source: Path) -> list[str]:
    return re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", source.read_text(), re.MULTILINE)


def endpoint_log(path: Path) -> dict:
    rows = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        require(match is not None, "Unexpected audit log line: " + line)
        name, raw = match.groups()
        require(name not in rows, "Repeated endpoint: " + name)
        axioms = [x.strip() for x in raw.split(",") if x.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS, "Unapproved endpoint axiom")
        rows[name] = axioms
    require(list(rows) == ENDPOINTS, "Endpoint order or inventory changed")
    return rows


def audit(root: Path, archive: Path) -> dict:
    require(identity(archive)["sha256"] == ARTIFACT_SHA, "Original artifact pin mismatch")
    with zipfile.ZipFile(archive) as z:
        members = z.infolist()
        require(len(members) == len({m.filename for m in members}), "Duplicate ZIP members")
        for m in members:
            p = PurePosixPath(m.filename)
            require(not p.is_absolute() and ".." not in p.parts, "Unsafe archive member")
            if not m.is_dir():
                require(sha(z.read(m)) == identity(root / m.filename)["sha256"],
                        "Extracted member differs: " + m.filename)
        archive_member_count = len(members)
    exported = read(root / "export-bindings.json")
    export_discrepancies = []
    for name, binding in exported["files"].items():
        actual = identity(root / name)
        if actual != binding:
            # The pinned controller binds the redirected stdout file at line608,
            # then appends its final JSON through stdout at line609. Preserve this
            # exact discrepancy; no target/source/object/stage exception is allowed.
            require(name == "bootstrap.raw.log" and binding == {"bytes": 0, "sha256": sha(b"")}
                    and actual == {"bytes": 99, "sha256":
                        "7831550c170961b763a32fb98720f7d5996227942982b5e381ffea1a83783dd7"},
                    "Export binding mismatch: " + name)
            require(read(root / name) == {"status": "failed", "native_processes_started": 4,
                                         "errors": ["Combined target gate incomplete"]},
                    "Unexpected appended bootstrap payload")
            export_discrepancies.append({"path": name, "recorded": binding, "actual": actual,
                "cause": "Pinned controller writes export-bindings before printing its final JSON to redirected stdout.",
                "scope": "Only final bootstrap stdout; original target source/object/stage log bindings all match."})
    config = read(root / "workflow-controls/hosted-config.json.txt")
    manifest = read(root / "workflow-controls/input-manifest.json.txt")
    controls = read(root / "controls-terminal.json")
    require(controls["status"] == "passed" and not controls["errors"], "Control gate failed")
    require(controls["expected"] == CONTROL_PINS and controls["carrier_commit"] == CARRIER,
            "Controller identity mismatch")
    for name, expected in CONTROL_PINS.items():
        require(identity(root / "workflow-controls" / name)["sha256"] == expected,
                "Controller bytes differ: " + name)
    require(config["targets"][MODULE] == manifest["targets"][MODULE], "Target contract differs")
    target = config["targets"][MODULE]
    require(target["endpoints"] == ENDPOINTS, "Target endpoint contract differs")
    require(target["source_sha256"] == SOURCE_SHA and target["audit_sha256"] == AUDIT_SHA,
            "Target source pins differ")
    sealed = root / "sealed-inputs"
    require(identity(root / "sealed-inputs.zip")["sha256"] == config["sealed_input"]["sha256"],
            "Sealed archive differs")
    for name, item in config["sealed_input"]["files"].items():
        require(identity(sealed / name) == {"bytes": item["bytes"], "sha256": item["sha256"]},
                "Sealed input differs: " + name)
    source = sealed / "targets" / target["source_path"]
    audit_source = sealed / target["audit_path"]
    obj = root / "compiled" / target["object_path"]
    expected_source = {"bytes": 10268, "sha256": SOURCE_SHA}
    expected_audit = {"bytes": 551, "sha256": AUDIT_SHA}
    expected_object = {"bytes": 611072, "sha256": OBJECT_SHA}
    require(identity(source) == expected_source, "Authored source differs")
    require(identity(audit_source) == expected_audit, "Imported audit differs")
    require(identity(obj) == expected_object, "Compiled object differs")
    require(identity(root / "workflow-preserved-objects" / target["object_path"]) == expected_object,
            "Workflow preserved object differs")
    require(imports(source) == target["imports"], "Direct source imports differ")
    require(imports(audit_source) == [MODULE], "Imported audit module differs")
    require(re.findall(r"^#print axioms (\S+)$", audit_source.read_text(), re.MULTILINE) == ENDPOINTS,
            "Imported audit endpoint inventory differs")
    bindings_path = sealed / "provenance/original33/accepted_dependency_bindings.json"
    require(identity(bindings_path)["sha256"] == BINDINGS_SHA, "Accepted binding provenance differs")
    bindings = read(bindings_path)
    closure = set()
    todo = list(target["imports"])
    dependency_records = {}
    while todo:
        module = todo.pop()
        if not module.startswith("P196.") or module in closure:
            continue
        closure.add(module)
        stem = module.replace(".", "/")
        spec = config["dependencies"][module]
        paths = {ext: sealed / "dependencies" / (stem + "." + ext) for ext in ("lean", "olean")}
        accepted = bindings["dependencies"][stem]
        actual = {ext: identity(path) for ext, path in paths.items()}
        for ext in paths:
            require(actual[ext]["sha256"] == spec[ext] == accepted[ext], "Accepted dependency differs")
        direct = imports(paths["lean"])
        require(direct == spec["imports"] == manifest["dependencies"][module]["imports"],
                "Dependency import contract differs: " + module)
        dependency_records[module] = {"imports": direct, **actual}
        todo.extend(direct)
    require(len(closure) == 6, "Unexpected project dependency closure")
    preflight = read(root / "preflight.json")
    runtime = read(root / "runtime_manifest.json")
    require(preflight["status"] == "passed", "Preflight failed")
    require(identity(root / "runtime_manifest.json")["sha256"] == config["runtime"]["manifest_sha256"],
            "Runtime manifest differs")
    require(runtime["checker_commit"] == "e11f65c651edd58d68ba260015d2bfde5102cd7f",
            "Official checker commit differs")
    require(runtime["lean_sha256"] == "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
            "Lean pin differs")
    require(runtime["checker_sha256"] == "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9",
            "Official checker pin differs")
    require(preflight["runtime_files"] == config["runtime_files"], "Runtime preflight pins differ")
    require(not any("/P196/" in row["path"] for row in runtime["files"]),
            "Runtime could shadow project modules")
    expected_inputs = {}
    expected_objects = {}
    for module, spec in config["dependencies"].items():
        stem = module.replace(".", "/")
        expected_inputs[module] = {ext: identity(sealed / "dependencies" / (stem + "." + ext))
                                   for ext in ("lean", "olean")}
        expected_objects[stem + ".olean"] = expected_inputs[module]["olean"]
    for module, spec in config["targets"].items():
        expected_inputs[module] = {"source": identity(sealed / "targets" / spec["source_path"]),
                                   "audit": identity(sealed / spec["audit_path"])}
    require(preflight["inputs"] == expected_inputs, "Preflight input identity differs")
    native = read(root / "native-terminal.json")
    hosted = read(root / "hosted-terminal.json")
    workflow = read(root / "workflow-outcomes.json")
    require(native["status"] == hosted["status"] == "failed", "Combined failed status lost")
    require(workflow["gate_outcome"] == "failure", "Workflow failure status lost")
    accepted = [{"module": MODULE, "object": expected_object, "source_sha256": SOURCE_SHA,
                 "audit_sha256": AUDIT_SHA, "endpoint_count": 7}]
    require(native["accepted_targets"] == hosted["accepted_targets"] == accepted,
            "Target acceptance scope differs")
    require(hosted["run_id"] == "51660401729" and hosted["carrier_commit"] == CARRIER,
            "Run provenance differs")
    require(native["native_processes_started"] == 4 and len(native["stages"]) == 4,
            "Unexpected native execution count")
    require(native["dependency_rebuilds"] == native["dependency_replays"] == 0,
            "Dependency execution scope changed")
    previous_finished = None
    stage_records = {}
    for index, stage in enumerate(("compile", "replay", "audit")):
        stage_root = root / "stages" / ("01-" + MODULE) / stage
        rec = read(stage_root / "terminal.json")
        started = read(stage_root / "started.json")
        process = read(stage_root / "process-started.json")
        require(rec["module"] == MODULE and rec["stage"] == stage, "Stage identity differs")
        require(rec["status"] == "passed" and rec["exit_code"] == 0 and not rec["errors"],
                "Actual stage failed: " + stage)
        require(rec["process_started"] is True and process["pid"] > 0, "No native process receipt")
        require(rec["command"] == started["command"] == process["command"], "Stage command differs")
        require(rec["limits"] == started["limits"] == process["limits"] == LIMITS,
                "Native limits differ")
        require(len(rec["cpu_affinity"]) == 1 and rec["elapsed_seconds"] < 1200, "Stage budget differs")
        require(rec["source_before"] == rec["source_after"] == expected_source, "Stage source changed")
        require(rec["audit_before"] == rec["audit_after"] == expected_audit, "Stage audit changed")
        require(rec["inputs_before"] == rec["inputs_after"] == expected_inputs, "Pinned inputs changed")
        require(rec["objects_before"] == expected_objects, "Pre-stage object inventory differs")
        if stage == "compile":
            require(rec["object_before"] is None, "Compile reused a stale target object")
            expected_objects[target["object_path"]] = expected_object
        else:
            require(rec["object_before"] == expected_object, "Replay/audit loaded different object")
        require(rec["objects_after"] == expected_objects, "Post-stage object inventory differs")
        for key in ("object_after", "object_final", "preserved_object"):
            require(rec[key] == expected_object, "Same-object identity differs: " + key)
        require(identity(stage_root / "produced.olean") == expected_object, "Stage object bytes differ")
        require(identity(stage_root / "raw.log") == rec["raw_log"], "Raw log differs")
        require(identity(stage_root / "terminal.json") == native["stages"][index]["terminal"],
                "Master stage binding differs")
        env = rec["environment"]
        require(env["LEAN_NUM_THREADS"] == env["KERNEL_REPLAY_JOBS"] == "1", "Parallelism differs")
        require(env["LEAN_PATH"].split(":") == [rec["cwd"], env["LEAN_SYSROOT"] + "/lib/lean"],
                "Import search path differs")
        command = rec["command"]
        if stage == "replay":
            require(Path(command[0]).name == "lean4checker" and command[1:] == ["-v", MODULE],
                    "Official replay command differs")
            require((stage_root / "raw.log").read_text() == "replaying " + MODULE + "\n",
                    "Official replay log differs")
        else:
            require(command[0] == env["LEAN_SYSROOT"] + "/bin/lean" and command[1:6] == FLAGS,
                    "Strict Lean flags differ")
            suffix = ["-o", rec["cwd"] + "/" + target["object_path"],
                      rec["cwd"] + "/" + target["source_path"]] if stage == "compile" else [
                          rec["cwd"] + "/" + target["audit_path"]]
            require(command[6:] == suffix, "Lean input/output paths differ")
            require(endpoint_log(stage_root / "raw.log") == rec["endpoint_axioms"],
                    "Recorded endpoint axioms differ from raw log")
        begun = datetime.fromisoformat(rec["started_at_utc"])
        ended = datetime.fromisoformat(rec["finished_at_utc"])
        launched = datetime.fromisoformat(process["started_at_utc"])
        require(begun <= launched <= ended, "Stage time ordering differs")
        require(previous_finished is None or previous_finished <= begun, "Native stages overlap")
        previous_finished = ended
        stage_records[stage] = {"status": rec["status"], "exit_code": rec["exit_code"],
                               "terminal": identity(stage_root / "terminal.json"),
                               "raw_log": rec["raw_log"], "elapsed_seconds": rec["elapsed_seconds"],
                               "cumulative_peak_child_rss_kib": rec["cumulative_peak_child_rss_kib"]}
    failure = native["stages"][3]
    require(failure["module"] == "P196.CarrySpectrum.HistogramWord" and
            failure["stage"] == "compile" and failure["status"] == "failed", "Later failure scope differs")
    return {
        "status": "PASSED_TARGET_EVIDENCE_AUDIT_WITH_RECORDED_EXPORT_WARNING", "module_acceptance": "accepted_exact_seven_endpoints",
        "combined_workflow_status": "FAILED", "p196_status": "UNRESOLVED",
        "native_reruns_by_this_audit": 0, "canonical_active_integration": "pending_owner28_f86",
        "module": MODULE, "source": expected_source, "audit_source": expected_audit, "object": expected_object,
        "source_commit": target["source_commit"], "source_repo_path": target["source_repo_path"],
        "authorship": "researcher33", "executor": "researcher76", "independent_reviewer": "/root/lean_environment",
        "run_id": "51660401729", "job_id": "159687953888", "artifact_id": "17798222843",
        "provenance_scope": "Run/carrier identities are present in retained terminal receipts; job/artifact identifiers were supplied by root. The original artifact SHA256 and all extracted archive members were independently checked locally.",
        "carrier_commit": CARRIER, "artifact": identity(archive), "archive_members_verified": archive_member_count,
        "export_bindings_verified": len(exported["files"]) - len(export_discrepancies),
        "export_bindings_total": len(exported["files"]), "all_export_bindings_match": not export_discrepancies,
        "export_binding_discrepancies": export_discrepancies, "source_and_object_dependency_pairs_verified": 6,
        "dependency_bindings": identity(bindings_path), "dependency_commit_references": bindings["source_commit_references"],
        "dependencies": dependency_records, "stage_receipts": stage_records,
        "endpoint_axioms": endpoint_log(root / "stages" / ("01-" + MODULE) / "audit/raw.log"),
        "runtime_manifest": identity(root / "runtime_manifest.json"), "runtime_files": config["runtime_files"],
        "checker_commit": runtime["checker_commit"], "per_stage_limits": LIMITS,
        "scope": "Conditional same-word predecessor restrictions for actual carry histories0100/1100 ending in a palindrome at time4. No existence of that history on the196 orbit or global nonpalindromicity is asserted.",
        "limitations": ["Runtime binaries were not restored or rerun by this audit; their original runtime manifest and successful preflight are preserved.",
                        "Prior dependency acceptance is reused at immutable published source/object bindings; no new dependency replay is claimed.",
                        "Frozen source/audit comments retain their pre-execution UNCOMPILED wording; actual acceptance is established by the three terminal receipts.",
                        "The original fifteen-stage workflow failed at the second target; only its first target has a complete accepted three-stage chain."],
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--evidence", type=Path, default=Path("/tmp/r76-first-gate-evidence/evidence"))
    parser.add_argument("--archive", type=Path, default=Path("/tmp/r76-first-gate-evidence/original-artifact.zip"))
    parser.add_argument("--report", type=Path, default=Path(__file__).with_name("independent_intake_report.json"))
    args = parser.parse_args()
    report = {"schema": "p196-r76-original33-independent-intake-v1", "status": "FAILED",
              "reviewed_at_utc": datetime.now(timezone.utc).isoformat(), "native_reruns_by_this_audit": 0}
    try:
        report.update(audit(args.evidence, args.archive))
    except Exception as exc:
        report["error"] = type(exc).__name__ + ": " + str(exc)
    args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "error": report.get("error"), "report": str(args.report)}))
    raise SystemExit(0 if report["status"] == "PASSED_TARGET_EVIDENCE_AUDIT_WITH_RECORDED_EXPORT_WARNING" else 1)


if __name__ == "__main__":
    main()
