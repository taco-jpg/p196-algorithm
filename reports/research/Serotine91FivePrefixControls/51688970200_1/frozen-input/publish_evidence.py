#!/usr/bin/env python3
"""Preserve remaining local-model and carry-control outcomes plus untouched historical Sharpness evidence."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
BRANCH = "research/serotine91-five-prefix-controls-verify-20261224"
ROOT = "research/checkpoints/serotine91-five-prefix-controls-verification-20261224"
MODULES = [
    "P196.Direct196Nongrowth.NeighborFivePortCycles",
    "P196.Direct196Nongrowth.FivePrefixCarryCouplingControl"
]
REPORT = "reports/research/Serotine91FivePrefixControls"
PASS = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def git(repo, *args):
    return subprocess.run(["git", *args], cwd=repo, check=True,
                          stdout=subprocess.PIPE, text=True).stdout.strip()

def copy(source, target):
    if source.is_file():
        require(not source.is_symlink(), "Evidence symbolic link rejected")
        target.parent.mkdir(parents=True, exist_ok=True)
        require(not target.exists(), "Never overwrite earlier evidence")
        shutil.copyfile(source, target)
        require(source.read_bytes() == target.read_bytes(), "Evidence copy mismatch")

def copy_tree(source, target):
    if source.is_dir():
        require(not source.is_symlink(), "Evidence directory symbolic link rejected")
        for path in sorted(source.rglob("*")):
            require(not path.is_symlink(), "Evidence member symbolic link rejected")
            if path.is_file():
                copy(path, target / path.relative_to(source))

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def validate_module(actual, prep, directory, spec, index, result, source_commit, workflow_run, prior):
    controller = load("r91_17159_publisher_driver", directory / "controls_gate.py")
    helper = load("r91_17159_publisher_helper", directory / "successor_gate.py")
    row = spec["modules"][index]
    name = row["module"]
    require(name == MODULES[index], "Exact target order differs")
    module_output = actual / "modules" / ("%02d-" % index + name.split(".")[-1])
    require(result["status"] == PASS and result["module"] == name
            and result["source_commit"] == source_commit and str(result["workflow_run"]) == workflow_run,
            "Accepted module source/run differs")
    require(result["endpoints"] == row["endpoints"]
            and len(result["endpoints"]) == [3, 1][index]
            and result["explicit_type_examples"] == row["type_examples"]
            and result["full_type_examples"] == len(row["endpoints"]),
            "Exact intended endpoint types differ")
    require(result["native_processes"] == 3
            and result["dependency_compilations"] == result["dependency_replays"] == 0,
            "Unexpected proof processes")
    control_path = prep / "packet/control.json"
    control = json.loads(control_path.read_text())
    prepared_row = control["modules"][index]
    require(sha(control_path) == result["control_sha256"]
            and result["driver_sha256"] == sha(directory / "controls_gate.py")
            and sha(actual / "control.json") == result["control_sha256"]
            and json.loads((module_output / "evidence/control.json").read_text()) == prepared_row,
            "Actual control/driver differs")
    require(prepared_row["module"] == name and prepared_row["imports"] == row["imports"]
            and prepared_row["endpoints"] == row["endpoints"]
            and prepared_row["type_examples"] == row["type_examples"]
            and prepared_row["audit_header"] == row["audit_header"]
            and prepared_row.get("audit_layout", "batched") == row.get("audit_layout", "batched")
            and all(control[k] == spec[k] for k in ["toolchain", "checker_commit", "runtime"]),
            "Prepared target/audit/runtime scope differs")
    lean = actual / "work" / Path(name.replace(".", "/")).with_suffix(".lean")
    obj = lean.with_suffix(".olean")
    audit = module_output / "ImportedAudit.lean"
    require(sha(lean) == result["source_sha256"] == row["source"]["sha256"]
            and lean.stat().st_size == row["source"]["bytes"]
            and sha(obj) == result["object_sha256"] and obj.stat().st_size == result["object_bytes"],
            "Actual final source/object differs")
    require(audit.read_text() == controller.expected_audit(prepared_row)
            and sha(audit) == result["audit_sha256"] == row["audit"]["sha256"]
            and audit.stat().st_size == row["audit"]["bytes"],
            "Actual full-type imported audit differs")
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(lean)],
                [checker, "-v", name],
                [compiler, "-DwarningAsError=true", "-j1", str(audit)]]
    require(len(result["records"]) == 3, "Three actual target stages required")
    for stage, command, record in zip(["compile", "replay", "audit"], commands, result["records"]):
        saved = json.loads((module_output / "evidence" / (stage + ".json")).read_text())
        require(saved == record and record["stage"] == stage and record["status"] == "PASS"
                and record["exit_code"] == 0 and record["command"] == command
                and record["cwd"] == record["LEAN_PATH"] == str(actual / "work")
                and record["LEAN_NUM_THREADS"] == "1" and record["limits"] == helper.LIMITS,
                "Actual strict/replay/type-audit command differs")
        require(record["source_sha256"] == result["source_sha256"]
                and record["object_sha256"] == result["object_sha256"]
                and record["audit_source_sha256"] == result["audit_sha256"]
                and record["dependency_reuse_sha256"] == sha(module_output / "evidence/dependency-reuse.json")
                and record["log_sha256"] == sha(module_output / "evidence" / (stage + ".log")),
                "Actual receipt source/object/audit/log differs")
        if stage in {"replay", "audit"}:
            require(record["input_object_sha256"] == result["object_sha256"],
                    "Replay/audit did not consume the same emitted object")
    axioms = helper.parse_axioms((module_output / "evidence/audit.log").read_text(), row["endpoints"])
    require(axioms == result["axioms"], "Actual imported axioms differ")
    reuse = json.loads((module_output / "evidence/dependency-reuse.json").read_text())
    require(reuse["original_dependencies"] == control["dependencies"]
            and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0,
            "Accepted imports were changed or executed")
    require(reuse["accepted_prior_targets"] == [
        {"module": item["module"], "source_sha256": item["source_sha256"],
         "object_sha256": item["object_sha256"], "result_sha256": item["result_sha256"]}
        for item in prior], "Previously completed target bindings differ")
    for dependency, pin in control["dependencies"].items():
        identities = [(".lean", "source_sha256"), (".olean", "object_sha256")]
        if "trace_sha256" in pin:
            identities.append((".trace", "trace_sha256"))
        for suffix, key in identities:
            require(sha(actual / "work" / Path(dependency.replace(".", "/")).with_suffix(suffix)) == pin[key],
                    "Actual copied accepted import changed")
    require(helper.NATIVE_PROCESSES == 0, "Publication validation cannot launch proof processes")
    result_path = module_output / "result.json"
    return {
        "module": name, "source_sha256": result["source_sha256"],
        "object_sha256": result["object_sha256"], "result_sha256": sha(result_path),
        "result_path": result_path.relative_to(actual).as_posix(),
        "endpoints": row["endpoints"], "explicit_type_examples": row["type_examples"],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--runner-temp", type=Path, required=True)
    args = parser.parse_args()
    repo, temp = args.repo.resolve(), args.runner_temp.resolve()
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REF_NAME") == BRANCH, "Only the assigned isolated branch may publish")
    run, attempt, source = (os.environ[k] for k in ["GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA"])
    require(run.isdecimal() and attempt.isdecimal() and re.fullmatch("[0-9a-f]{40}", source),
            "Actual run/source identity required")
    require(git(repo, "rev-parse", "HEAD") == source, "Source checkout moved before publication")
    require(not git(repo, "status", "--porcelain"), "Publication requires a clean source checkout")
    target = repo / REPORT / (run + "_" + attempt)
    require(not target.exists(), "Run evidence already exists")
    target.mkdir(parents=True)
    directory = repo / ROOT
    spec = json.loads((directory / "input.json").read_text())
    manifest = json.loads((directory / "payload_manifest.json").read_text())
    for name in sorted(set(manifest["files"]) | {"payload_manifest.json"}):
        copy(directory / name, target / "frozen-input" / name)
    prep, actual = temp / "r91-five-controls-prepare", temp / "r91-five-controls-run"
    copy(prep / "preparation.json", target / "preparation.json")
    copy(prep / "packet/control.json", target / "prepared-control.json")
    copy_tree(prep / "packet/provenance", target / "import-provenance")
    copy(temp / "r91-five-controls-preflight/result.json", target / "preflight-result.json")
    copy(temp / "r91-five-controls-runtime-receipt.json", target / "runtime-receipt.json")
    for filename in ["result.json", "progress.json", "control.json"]:
        copy(actual / filename, target / filename)
    copy_tree(actual / "modules", target / "modules")
    if (actual / "work").is_dir():
        copy_tree(actual / "work", target / "actual-files")
    else:
        copy_tree(prep / "packet/work", target / "prepared-files")
    result = json.loads((actual / "result.json").read_text()) if (actual / "result.json").is_file() else {}
    status = result.get("status", "GATE_NOT_STARTED")
    accepted, validation_errors, statuses = [], [], []
    blocked = False
    for index, row in enumerate(spec["modules"]):
        name = row["module"]
        module_result_path = actual / "modules" / ("%02d-" % index + name.split(".")[-1]) / "result.json"
        module_result = json.loads(module_result_path.read_text()) if module_result_path.is_file() else {}
        module_status = module_result.get("status", "NOT_COMPLETED")
        statuses.append({"module": name, "status": module_status})
        if module_status != PASS:
            blocked = True
            continue
        try:
            require(not blocked, "A later module bypasses an incomplete earlier module")
            accepted.append(validate_module(actual, prep, directory, spec, index,
                                            module_result, source, run, accepted))
        except Exception as error:
            validation_errors.append({"module": name, "error": repr(error)})
            blocked = True
    if status == "TWO_MODULES_FOUR_ENDPOINTS_PASS":
        try:
            require(len(accepted) == 2 and sum(len(row["endpoints"]) for row in accepted) == 4
                    and result["native_processes"] == 6
                    and result["dependency_compilations"] == result["dependency_replays"] == 0,
                    "Complete acceptance count differs")
        except Exception as error:
            validation_errors.append({"module": "complete-run", "error": repr(error)})
    historical = None
    prepared_path = prep / "packet/control.json"
    if prepared_path.is_file():
        try:
            prepared = json.loads(prepared_path.read_text())
            historical = prepared["retained_sharpness"]
            historical_pin = spec["retained_sharpness"]
            require(historical["status"] ==
                        "HISTORICAL_ACCEPTANCE_RETAINED_VERBATIM_NO_NEW_PROOF_EXECUTION"
                    and historical["carrier_commit"] == historical_pin["carrier_commit"] ==
                        "c031fe109a2429fcc40bea11b415445049eb6b93"
                    and historical["module"] == historical_pin["module"]
                    and historical["module"] not in MODULES
                    and historical["current_native_calls"] == 0
                    and historical["working_import"] is False,
                    "Original Sharpness must remain separate from current target acceptance")
            for relative, pin in historical_pin["files"].items():
                retained = target / "import-provenance/accepted-sharpness" / relative
                require(retained.is_file() and retained.stat().st_size == pin["bytes"]
                        and sha(retained) == pin["sha256"]
                        and historical["retained_files"][relative] ==
                            {"bytes": pin["bytes"], "sha256": pin["sha256"]},
                        "A historical Sharpness source/object/receipt was not retained verbatim")
            if result:
                require(result["retained_prior_acceptance"] == historical,
                        "Current outcome changed the historical acceptance summary")
        except Exception as error:
            validation_errors.append({"module": "historical-sharpness-retention", "error": repr(error)})
    if validation_errors:
        status = "PUBLICATION_VALIDATION_FAILED"
    publication = {
        "schema": "p196-r91-five-prefix-controls-publication-v1", "status": status,
        "gate_status": result.get("status"), "validation_errors": validation_errors,
        "source_commit": source, "workflow_run": int(run), "workflow_attempt": int(attempt),
        "branch": BRANCH, "module_statuses": statuses, "accepted_modules": accepted,
        "accepted_endpoints": [name for row in accepted for name in row["endpoints"]],
        "accepted_endpoint_groups": {
            "finite_local_model_obstructions": [name for row in accepted if row["module"] == MODULES[0]
                                                 for name in row["endpoints"]],
            "ordinary_carry_coupling_control": [name for row in accepted if row["module"] == MODULES[1]
                                                for name in row["endpoints"]],
        },
        "retained_prior_acceptance": historical,
        "new_native_processes": result.get("native_processes", 0),
        "historical_sharpness_native_calls": 0,
        "scope": "Current finite local model and ordinary carry control; historical Sharpness is retained separately without rerun; no P196 verdict.",
        "files": {str(path.relative_to(target)): {"bytes": path.stat().st_size, "sha256": sha(path)}
                  for path in sorted(target.rglob("*")) if path.is_file()},
    }
    (target / "publication-manifest.json").write_text(json.dumps(publication, indent=2) + "\n")
    git(repo, "config", "user.name", "github-actions[bot]")
    git(repo, "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    git(repo, "add", "--sparse", "--", str(target.relative_to(repo)))
    git(repo, "commit", "-m", "Preserve actual four-endpoint continuation and prior Sharpness evidence")
    published = git(repo, "rev-parse", "HEAD")
    git(repo, "push", "origin", "HEAD:refs/heads/" + BRANCH)
    print(json.dumps({"status": status, "commit": published, "path": str(target.relative_to(repo)),
                      "accepted_modules": len(accepted),
                      "accepted_endpoint_count": len(publication["accepted_endpoints"]),
                      "main_changed": False}))
    require(not validation_errors, "Evidence retained but publication validation failed: " + repr(validation_errors))


if __name__ == "__main__":
    main()
