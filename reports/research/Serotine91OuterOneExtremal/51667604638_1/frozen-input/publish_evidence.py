#!/usr/bin/env python3
"""Publish actual Extremal evidence on its isolated branch, including failures."""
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
BRANCH = "research/serotine91-outer-one-extremal-verify-20261224"
ROOT = "research/checkpoints/serotine91-outer-one-extremal-verification-20261224"
MODULE = "P196.Direct196Nongrowth.OuterOneExtremal"
MODULE_PATH = Path(MODULE.replace(".", "/"))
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

def validate_pass(actual, prep, directory, spec, result, source_commit, workflow_run):
    controller = load("r91_extremal_publisher_driver", directory / "extremal_gate.py")
    helper = load("r91_extremal_publisher_helper", directory / "successor_gate.py")
    require(result["status"] == PASS and result["module"] == MODULE
            and result["source_commit"] == source_commit and str(result["workflow_run"]) == workflow_run,
            "Accepted module source/run differs")
    require(result["endpoints"] == spec["endpoints"] and len(result["endpoints"]) == 6
            and result["explicit_type_examples"] == spec["type_examples"]
            and result["full_type_examples"] == 6, "Exact six intended endpoints differ")
    require(result["native_processes"] == 3 and result["dependency_replay_records"] == []
            and result["dependency_compilations"] == result["dependency_replays"] == 0,
            "Unexpected proof processes")
    control_path = prep / "packet/control.json"
    control = json.loads(control_path.read_text())
    require(sha(control_path) == result["control_sha256"]
            and result["driver_sha256"] == sha(directory / "extremal_gate.py")
            and sha(actual / "evidence/control.json") == result["control_sha256"],
            "Actual control/driver differs")
    require(control["module"] == MODULE and control["imports"] == spec["imports"]
            and control["endpoints"] == spec["endpoints"]
            and control["type_examples"] == spec["type_examples"]
            and all(control[k] == spec[k] for k in ["toolchain", "checker_commit", "runtime"]),
            "Prepared target/audit/runtime scope differs")
    lean = actual / "work" / MODULE_PATH.with_suffix(".lean")
    obj = lean.with_suffix(".olean")
    audit = actual / "ImportedAudit.lean"
    require(sha(lean) == result["source_sha256"] == spec["source"]["sha256"]
            and lean.stat().st_size == spec["source"]["bytes"]
            and sha(obj) == result["object_sha256"] and obj.stat().st_size == result["object_bytes"],
            "Actual final source/object differs")
    require(audit.read_text() == controller.expected_audit(control)
            and sha(audit) == result["imported_audit_sha256"] == spec["imported_audit"]["sha256"],
            "Actual full-type imported audit differs")
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(lean)],
                [checker, "-v", MODULE],
                [compiler, "-DwarningAsError=true", "-j1", str(audit)]]
    require(len(result["records"]) == 3, "Three actual target stages required")
    for stage, command, record in zip(["compile", "replay", "audit"], commands, result["records"]):
        saved = json.loads((actual / "evidence" / (stage + ".json")).read_text())
        require(saved == record and record["stage"] == stage and record["status"] == "PASS"
                and record["exit_code"] == 0 and record["command"] == command
                and record["cwd"] == record["LEAN_PATH"] == str(actual / "work")
                and record["LEAN_NUM_THREADS"] == "1" and record["limits"] == helper.LIMITS,
                "Actual strict/replay/type-audit command differs")
        require(record["source_sha256"] == result["source_sha256"]
                and record["object_sha256"] == result["object_sha256"]
                and record["audit_source_sha256"] == result["imported_audit_sha256"]
                and record["dependency_reuse_sha256"] == sha(actual / "evidence/dependency-reuse.json")
                and record["log_sha256"] == sha(actual / "evidence" / (stage + ".log")),
                "Actual receipt source/object/audit/log differs")
        if stage in {"replay", "audit"}:
            require(record["input_object_sha256"] == result["object_sha256"],
                    "Replay/audit did not consume the same emitted object")
    axioms = helper.parse_axioms((actual / "evidence/audit.log").read_text(), spec["endpoints"])
    require(axioms == result["axioms"], "Actual imported axioms differ")
    reuse = json.loads((actual / "evidence/dependency-reuse.json").read_text())
    require(reuse["dependencies"] == control["dependencies"]
            and reuse["dependency_compilations"] == 0 and reuse["dependency_replay_only"] == [],
            "Accepted imports were changed or executed")
    for name, pin in control["dependencies"].items():
        for suffix, key in [(".lean", "source_sha256"), (".olean", "object_sha256")]:
            require(sha(actual / "work" / Path(name.replace(".", "/")).with_suffix(suffix)) == pin[key],
                    "Actual accepted import changed")
    require(helper.NATIVE_PROCESSES == 0, "Publication validation cannot launch proof processes")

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
    target = repo / "reports/research/Serotine91OuterOneExtremal" / (run + "_" + attempt)
    require(not target.exists(), "Run evidence already exists")
    target.mkdir(parents=True)
    directory = repo / ROOT
    spec = json.loads((directory / "input.json").read_text())
    manifest = json.loads((directory / "payload_manifest.json").read_text())
    for name in sorted(set(manifest["files"]) | {"payload_manifest.json"}):
        copy(directory / name, target / "frozen-input" / name)
    prep, actual = temp / "r91-extremal-prepare", temp / "r91-extremal-run"
    copy(prep / "preparation.json", target / "preparation.json")
    copy(prep / "packet/control.json", target / "prepared-control.json")
    copy_tree(prep / "packet/provenance", target / "import-provenance")
    copy(temp / "r91-extremal-preflight/result.json", target / "preflight-result.json")
    copy(temp / "r91-extremal-runtime-receipt.json", target / "runtime-receipt.json")
    copy(actual / "result.json", target / "result.json")
    copy_tree(actual / "evidence", target / "evidence")
    copy(actual / "ImportedAudit.lean", target / "ImportedAudit.lean")
    if (actual / "work").is_dir():
        copy_tree(actual / "work", target / "actual-files")
    else:
        copy_tree(prep / "packet/work", target / "prepared-files")
    result = json.loads((actual / "result.json").read_text()) if (actual / "result.json").is_file() else {}
    status = result.get("status", "GATE_NOT_STARTED")
    accepted, validation_error = [], None
    if status == PASS:
        try:
            validate_pass(actual, prep, directory, spec, result, source, run)
            accepted = spec["endpoints"]
        except Exception as error:
            validation_error = repr(error)
            status = "PUBLICATION_VALIDATION_FAILED"
    publication = {
        "schema": "p196-r91-outer-one-extremal-publication-v1", "status": status,
        "gate_status": result.get("status"), "validation_error": validation_error,
        "source_commit": source, "workflow_run": int(run), "workflow_attempt": int(attempt),
        "branch": BRANCH, "accepted_endpoints": accepted,
        "scope": "Exact six Extremal statements only; accepted imports copied; no first-hit, occurrence or P196 verdict.",
        "files": {str(path.relative_to(target)): {"bytes": path.stat().st_size, "sha256": sha(path)}
                  for path in sorted(target.rglob("*")) if path.is_file()},
    }
    (target / "publication-manifest.json").write_text(json.dumps(publication, indent=2) + "\n")
    git(repo, "config", "user.name", "github-actions[bot]")
    git(repo, "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    git(repo, "add", "--sparse", "--", str(target.relative_to(repo)))
    git(repo, "commit", "-m", "Preserve actual OuterOneExtremal verification evidence")
    published = git(repo, "rev-parse", "HEAD")
    git(repo, "push", "origin", "HEAD:refs/heads/" + BRANCH)
    print(json.dumps({"status": status, "commit": published, "path": str(target.relative_to(repo)),
                      "accepted_endpoint_count": len(accepted), "main_changed": False}))
    require(validation_error is None, "Evidence retained but publication validation failed: " + str(validation_error))

if __name__ == "__main__":
    main()
