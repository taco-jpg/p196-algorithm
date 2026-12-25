#!/usr/bin/env python3
"""Publish one diagnostic outcome, always with zero accepted endpoints."""
from __future__ import annotations
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path("research/checkpoints/serotine91-six-saved-component-verification-20261224")
REPORT = Path("reports/research/Serotine91SixSavedComponentDiagnostic")
BRANCH = "research/serotine91-six-saved-component-verify-20261224"

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--runner-temp", type=Path, required=True)
    args = parser.parse_args()
    repo, temp = args.repo.resolve(), args.runner_temp.resolve()
    spec = importlib.util.spec_from_file_location("r91_existing_publication_helpers",
                                                  repo / ROOT / "publish_evidence.py")
    base = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(base)
    require, git, copy, copy_tree, sha = base.require, base.git, base.copy, base.copy_tree, base.sha
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REF_NAME") == BRANCH, "Wrong isolated diagnostic branch")
    run, attempt, source = (os.environ[k] for k in ["GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA"])
    require(run.isdecimal() and attempt.isdecimal() and re.fullmatch("[0-9a-f]{40}", source),
            "Actual run/source identity required")
    require(git(repo, "rev-parse", "HEAD") == source, "Source checkout moved")
    require(not git(repo, "status", "--porcelain"), "Publication requires a clean source checkout")
    target = repo / REPORT / (run + "_" + attempt)
    require(not target.exists(), "Diagnostic evidence already exists")
    target.mkdir(parents=True)
    directory = repo / ROOT
    manifest = json.loads((directory / "payload_manifest.json").read_text())
    config = json.loads((directory / "diagnostic/diagnostic.json").read_text())
    for name in sorted(set(manifest["files"]) | {"payload_manifest.json"}):
        copy(directory / name, target / "frozen-input" / name)
    prep = temp / "r91-six-saved-component-prepare"
    actual = temp / "r91-six-saved-component-diagnostic"
    copy(prep / "preparation.json", target / "preparation.json")
    copy(prep / "packet/control.json", target / "prepared-control.json")
    copy_tree(prep / "packet/provenance", target / "import-provenance")
    copy(temp / "r91-six-saved-component-preflight/result.json", target / "preflight-result.json")
    copy(temp / "r91-six-saved-component-runtime-receipt.json", target / "runtime-receipt.json")
    copy_tree(actual, target / "diagnostic")
    result = json.loads((actual / "result.json").read_text()) if (actual / "result.json").is_file() else {}
    status = result.get("status", "DIAGNOSTIC_NOT_STARTED")
    errors = []
    try:
        require(result.get("accepted_modules", []) == [] and result.get("accepted_endpoints", []) == []
                and result.get("proof_acceptance_credit", 0) == 0, "Diagnostic cannot accept proofs")
        require(result.get("native_processes", 0) in [0, 1], "Diagnostic invocation count differs")
        receipt_path = actual / "evidence/diagnostic_compile.json"
        if receipt_path.is_file():
            record = json.loads(receipt_path.read_text())
            log = actual / "evidence/diagnostic_compile.log"
            require(record["log_sha256"] == sha(log), "Diagnostic log identity differs")
            require(record["source_sha256"] == config["source_after"]["sha256"], "Diagnostic source differs")
            require(record["limits"] == config["invariants"]["limits"], "Resource limits differ")
            require(result["record"] == record and result["native_processes"] == 1,
                    "Result/receipt binding differs")
            require(result["new_replays"] == result["new_imported_audits"] == result["old_native_calls"] == 0,
                    "A diagnostic invoked an extra proof stage")
            require(record["command"][1:3] == ["-o0", "-e0"], "Unbuffered wrapper differs")
            source_path = actual / "validated/work/P196/Direct196Nongrowth/NeighborSixSavedComponent.lean"
            require(source_path.stat().st_size == config["source_after"]["bytes"]
                    and sha(source_path) == config["source_after"]["sha256"], "Recorded source mismatch")
            require(sha(actual / "original-source.lean") == config["source_before"]["sha256"],
                    "Original component source was not retained exactly")
        else:
            require(result.get("native_processes", 0) == 0, "Missing native diagnostic receipt")
    except Exception as error:
        errors.append(repr(error))
        status = "DIAGNOSTIC_PUBLICATION_VALIDATION_FAILED"
    publication = {
        "schema": "p196-r91-six-component-diagnostic-publication-v1",
        "status": status, "source_commit": source, "workflow_run": int(run),
        "workflow_attempt": int(attempt), "branch": BRANCH, "validation_errors": errors,
        "native_processes": result.get("native_processes", 0), "old_native_calls": 0,
        "accepted_modules": [], "accepted_endpoints": [], "proof_acceptance_credit": 0,
        "last_observed_marker": result.get("last_observed_marker"),
        "scope": "One resource-bounded diagnostic compile; no proof acceptance or all-time claim",
        "files": {str(path.relative_to(target)): {"bytes": path.stat().st_size, "sha256": sha(path)}
                  for path in sorted(target.rglob("*")) if path.is_file()},
    }
    (target / "publication-manifest.json").write_text(json.dumps(publication, indent=2) + "\n")
    git(repo, "config", "user.name", "github-actions[bot]")
    git(repo, "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    git(repo, "add", "--sparse", "--", str(target.relative_to(repo)))
    git(repo, "commit", "-m", "Preserve restricted component declaration diagnostic with zero proof credit")
    published = git(repo, "rev-parse", "HEAD")
    git(repo, "push", "origin", "HEAD:refs/heads/" + BRANCH)
    print(json.dumps({"status": status, "commit": published, "path": str(target.relative_to(repo)),
                      "native_processes": result.get("native_processes", 0),
                      "accepted_endpoint_count": 0, "proof_acceptance_credit": 0,
                      "last_observed_marker": result.get("last_observed_marker"), "main_changed": False}))
    require(not errors, "Diagnostic evidence retained with validation errors: " + repr(errors))

if __name__ == "__main__":
    main()
