#!/usr/bin/env python3
"""Publish actual r91 stage files to the assigned isolated branch, never to main."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

BRANCH = "research/serotine91-mixed-prefix-verify-20261224"
ROOT = "research/checkpoints/serotine91-mixed-prefix-verification-20261224"
MODULE_PATH = Path("P196/Actual196NongrowthAdjacency/MixedPredecessorPrefix")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def git(repo, *args):
    return subprocess.run(["git", *args], cwd=repo, check=True, stdout=subprocess.PIPE, text=True).stdout.strip()

def copy(source, target):
    if source.is_file():
        require(not source.is_symlink(), "Evidence symbolic link rejected")
        target.parent.mkdir(parents=True, exist_ok=True)
        require(not target.exists(), "Never overwrite an earlier evidence file")
        shutil.copyfile(source, target)
        require(source.read_bytes() == target.read_bytes(), "Evidence copy mismatch")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--runner-temp", type=Path, required=True)
    args = parser.parse_args()
    repo, temp = args.repo.resolve(), args.runner_temp.resolve()
    require(os.environ.get("GITHUB_ACTIONS") == "true" and os.environ.get("GITHUB_REF_NAME") == BRANCH,
            "Publication only on the assigned isolated hosted branch")
    run, attempt, source = (os.environ[name] for name in ["GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA"])
    require(run.isdecimal() and attempt.isdecimal() and re.fullmatch("[0-9a-f]{40}", source),
            "Actual GitHub run/source identity required")
    require(git(repo, "rev-parse", "HEAD") == source, "Source checkout moved before evidence publication")
    require(not git(repo, "status", "--porcelain"), "Publication requires a clean source checkout")
    target = repo / "reports/research/Serotine91MixedPredecessorPrefix" / (run + "_" + attempt)
    require(not target.exists(), "Run receipt already exists")
    target.mkdir(parents=True)
    for name in ["input.json", "payload_manifest.json", "controller_delta.json", "ImportedAudit.lean.txt",
                 "prefix_gate.py", "prepare_packet.py", "publish_evidence.py",
                 "sources/MixedPredecessorPrefix.lean.txt", "sources/MixedPredecessorPrefix.original.lean.txt",
                 "repair1.json"]:
        copy(repo / ROOT / name, target / "frozen-input" / name)
    copy(temp / "r91-prepare/preparation.json", target / "preparation.json")
    copy(temp / "r91-prepare/packet/control.json", target / "prepared-control.json")
    copy(temp / "r91-preflight/result.json", target / "preflight-result.json")
    copy(temp / "r91-runtime-receipt.json", target / "runtime-receipt.json")
    actual = temp / "r91-run"
    copy(actual / "result.json", target / "result.json")
    for stage in ["compile", "replay", "audit"]:
        for suffix in [".json", ".log"]:
            copy(actual / "evidence" / (stage + suffix), target / "evidence" / (stage + suffix))
    copy(actual / "evidence/dependency-reuse.json", target / "evidence/dependency-reuse.json")
    copy(actual / "evidence/control.json", target / "evidence/control.json")
    copy(actual / "ImportedAudit.lean", target / "ImportedAudit.lean.txt")
    for suffix in [".lean", ".olean"]:
        copy(actual / "work" / MODULE_PATH.with_suffix(suffix),
             target / "new-target" / ("MixedPredecessorPrefix" + suffix))
    result = json.loads((actual / "result.json").read_text()) if (actual / "result.json").is_file() else {}
    status = result.get("status", "GATE_NOT_STARTED")
    accepted = []
    if status == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS":
        spec = json.loads((repo / ROOT / "input.json").read_text())
        require(result["source_commit"] == source and str(result["workflow_run"]) == run,
                "Gate result has a different source/run")
        require(result["endpoints"] == spec["endpoints"] and len(result["endpoints"]) == 6,
                "Exact six endpoints differ")
        require(result["source_sha256"] == spec["source"]["sha256"], "Target source differs")
        require(result["full_type_examples"] == spec["imported_audit"]["full_type_examples"] == 6
                and result["imported_audit_sha256"] == spec["imported_audit"]["sha256"]
                and sha(actual / "ImportedAudit.lean") == spec["imported_audit"]["sha256"],
                "Frozen full-type imported audit differs")
        require(result["native_processes"] == 3 and result["dependency_replay_records"] == [],
                "Unexpected additional proof processes")
        require(len(result["records"]) == 3, "Three actual new-target stages required")
        for stage, record in zip(["compile", "replay", "audit"], result["records"]):
            require(record["stage"] == stage and record["status"] == "PASS" and record["exit_code"] == 0,
                    "Actual strict/replay/audit stage did not pass")
            saved = json.loads((actual / "evidence" / (stage + ".json")).read_text())
            require(saved == record and sha(actual / "evidence" / (stage + ".log")) == record["log_sha256"],
                    "Original stage receipt/log differs")
            require(record["object_sha256"] == result["object_sha256"], "Compiled/replayed object differs")
        require(sha(actual / "work" / MODULE_PATH.with_suffix(".olean")) == result["object_sha256"],
                "Final object differs")
        require(set(result["axioms"]) == set(spec["endpoints"])
                and all(set(v) <= ALLOWED for v in result["axioms"].values()), "Imported audit differs")
        accepted = spec["endpoints"]
    manifest = {
        "schema": "p196-r91-mixed-prefix-actual-publication-v1",
        "status": status, "source_commit": source, "workflow_run": int(run), "workflow_attempt": int(attempt),
        "branch": BRANCH, "accepted_endpoints": accepted,
        "scope": "Owner10/25 MixedPredecessorPrefix with one pinned proof repair and six unchanged statements. Existing imports reused; no P196 verdict.",
        "files": {str(path.relative_to(target)): {"bytes": path.stat().st_size, "sha256": sha(path)}
                  for path in sorted(target.rglob("*")) if path.is_file()},
    }
    (target / "publication-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    git(repo, "config", "user.name", "github-actions[bot]")
    git(repo, "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    git(repo, "add", "--sparse", "--", str(target.relative_to(repo)))
    git(repo, "commit", "-m", "Preserve actual MixedPredecessorPrefix gate evidence")
    published = git(repo, "rev-parse", "HEAD")
    git(repo, "push", "origin", "HEAD:refs/heads/" + BRANCH)
    print(json.dumps({"status": status, "commit": published, "path": str(target.relative_to(repo)),
                      "accepted_endpoint_count": len(accepted), "main_changed": False}))

if __name__ == "__main__":
    main()
