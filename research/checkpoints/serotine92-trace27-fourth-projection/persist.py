#!/usr/bin/env python3
"""Retain actual native evidence even when proof or metadata checks fail."""
import json, os, pathlib, shutil, subprocess, sys, tarfile, traceback
from gate import ROOT, HERE, OUT, collect, run, save, sha, capture

BRANCH = "research/serotine92-trace27-fourth-projection-verify-20261224"
DEST = HERE / "evidence" / ("run-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"])

def execute(name, command, timeout=900):
    try:
        run(name, command, timeout=timeout)
    except BaseException as error:
        receipt_path = OUT / (name + ".json")
        receipt = json.loads(receipt_path.read_text()) if receipt_path.exists() else {}
        receipt.update(status="failed", exception=repr(error))
        return receipt
    return {**json.loads((OUT / (name + ".json")).read_text()), "status": "passed"}

def main():
    assert os.environ["GITHUB_REF_NAME"] == BRANCH, "Evidence publication is restricted to the finite CI branch"
    head = capture("publication-source-head", ["git", "rev-parse", "HEAD"]).decode().strip()
    assert head == os.environ["GITHUB_SHA"], "Unexpected source checkout"
    collect()
    DEST.mkdir(parents=True, exist_ok=True)
    archive = DEST / "actual-evidence.tar.gz"
    with tarfile.open(archive, "w:gz") as stream:
        for path in sorted(OUT.rglob("*")):
            if path.is_file():
                stream.add(path, arcname=str(path.relative_to(OUT)), recursive=False)
    assert archive.stat().st_size < 95000000
    # The original91 manifest stays in its repaired original full-path context.
    # Its unchanged intake bytes remain inside the actual evidence archive.
    for name in ["acceptance.json", "verification.json", "offline-verification.json",
                 "native-module-results.json", "import-intake.json", "preflight.json",
                 "SHA256SUMS.json", "official-checker-identity.json", "original-kernel-replay-ok.json",
                 "accepted-residual-acceptance.json", "accepted-residual-verification.json",
                 "accepted-residual-offline-verification.json", "accepted-residual-native-module-results.json",
                 "accepted-residual-import-intake.json", "accepted-residual-official-checker-identity.json",
                 "accepted-scalar-native-module-results.json", "accepted-scalar-offline-verification.json",
                 "accepted-scalar-official-checker-identity.json", "accepted-scalar-import-intake.json",
                 "accepted-scalar-poststate-verify.json",
                 "accepted-physical-native-module-results.json", "accepted-physical-offline-verification.json",
                 "accepted-physical-official-checker-identity.json", "accepted-physical-poststate-verify.json",
                 "accepted-physical-import-intake.json"]:
        path = OUT / name
        if path.exists():
            shutil.copy2(path, DEST / name)
    summary = {"verified_source_commit": os.environ["GITHUB_SHA"],
        "verification_route": "offline-direct-native", "active_source_integration": False,
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "mathematical_acceptance": json.loads((OUT / "acceptance.json").read_text()) if (OUT / "acceptance.json").exists() else None,
        "archive_sha256": sha(archive.read_bytes()), "archive_bytes": archive.stat().st_size,
        "p196": "UNRESOLVED"}
    (DEST / "SUMMARY.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    checks = []
    commands = [
        ("maintenance-tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
        ("catalog-write", ["python3", "tools/research_catalog.py", "--write"]),
        ("catalog-check", ["python3", "tools/research_catalog.py", "--check"]),
        ("references-check", ["python3", "tools/check_references.py", "--check"]),
        ("checkpoints-check", ["python3", "tools/audit_checkpoints.py", "--check"]),
        ("preservation-check", ["python3", "tools/audit_preservation.py", "--check"]),
    ]
    # Metadata output stays outside the worktree until all checks have completed.
    for name, command in commands:
        checks.append(execute("publication-" + name, command))
    metadata_dir = DEST / "metadata"
    metadata_dir.mkdir(exist_ok=True)
    for path in sorted(OUT.glob("publication-*")):
        if path.is_file():
            shutil.copy2(path, metadata_dir / path.name)
    metadata = {"status": "passed" if all(r["status"] == "passed" for r in checks) else "incomplete-evidence-checkpoint-only",
                "checks": checks, "active_main_changed": False,
                "native_acceptance_separate": True, "active_source_integration": False, "verification_route": "offline-direct-native"}
    (DEST / "publication_metadata.json").write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n")
    # Index the final receipt and raw logs before committing. Never discard native
    # evidence merely because a metadata check failed.
    final_checks = [
        execute("publication-final-catalog-write", ["python3", "tools/research_catalog.py", "--write"]),
        execute("publication-final-catalog-check", ["python3", "tools/research_catalog.py", "--check"]),
    ]
    if any(r["status"] != "passed" for r in final_checks):
        metadata["status"] = "incomplete-evidence-checkpoint-only"
        metadata["final_catalog_errors"] = final_checks
        (DEST / "publication_metadata.json").write_text(json.dumps(metadata, indent=2, sort_keys=True) + "\n")
        for path in sorted(OUT.glob("publication-final-*")):
            if path.is_file():
                shutil.copy2(path, metadata_dir / path.name)
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS
    run("publication-stage", ["git", "add", "--", str(DEST.relative_to(ROOT)), *OUTPUTS], timeout=60)
    run("publication-commit", ["git", "-c", "user.name=github-actions[bot]",
        "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
        "commit", "-m", "Preserve actual R92 offline trace27 fourth-projection verification evidence [skip ci]"], timeout=120)
    commit = capture("publication-committed-head", ["git", "rev-parse", "HEAD"]).decode().strip()
    observed = capture("publication-remote-head", ["git", "ls-remote", "--heads", "origin", "refs/heads/" + BRANCH], timeout=30).decode().strip()
    assert observed and observed.split()[0] == os.environ["GITHUB_SHA"], "Finite ref advanced; preserve artifact without overwriting its head"
    run("publication-push", ["git", "push", "origin", "HEAD:refs/heads/" + BRANCH], timeout=180)
    save("publication-result.json", {"permanent_evidence_commit": commit,
         "metadata_status": metadata["status"], **summary})
    print(json.dumps({"permanent_evidence_commit": commit, "metadata_status": metadata["status"], **summary}), flush=True)
    if metadata["status"] != "passed":
        raise SystemExit("Native evidence committed; canonical metadata remains incomplete")

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        (OUT / "failure-publication.log").write_text(traceback.format_exc())
        save("failure-publication.json", {"status": "failed", "exception": repr(error), "p196": "UNRESOLVED"})
        raise
