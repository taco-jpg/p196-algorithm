#!/usr/bin/env python3
"""Publish only the exact review ref after source-transport identity checks."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
from import_source_bundle import identity, write_receipt

REVIEW_REF = "refs/heads/maintenance/subject-migration-candidate-20261224"

def validate(root, manifest_path, manifest_sha256, transport_path, commit, tree):
    identity(commit); identity(tree); identity(manifest_sha256, 64)
    raw = manifest_path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != manifest_sha256:
        raise ValueError("Publication manifest hash mismatch")
    manifest = json.loads(raw)
    transport = json.loads(transport_path.read_bytes())
    for label, value in [("manifest", manifest), ("transport receipt", transport)]:
        if value.get("candidate_commit") != commit or value.get("candidate_tree") != tree:
            raise ValueError(label + " candidate identity mismatch")
    if transport.get("manifest_sha256") != manifest_sha256 or transport.get("status") != "source-transport-passed":
        raise ValueError("Exact source transport did not pass")
    if transport.get("expected_candidate_commit") != commit or transport.get("expected_candidate_tree") != tree:
        raise ValueError("Source transport was not bound to the workflow candidate")
    if transport.get("main_updated") is not False or transport.get("native_verification") != "not-run":
        raise ValueError("Source transport receipt contains an unsupported acceptance claim")
    kind = subprocess.check_output(["git", "cat-file", "-t", commit], cwd=root, timeout=15).decode().strip()
    actual_tree = subprocess.check_output(["git", "rev-parse", commit + "^{tree}"], cwd=root, timeout=15).decode().strip()
    if kind != "commit" or actual_tree != tree:
        raise ValueError("Actual candidate object identity mismatch")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--transport-receipt", type=Path, required=True)
    parser.add_argument("--expected-commit", required=True)
    parser.add_argument("--expected-tree", required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    receipt = {"schema_version": 1, "status": "started", "ref": REVIEW_REF,
        "candidate_commit": args.expected_commit, "candidate_tree": args.expected_tree,
        "native_verification": "not-run", "main_updated": False}
    write_receipt(args.receipt, receipt)
    try:
        validate(Path.cwd(), args.manifest, args.manifest_sha256, args.transport_receipt,
                 args.expected_commit, args.expected_tree)
        expected_line = args.expected_commit + "\t" + REVIEW_REF
        preflight = subprocess.check_output(
            ["git", "ls-remote", "--heads", "origin", REVIEW_REF],
            timeout=60).decode("ascii")
        receipt["preflight_readback"] = preflight
        if preflight not in ("", expected_line, expected_line + "\n"):
            raise ValueError("Review ref already has a different or malformed identity")
        receipt["publication_action"] = (
            "create-absent-review-ref" if preflight == "" else "validate-already-exact-review-ref")
        write_receipt(args.receipt, receipt)
        if preflight == "":
            try:
                subprocess.run(
                    ["git", "push", "--no-follow-tags", "--progress", "origin",
                     args.expected_commit + ":" + REVIEW_REF],
                    check=True, timeout=600)
            except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
                # Reconcile remote state for evidence; the failed push stays failed.
                try:
                    receipt["after_failed_push_readback"] = subprocess.check_output(
                        ["git", "ls-remote", "--heads", "origin", REVIEW_REF],
                        timeout=120).decode("ascii")
                except Exception as readback_error:
                    receipt["after_failed_push_readback_error"] = {
                        "type": type(readback_error).__name__, "error": str(readback_error)}
                raise
        output = subprocess.check_output(
            ["git", "ls-remote", "--heads", "origin", REVIEW_REF],
            timeout=120).decode("ascii")
        if output not in (expected_line, expected_line + "\n"):
            raise ValueError("Published review ref does not match exact candidate")
        output = expected_line
        receipt.update(status="review-ref-published", readback=output)
        if os.environ.get("GITHUB_OUTPUT"):
            with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
                stream.write("candidate=" + args.expected_commit + "\n")
        result = 0
    except Exception as error:
        receipt.update(status="failed", error_type=type(error).__name__, error=str(error))
        if isinstance(error, subprocess.CalledProcessError):
            receipt["failed_command_returncode"] = error.returncode
        result = 1
    write_receipt(args.receipt, receipt)
    print(json.dumps(receipt))
    return result

if __name__ == "__main__":
    raise SystemExit(main())
