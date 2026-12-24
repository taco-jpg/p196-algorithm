#!/usr/bin/env python3
"""Import exact source bundles. No proof execution or working/main ref updates."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile

def git(*args):
    return subprocess.check_output(["git", *args])

def identity(value, length=40):
    if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{" + str(length) + "}", value):
        raise ValueError("An exact object or content identity is required")
    return value

def payload_path(value):
    if not isinstance(value, str) or not value or "\x00" in value:
        raise ValueError("Unsafe source transport path")
    path = PurePosixPath(value)
    if path.is_absolute() or ".." in path.parts or str(path) != value or value == ".":
        raise ValueError("Unsafe source transport path")
    return value

def ensure_commit(commit):
    identity(commit)
    exists = subprocess.run(["git", "cat-file", "-e", commit],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
    if not exists:
        subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", commit],
                       check=True, timeout=120)
    if git("cat-file", "-t", commit).decode().strip() != "commit":
        raise ValueError("Pinned object is not a commit: " + commit)

def bundle_prerequisites(path):
    result = []
    with path.open("rb") as stream:
        if stream.readline().rstrip(b"\n") not in {b"# v2 git bundle", b"# v3 git bundle"}:
            raise ValueError("Unsupported Git bundle signature")
        while True:
            raw = stream.readline()
            if not raw:
                raise ValueError("Unterminated Git bundle header")
            if raw == b"\n":
                break
            if raw.startswith(b"@object-format=") and raw.rstrip(b"\n") != b"@object-format=sha1":
                raise ValueError("Unsupported Git bundle object format")
            if raw.startswith(b"-"):
                result.append(identity(raw[1:].split(b" ", 1)[0].decode("ascii")))
    if len(set(result)) != len(result):
        raise ValueError("Duplicate Git bundle prerequisites")
    return set(result)

def write_receipt(path, receipt):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".pending")
    temporary.write_text(json.dumps(receipt, indent=2) + "\n")
    temporary.replace(path)

def validate_document(document, expected_commit, expected_tree):
    if document.get("schema_version") != 1:
        raise ValueError("Unsupported source transport schema")
    if identity(document["candidate_commit"]) != expected_commit or identity(document["candidate_tree"]) != expected_tree:
        raise ValueError("Manifest candidate does not match the expected workflow identity")
    bundles = document.get("bundles")
    if not isinstance(bundles, list) or not bundles:
        raise ValueError("No exact source bundles declared")
    for bundle in bundles:
        identity(bundle["source_commit"]); identity(bundle["tree"]); identity(bundle["sha256"], 64)
        prerequisites = bundle.get("prerequisites")
        if not isinstance(prerequisites, list) or not prerequisites or len(set(prerequisites)) != len(prerequisites):
            raise ValueError("Explicit unique bundle prerequisites are required")
        for prerequisite in prerequisites:
            identity(prerequisite)
        if type(bundle["bytes"]) is not int or bundle["bytes"] <= 0:
            raise ValueError("Invalid bundle size")
        if not isinstance(bundle.get("parts"), list) or not bundle["parts"]:
            raise ValueError("No source parts declared")
        for part in bundle["parts"]:
            identity(part["carrier_commit"]); identity(part["git_blob"]); identity(part["sha256"], 64)
            payload_path(part["path"])
            if type(part["bytes"]) is not int or part["bytes"] <= 0:
                raise ValueError("Invalid source part size")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--expected-commit", required=True)
    parser.add_argument("--expected-tree", required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    receipt = {"schema_version": 1, "status": "started",
        "started_at": datetime.now(timezone.utc).isoformat(),
        "expected_candidate_commit": args.expected_commit,
        "expected_candidate_tree": args.expected_tree,
        "manifest_sha256": args.sha256, "native_verification": "not-run",
        "main_updated": False, "purpose": "Exact source object transport only", "bundles": []}
    write_receipt(args.receipt, receipt)
    try:
        target = identity(args.expected_commit)
        tree = identity(args.expected_tree)
        identity(args.sha256, 64)
        raw = args.manifest.read_bytes()
        if hashlib.sha256(raw).hexdigest() != args.sha256:
            raise ValueError("Source transport manifest differs from pinned identity")
        document = json.loads(raw)
        validate_document(document, target, tree)
        receipt.update(candidate_commit=target, candidate_tree=tree)
        acquired = set()
        with tempfile.TemporaryDirectory(prefix="p196-migration-source-") as temporary:
            for index, bundle in enumerate(document["bundles"]):
                for prerequisite in bundle["prerequisites"]:
                    ensure_commit(prerequisite)
                path = Path(temporary) / (str(index) + ".bundle")
                digest = hashlib.sha256()
                size = 0
                with path.open("wb") as stream:
                    for part in bundle["parts"]:
                        carrier, payload = part["carrier_commit"], part["path"]
                        if carrier not in acquired:
                            ensure_commit(carrier)
                            acquired.add(carrier)
                        actual = git("rev-parse", carrier + ":" + payload).decode().strip()
                        if actual != part["git_blob"]:
                            raise ValueError("Source part Git identity mismatch: " + payload)
                        data = git("cat-file", "blob", actual)
                        if len(data) != part["bytes"] or hashlib.sha256(data).hexdigest() != part["sha256"]:
                            raise ValueError("Source part byte identity mismatch: " + payload)
                        digest.update(data); size += len(data); stream.write(data)
                if size != bundle["bytes"] or digest.hexdigest() != bundle["sha256"]:
                    raise ValueError("Reassembled source bundle identity mismatch")
                if bundle_prerequisites(path) != set(bundle["prerequisites"]):
                    raise ValueError("Actual bundle prerequisites differ from the declared exact set")
                subprocess.run(["git", "bundle", "verify", str(path)], check=True)
                heads = {row.split()[0] for row in git("bundle", "list-heads", str(path)).decode().splitlines()}
                if bundle["source_commit"] not in heads:
                    raise ValueError("Expected source commit is not an advertised bundle head")
                imported = git("bundle", "unbundle", str(path)).decode()
                ensure_commit(bundle["source_commit"])
                if git("rev-parse", bundle["source_commit"] + "^{tree}").decode().strip() != bundle["tree"]:
                    raise ValueError("Imported source commit tree mismatch")
                receipt["bundles"].append({"source_commit": bundle["source_commit"],
                    "tree": bundle["tree"], "sha256": digest.hexdigest(), "bytes": size,
                    "prerequisites": bundle["prerequisites"], "unbundle_output": imported})
                write_receipt(args.receipt, receipt)
            ensure_commit(target)
            if git("rev-parse", target + "^{tree}").decode().strip() != tree:
                raise ValueError("Final candidate tree mismatch")
        receipt["status"] = "source-transport-passed"
        result = 0
    except Exception as error:
        receipt.update(status="source-transport-failed", error_type=type(error).__name__, error=str(error))
        if isinstance(error, subprocess.CalledProcessError):
            receipt["failed_command_returncode"] = error.returncode
            receipt["failed_command"] = error.cmd
        result = 1
    receipt["finished_at"] = datetime.now(timezone.utc).isoformat()
    write_receipt(args.receipt, receipt)
    print(json.dumps({key:receipt.get(key) for key in ["status", "candidate_commit", "candidate_tree",
        "native_verification", "main_updated", "error"]}))
    return result

if __name__ == "__main__":
    raise SystemExit(main())
