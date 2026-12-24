#!/usr/bin/env python3
"""Import hash-bound migration source objects; never run proofs or update main."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile


def git(*args, input=None):
    return subprocess.check_output(["git", *args], input=input)


def object_id(value):
    if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{40}", value):
        raise ValueError("An exact Git object identity is required")
    return value


def payload_path(value):
    path = PurePosixPath(value)
    if path.is_absolute() or ".." in path.parts or str(path) != value:
        raise ValueError("Unsafe source transport path")
    return value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    raw = args.manifest.read_bytes()
    if hashlib.sha256(raw).hexdigest() != args.sha256:
        raise SystemExit("The source transport manifest differs from its pinned identity")
    document = json.loads(raw)
    if document.get("schema_version") != 1:
        raise SystemExit("Unsupported source transport schema")
    target = object_id(document["candidate_commit"])
    tree = object_id(document["candidate_tree"])
    receipt = {"schema_version": 1, "candidate_commit": target,
               "candidate_tree": tree, "manifest_sha256": args.sha256,
               "native_verification": "not-run", "main_updated": False,
               "purpose": "Exact source object transport only", "bundles": []}
    with tempfile.TemporaryDirectory(prefix="p196-migration-source-") as temporary:
        for index, bundle in enumerate(document["bundles"]):
            prerequisites = bundle.get("prerequisites", [bundle.get("prerequisite")])
            if not isinstance(prerequisites, list) or not prerequisites:
                raise SystemExit("Bundle requires an explicit prerequisite list")
            for prerequisite in prerequisites:
                prerequisite = object_id(prerequisite)
                if subprocess.run(["git", "cat-file", "-e", prerequisite + "^{commit}"],
                                  stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
                    subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", prerequisite], check=True)
            path = Path(temporary) / (str(index) + ".bundle")
            digest = hashlib.sha256()
            size = 0
            with path.open("wb") as stream:
                for part in bundle["parts"]:
                    carrier = object_id(part["carrier_commit"])
                    payload = payload_path(part["path"])
                    expected_blob = object_id(part["git_blob"])
                    actual_blob = git("rev-parse", carrier + ":" + payload).decode().strip()
                    if actual_blob != expected_blob:
                        raise SystemExit("Source part Git identity mismatch: " + payload)
                    data = git("cat-file", "blob", expected_blob)
                    if len(data) != part["bytes"] or hashlib.sha256(data).hexdigest() != part["sha256"]:
                        raise SystemExit("Source part byte identity mismatch: " + payload)
                    digest.update(data)
                    size += len(data)
                    stream.write(data)
            if size != bundle["bytes"] or digest.hexdigest() != bundle["sha256"]:
                raise SystemExit("Reassembled source bundle identity mismatch")
            subprocess.run(["git", "bundle", "verify", str(path)], check=True)
            imported = git("bundle", "unbundle", str(path)).decode()
            source = object_id(bundle["source_commit"])
            expected_tree = object_id(bundle["tree"])
            if git("rev-parse", source + "^{tree}").decode().strip() != expected_tree:
                raise SystemExit("Imported source commit tree mismatch")
            receipt["bundles"].append({"source_commit": source, "tree": expected_tree,
                "sha256": digest.hexdigest(), "bytes": size, "unbundle_output": imported})
        if git("rev-parse", target + "^{tree}").decode().strip() != tree:
            raise SystemExit("Final candidate tree mismatch")
    receipt["status"] = "source-transport-passed"
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "candidate_commit": target,
                      "candidate_tree": tree, "native_verification": "not-run", "main_updated": False}))


if __name__ == "__main__":
    main()
