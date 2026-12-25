#!/usr/bin/env python3
"""Preserve the new record-handoff check outputs as immutable Git blobs."""
import base64
import hashlib
import json
import os
from pathlib import Path
import urllib.request

def need(condition, message):
    if not condition:
        raise ValueError(message)

def main():
    need(os.environ["GITHUB_REPOSITORY"] == "taco-jpg/p196-algorithm",
         "Unexpected repository")
    need(os.environ["GITHUB_REF"] == "refs/heads/research/41ada-reverse-record-handoff-check1",
         "Unexpected branch")
    need(os.environ["GITHUB_RUN_ATTEMPT"] == "1", "Only the first execution is authorized")
    directory = Path("record_handoff_result")
    need(directory.is_dir() and not directory.is_symlink(), "Result directory absent")
    names = sorted(p.name for p in directory.iterdir())
    need(names in (["result.json", "started.json"], ["failure.json", "started.json"]),
         "Unexpected result file set")
    rows = []
    token = os.environ["P196_BLOB_TOKEN"]
    for name in names:
        path = directory / name
        need(path.is_file() and not path.is_symlink() and path.stat().st_size < 100000,
             "Unexpected result file")
        raw = path.read_bytes()
        value = json.loads(raw)
        payload = json.dumps({"content": base64.b64encode(raw).decode("ascii"),
                              "encoding": "base64"}).encode("ascii")
        request = urllib.request.Request(
            "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs",
            data=payload, method="POST",
            headers={"Authorization": "Bearer " + token,
                     "Accept": "application/vnd.github+json",
                     "Content-Type": "application/json",
                     "X-GitHub-Api-Version": "2022-11-28"})
        with urllib.request.urlopen(request, timeout=60) as response:
            need(response.status == 201, "Blob create failed")
            result = json.load(response)
        need(type(result.get("sha")) is str and len(result["sha"]) == 40,
             "Blob identity missing")
        rows.append({"path": name, "bytes": len(raw),
                     "sha256": hashlib.sha256(raw).hexdigest(),
                     "git_blob": result["sha"],
                     "status": value.get("status")})
    receipt = {
        "schema": "p196-record-handoff-check-publication-v1",
        "repository": os.environ["GITHUB_REPOSITORY"],
        "head_sha": os.environ["GITHUB_SHA"],
        "ref": os.environ["GITHUB_REF"],
        "run_id": int(os.environ["GITHUB_RUN_ID"]),
        "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "outputs": rows,
        "repository_ref_updates": 0,
        "P196": "UNRESOLVED",
    }
    raw = (json.dumps(receipt, sort_keys=True, indent=2) + "\n").encode("ascii")
    with Path("record_handoff_publication.json").open("xb") as stream:
        stream.write(raw)
    print(json.dumps(receipt, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
