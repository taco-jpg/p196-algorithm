#!/usr/bin/env python3
"""Bind the retained-source-wrapper intake template to this actual controller."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys

R = Path("/workspace/library-files/.p196-continuation104")
WORK = R / "continuation_preparation_01"
TEMPLATE = WORK / "inputs" / "retained-source-wrapper-intake.template.json"
OUTPUT = WORK / "retained_wrapper_request_binding"
TEMPLATE_BLOB = "d081e7bfc2e0edd789a34c77362b31486110c864"
TEMPLATE_BYTES = 856

def need(value, message):
    if not value:
        raise RuntimeError(message)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def regular(path):
    need(path.is_absolute() and path.resolve(strict=True) == path
         and stat.S_ISREG(path.lstat().st_mode), "Expected canonical regular input")
    return path.read_bytes()

def fresh(path, raw):
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(0o600)
    need(regular(path) == raw, "Output readback differs")

def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()

def main():
    need(sys.flags.optimize == 0, "Assertions must remain enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    raw = regular(TEMPLATE)
    before = identity(raw)
    need(before["bytes"] == TEMPLATE_BYTES and before["git_blob"] == TEMPLATE_BLOB,
         "Exact reviewed retained-source-wrapper template differs")
    template = json.loads(raw)
    need(template["controller"]["commit"] is None, "Template actual controller was prefilled")
    need(template.get("schema") == "p196.retained-source-wrapper-intake-request.v1"
         and [x["label"] for x in template["artifacts"]] == ["retained-source-workspace-wrapper"],
         "Retained-wrapper input universe differs")
    bootstrap_path = WORK / "bootstrap" / "receipt.json"
    bootstrap_raw = regular(bootstrap_path)
    bootstrap = json.loads(bootstrap_raw)
    commit = os.environ.get("GITHUB_SHA", "")
    need(re.fullmatch(r"[0-9a-f]{40}", commit) is not None
         and bootstrap.get("executed") is True and bootstrap.get("status") == "passed"
         and bootstrap.get("controller_commit") == commit
         and bootstrap.get("execution_owner") == "agent:99",
         "Actual clean-checkout bootstrap binding missing")
    installed = [x for x in bootstrap["installed"] if x["path"] == str(TEMPLATE)]
    need(len(installed) == 1 and all(installed[0][key] == before[key] for key in before),
         "Template is not the actually installed reviewed source")
    for name, expected in (("GITHUB_REPOSITORY", "taco-jpg/p196-algorithm"),
                           ("GITHUB_REF", "refs/heads/maintenance/subject-migration-final-continuation-20261225"),
                           ("GITHUB_JOB", "final_prepare"), ("GITHUB_EVENT_NAME", "push")):
        need(os.environ.get(name) == expected, "Actual source-only execution context differs")
    template["controller"]["commit"] = commit
    actual_raw = encode(template)
    restored = json.loads(actual_raw)
    restored["controller"]["commit"] = None
    need(restored == json.loads(raw), "Controller derivation changed another field")
    need(not OUTPUT.exists() and not OUTPUT.is_symlink()
         and OUTPUT.parent.resolve(strict=True) == OUTPUT.parent, "Fresh binding output required")
    OUTPUT.mkdir(mode=0o700)
    fresh(OUTPUT / "original-template.json", raw)
    fresh(OUTPUT / "request.actual.json", actual_raw)
    receipt = {"schema": "p196.actual-controller-retained-wrapper-request-binding.v1",
               "status": "BOUND_NOT_ACQUIRED", "executed": True,
               "original_template": before, "actual_request": identity(actual_raw),
               "bootstrap_receipt": {"path": str(bootstrap_path), **identity(bootstrap_raw)},
               "changed_field": ["controller", "commit"], "old_value": None,
               "new_value": commit, "derivation_inverse_equal": True,
               "controller_self_hash_embedded": False, "source_only": True,
               "native_verification": "not-run", "canonical_writes": 0,
               "artifact_acquisitions": 0, "remote_ref_writes": 0}
    fresh(OUTPUT / "receipt.json", encode(receipt))
    print(json.dumps({"status": receipt["status"], "request": str(OUTPUT / "request.actual.json"),
                      "request_sha256": receipt["actual_request"]["sha256"],
                      "controller_commit": commit}, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
