#!/usr/bin/env python3
"""Fill the two reviewed request templates from actual installed runtime files."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

ROOT = Path("/workspace/library-files/.p196-review104")
WORK = ROOT / "continuation_preparation_01"
CONTROLS = ROOT / "source_materialization_bindings_01"
OUT = WORK / "caller_requests"
TEMPLATES = {
    "materializer": ("binder-request-template.json", "6e12fe9a374a4fbde88e6c9cd02c1a6e831f6d4e", 1282),
    "history": ("history-request-template.json", "1f1a7f99f1916ed69564f45de407ef48f22e20a3", 1118),
}

def need(value, message):
    if not value:
        raise RuntimeError(message)

def ident(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def regular(path):
    need(path.is_absolute() and path.resolve(strict=True) == path
         and stat.S_ISREG(path.lstat().st_mode) and path.stat().st_size <= 32 * 1024**2,
         "Expected canonical bounded input")
    return path.read_bytes()

def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()

def fresh(path, raw):
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(0o600)
    need(regular(path) == raw, "Actual request readback differs")

def main():
    need(sys.flags.optimize == 0 and sys.dont_write_bytecode, "Nonoptimized -B invocation required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kind", choices=tuple(TEMPLATES), required=True)
    args = parser.parse_args()
    name, oid, size = TEMPLATES[args.kind]
    template_path = CONTROLS / name
    raw = regular(template_path)
    observed = ident(raw)
    need(observed["git_blob"] == oid and observed["bytes"] == size, "Reviewed request template differs")
    template = json.loads(raw)
    before = json.loads(raw)
    if args.kind == "materializer":
        paths = {
            "materializer_source": ROOT / "source_artifact_materializer_01/materialize_source_artifact.py",
            "intake_source": WORK / "controls/artifact_intake.py",
            "intake_receipt": WORK / "intake/receipt.json",
            "intake_request": WORK / "intake/request.json",
        }
    else:
        paths = {
            "binder_source": CONTROLS / "bind_source_materialization.py",
            "materializer_source": ROOT / "source_artifact_materializer_01/materialize_source_artifact.py",
            "phase_runner": WORK / "controls/run_phase.py",
            "collector_launcher": CONTROLS / "verified_current_history_cli.py",
            "materialization_receipt": WORK / "materialization/materialization-receipt.json",
        }
    changed = []
    for role, path in paths.items():
        entry = template[role]
        actual = {"path": str(path), **ident(regular(path))}
        need(set(entry) == set(actual), "Request descriptor shape differs")
        for key, value in actual.items():
            if entry[key] is None:
                changed.append({"path": [role, key], "old": None, "new": value})
                entry[key] = value
            else:
                need(type(entry[key]) is type(value) and entry[key] == value,
                     "Existing reviewed request pin differs from actual input")
    check = json.loads(encode(template))
    for item in reversed(changed):
        role, key = item["path"]
        need(check[role][key] == item["new"], "Binding inverse preimage differs")
        check[role][key] = None
    need(check == before, "Binding changed an unapproved template field")
    bootstrap_path = WORK / "bootstrap/receipt.json"
    bootstrap_raw = regular(bootstrap_path)
    bootstrap = json.loads(bootstrap_raw)
    need(bootstrap.get("status") == "passed" and bootstrap.get("executed") is True
         and bootstrap.get("controller_commit") == os.environ.get("GITHUB_SHA")
         and bootstrap.get("execution_owner") == "agent:99", "Actual controller bootstrap is missing")
    records = [x for x in bootstrap["installed"] if x["path"] == str(template_path)]
    need(len(records) == 1 and all(records[0][key] == observed[key] for key in observed),
         "Request template is outside actual reviewed bootstrap")
    if OUT.exists():
        need(OUT.is_dir() and OUT.resolve(strict=True) == OUT, "Redirected caller output")
    else:
        OUT.mkdir(mode=0o700)
    actual_raw = encode(template)
    fresh(OUT / (args.kind + ".template.json"), raw)
    fresh(OUT / (args.kind + ".request.json"), actual_raw)
    receipt = {
        "schema": "p196.actual-caller-request-binding.v1",
        "status": "BOUND_NOT_EXECUTED", "executed": True, "kind": args.kind,
        "controller_commit": os.environ.get("GITHUB_SHA"),
        "template": {"path": str(template_path), **observed},
        "actual_request": {"path": str(OUT / (args.kind + ".request.json")), **ident(actual_raw)},
        "changed_fields": changed, "inverse_equal": True,
        "bootstrap_receipt": {"path": str(bootstrap_path), **ident(bootstrap_raw)},
        "canonical_writes": 0, "artifact_acquisitions": 0, "native_runs": 0,
        "command_executions": 0, "historical_receipts_recreated": False,
    }
    fresh(OUT / (args.kind + ".binding.json"), encode(receipt))
    print(json.dumps({"status": receipt["status"], "request": receipt["actual_request"]}, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
