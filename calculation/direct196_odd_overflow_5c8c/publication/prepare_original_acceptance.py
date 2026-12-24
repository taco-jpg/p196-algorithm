#!/usr/bin/env python3
"""Authenticate and restore exact original acceptance artifacts; no Lean calls."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import zipfile

RESTORER_SHA = "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"
IMPORTER_SHA = "209b021c752a36bf208f9a62aa17181d7d1883b95fd55b1231e4812e16bdd489"
DIRECTORY = "calculation/direct196_odd_overflow_5c8c"
GATE12 = {
    "repository": "taco-jpg/p196-algorithm",
    "artifact_id": 17762999876,
    "artifact_name": "direct196-e764-verification-3be5df40d01b1b7a2583097fac19ecb983d4adf2",
    "source_commit": "3be5df40d01b1b7a2583097fac19ecb983d4adf2",
    "run_id": 51576611785,
    "run_attempt": 1,
    "zip_sha256": "7a4f181c6a09a9ed85e2eecf01e6228ba2dd82fcf4e1f3ad2acc716e65188ac7",
    "zip_bytes": 292210,
}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(condition, message):
    if not condition:
        raise ValueError(message)

def load_pinned(path, digest, name):
    require(sha(path.read_bytes()) == digest, "unreviewed helper: " + str(path))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def preserve(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(path.is_file() and path.read_bytes() == data, "evidence collision: " + str(path))
    else:
        with path.open("xb") as stream:
            stream.write(data)
    require(path.read_bytes() == data, "evidence readback: " + str(path))

def download_original(restorer, pins, output, label):
    base = "https://api.github.com/repos/" + pins["repository"]
    metadata_raw = restorer.get(base + "/actions/artifacts/" + str(pins["artifact_id"]))
    metadata = json.loads(metadata_raw)
    require(metadata["id"] == pins["artifact_id"] and
            metadata["name"] == pins["artifact_name"] and not metadata["expired"],
            label + " artifact identity")
    require(metadata["digest"] == "sha256:" + pins["zip_sha256"], label + " authenticated digest")
    require(metadata["workflow_run"]["id"] == pins["run_id"] and
            metadata["workflow_run"]["head_sha"] == pins["source_commit"], label + " artifact origin")
    run_raw = restorer.get(base + "/actions/runs/" + str(pins["run_id"]))
    run = json.loads(run_raw)
    require(run["head_sha"] == pins["source_commit"] and run["conclusion"] == "success"
            and run["run_attempt"] == pins["run_attempt"], label + " original run")
    archive = output / (label + ".original.zip")
    data = restorer.get(base + "/actions/artifacts/" + str(pins["artifact_id"]) + "/zip")
    require(len(data) == metadata["size_in_bytes"], label + " authenticated byte count")
    require("zip_bytes" not in pins or len(data) == pins["zip_bytes"], label + " pinned byte count")
    require(sha(data) == pins["zip_sha256"], label + " ZIP digest")
    preserve(archive, data)
    preserve(output / (label + ".artifact_metadata.original.json"), metadata_raw)
    preserve(output / (label + ".run_metadata.original.json"), run_raw)
    return archive

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    root, output = args.root.resolve(), args.out.resolve()
    require(not output.is_relative_to(root), "original evidence must stay outside the checkout")
    output.mkdir(parents=True, exist_ok=True)
    restorer = load_pinned(root / "calculation/x07_adaptive_collision/restore_accepted_objects.py",
                           RESTORER_SHA, "original_exact_acceptance_restorer")
    importer = load_pinned(root / DIRECTORY / "publication/import_gate12_keys.py",
                           IMPORTER_SHA, "reviewed_gate12_key_importer")
    pins_raw = (root / DIRECTORY / "accepted_A6_restore.json").read_bytes()
    pins = importer.strict_json(pins_raw)
    require(pins["source_commit"] == importer.PINS["a6_source"] and
            pins["run_id"] == importer.PINS["a6_run"] and pins["artifact_id"] == 17788453198,
            "original A6 pins")
    archive = download_original(restorer, pins, output, "A6")
    writes, ledger_raw, receipt = restorer.validate(archive, pins, root)
    require(receipt["dependency_modules"] == 140 and receipt["checked_files"] == 420,
            "exact A6 dependency closure")
    with zipfile.ZipFile(archive) as source:
        for name, wanted in writes:
            data = source.read(name)
            require(sha(data) == wanted, "original object changed before restore")
            destination = root / "lean/.lake/build/lib/lean" / name.removeprefix("lean/")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            require(sha(destination.read_bytes()) == wanted, "restored object readback")
        for name in ("manifest.json", "verification.json", "native_replay_ledger_binding.json",
                     "kernel-replay-ok.json"):
            preserve(output / ("A6." + name), source.read(name))
    ledger = root / "lean/.lake/kernel-replay-ok.json"
    ledger.parent.mkdir(parents=True, exist_ok=True)
    ledger.write_bytes(ledger_raw)
    require(sha(ledger.read_bytes()) == pins["ledger_sha256"], "exact original working ledger")
    preserve(output / "A6.restore_pins.original.json", pins_raw)
    preserve(output / "A6.restore_receipt.json", importer.encoded(receipt))
    gate12 = download_original(restorer, GATE12, output, "Gate12")
    _, report_raw = importer.pinned_gate12_report(gate12)
    importer.validate_report(importer.strict_json(report_raw), GATE12["source_commit"], 81, 81, 0)
    preserve(output / "Gate12.verification.original.json", report_raw)
    result = {
        "status": "AUTHENTICATED_ORIGINAL_ARTIFACTS_AND_EXACT_A6_RESTORE",
        "source_commit": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "restorer_sha256": RESTORER_SHA,
        "importer_sha256": IMPORTER_SHA,
        "a6": receipt,
        "gate12": GATE12,
        "ledger_current_sha256": sha(ledger.read_bytes()),
        "source_files_modified": False,
        "acceptance_keys_created": False,
        "lean_calls": 0,
        "checker_calls": 0,
        "originals": [
            {"file": path.name, "bytes": path.stat().st_size, "sha256": sha(path.read_bytes())}
            for path in sorted(output.iterdir()) if path.is_file()
        ],
    }
    preserve(output / "recovery_receipt.json", importer.encoded(result))
    print(json.dumps(result, sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
