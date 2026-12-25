#!/usr/bin/env python3
"""Preserve CentreExit results and both complete original producer authority packets."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-centre-exit"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("nine_centre_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-seven-eight-nine-centre-exit-evidence"
out.mkdir(parents=True, exist_ok=True)
copied, missing = {}, []

def copy(source, name):
    if not source.is_file() or source.is_symlink():
        missing.append(name)
        return
    destination = out / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
    data = destination.read_bytes()
    copied[name] = {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}

names = [
    manifest["registry_path"], manifest["workflow_path"], t.LEDGER,
    *t.CONTROLS, *manifest["ownership_files"],
]
for module in [*[row["module"] for row in manifest["targets"]], *manifest["accepted_dependencies"]]:
    names += [t.source_path(module), *t.build_paths(module)]
names += [path.as_posix() for path in packet.rglob("*") if path.is_file()]
for name in sorted(set(names)):
    copy(root / name, name)
for name in (
    "serotine90-seven-eight-nine-centre-exit-verification.json",
    "serotine90-seven-eight-nine-centre-exit-verification.log",
    "serotine90-seven-eight-nine-centre-exit-intake.json",
    "serotine90-seven-eight-nine-centre-exit-acceptance.json",
):
    copy(tmp / name, name)

donors = {
    "nearest": tmp / "serotine90-seven-eight-nine-centre-exit-nearest-donor",
    "strip": tmp / "serotine90-seven-eight-nine-centre-exit-strip-donor",
}
producer_packets = {"nearest": t.NEAREST_PACKET, "strip": t.STRIP_PACKET}
producer_modules = {"nearest": t.NEAREST_COMPLETE_MODULES, "strip": t.STRIP_COMPLETE_MODULES}
producer_controls = {"nearest": t.NEAREST_PRODUCER_FIXED_FILES, "strip": t.STRIP_PRODUCER_FIXED_FILES}
producer_receipts = {
    "nearest": [
        t.NEAREST_PRODUCER_REPORT, t.NEAREST_PRODUCER_ACCEPTANCE, t.NEAREST_PRODUCER_INTAKE,
        "serotine90-four-marker-nearest-centre-verification.log",
    ],
    "strip": [
        t.STRIP_PRODUCER_REPORT, t.STRIP_PRODUCER_ACCEPTANCE, t.STRIP_PRODUCER_INTAKE,
        "serotine90-seven-eight-nine-strip-verification.log",
    ],
}
consumed = {tag: {} for tag in donors}
receipt_path = tmp / "serotine90-seven-eight-nine-centre-exit-intake.json"
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) == set(donors)
    assert all(isinstance(rows, dict) for rows in consumed.values())
for tag, directory in donors.items():
    original_names = {
        "artifact-bindings.json", t.LEDGER, *t.CONTROLS,
        *producer_controls[tag], *producer_receipts[tag], *consumed[tag],
    }
    for module in producer_modules[tag]:
        original_names.update([t.source_path(module), *t.build_paths(module)])
    prefix = "original/" + tag + "/"
    for name in sorted(original_names):
        copy(t.safe_path(directory, name), prefix + name)
    for path in sorted((directory / producer_packets[tag]).rglob("*")):
        if path.is_file():
            name = path.relative_to(directory).as_posix()
            copy(path, prefix + name)
    for path in sorted((directory / "original").rglob("*")):
        if path.is_file():
            name = path.relative_to(directory).as_posix()
            copy(path, prefix + name)
    for name, identity in consumed[tag].items():
        assert copied.get(prefix + name) == identity, (
            "A consumed original member was not preserved exactly", tag, name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Actual copies only. Acceptance requires37 original imports with259 unchanged byte/stat product identities, one first official SAME-object replay and three endpoint audits. Every consumed original member is retained under original/nearest or original/strip. Both full producer packets and original authority subtrees remain available. The original Nearest ledger is live; the independent original Strip ledger remains provenance only.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in (
    "artifact-bindings.json", "serotine90-seven-eight-nine-centre-exit-verification.json",
    t.LEDGER, "serotine90-seven-eight-nine-centre-exit-acceptance.json",
):
    path = out / name
    if path.is_file():
        data = path.read_bytes()
        pins[name] = {
            "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        }
print(json.dumps({
    "status": "ORIGINAL_RECEIPT_IDENTITIES",
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "pins": pins,
}, sort_keys=True))
