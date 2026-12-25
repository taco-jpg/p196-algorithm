#!/usr/bin/env python3
"""Preserve SevenCentre results and both complete accepted producer authority chains."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-nearest-centre"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("seven_centre_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
out = tmp / "serotine90-seven-marker-nearest-centre-evidence"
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

paths = [
    manifest["registry_path"], manifest["workflow_path"], intake_tools.LEDGER,
    *intake_tools.CONTROLS, *manifest["ownership_files"],
]
for module in [*[row["module"] for row in manifest["targets"]],
               *manifest["accepted_dependencies"]]:
    paths += [intake_tools.source_path(module), *intake_tools.build_paths(module)]
paths += [path.as_posix() for path in packet.rglob("*") if path.is_file()]
for name in sorted(set(paths)):
    copy(root / name, name)
for name in [
    "serotine90-seven-marker-nearest-centre-verification.json",
    "serotine90-seven-marker-nearest-centre-verification.log",
    "serotine90-seven-marker-nearest-centre-intake.json",
    "serotine90-seven-marker-nearest-centre-acceptance.json",
    "serotine90-seven-marker-nearest-centre-centre-download.json",
]:
    copy(tmp / name, name)

donors = {
    "nonempty": tmp / "serotine90-seven-marker-nearest-centre-nonempty-donor",
    "centre": tmp / "serotine90-seven-marker-nearest-centre-centre-donor",
}
authority = intake_tools.load_centre_authority()
producer_specs = {
    "nonempty": {
        "report": intake_tools.NONEMPTY_REPORT,
        "acceptance": intake_tools.NONEMPTY_ACCEPTANCE,
        "intake": intake_tools.NONEMPTY_INTAKE,
        "packet": intake_tools.NONEMPTY_PACKET,
        "fixed": intake_tools.NONEMPTY_FIXED_FILES,
        "modules": intake_tools.NONEMPTY_PRODUCER_MODULES,
        "log": "serotine90-nonempty-marker-verification.log",
    },
    "centre": {
        "report": authority.PRODUCER_REPORT,
        "acceptance": authority.PRODUCER_ACCEPTANCE,
        "intake": authority.PRODUCER_INTAKE,
        "packet": authority.PRODUCER_PACKET,
        "fixed": authority.PRODUCER_FIXED_FILES,
        "modules": authority.PRODUCER_MODULES,
        "log": "serotine90-centre-verification.log",
    },
}
receipt_path = tmp / "serotine90-seven-marker-nearest-centre-intake.json"
consumed = {tag: {} for tag in donors}
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) == set(donors)
    assert all(isinstance(rows, dict) for rows in consumed.values())
for tag, donor in donors.items():
    provider = producer_specs[tag]
    original_names = {
        "artifact-bindings.json", intake_tools.LEDGER,
        provider["report"], provider["acceptance"], provider["intake"], provider["log"],
        *intake_tools.CONTROLS, *provider["fixed"],
    }
    for module in intake_tools.SEVEN_MODULES:
        if intake_tools.SEVEN_DEPENDENCY_DONORS[module] == tag:
            original_names.update([intake_tools.source_path(module), *intake_tools.build_paths(module)])
    for module in provider["modules"]:
        original_names.update([intake_tools.source_path(module), *intake_tools.build_paths(module)])
    original_names.update(consumed[tag])
    prefix = "original/" + tag + "/"
    for name in sorted(original_names):
        copy(intake_tools.safe_path(donor, name), prefix + name)
    for path in sorted(donor.rglob("*")):
        if path.is_file():
            name = path.relative_to(donor).as_posix()
            copy(path, prefix + name)
    for name, identity in consumed[tag].items():
        assert copied.get(prefix + name) == identity, (
            "A consumed original archive file was not preserved exactly", tag, name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Actual copies only. Acceptance requires unchanged original inputs, one first official SAME-object replay and two endpoint audits. Every consumed physical path is preserved under original/nonempty or original/centre. Both complete extracted original packets, successful Nonempty2/3 and Centre1/1 receipts and their earlier authority chains are retained. Install only26 Nonempty root sets plus MarkerCentre seven products, with the genuine unchanged Nonempty ledger. NonemptyCollarControls is provenance only. The original Centre ZIP is authenticated before extraction; no ZIP is re-exported.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in [
    "artifact-bindings.json", "serotine90-seven-marker-nearest-centre-verification.json",
    intake_tools.LEDGER, "serotine90-seven-marker-nearest-centre-acceptance.json",
]:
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
