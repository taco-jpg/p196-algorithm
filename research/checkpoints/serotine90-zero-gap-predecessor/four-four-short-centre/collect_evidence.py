#!/usr/bin/env python3
"""Preserve ShortCentre results and both complete accepted producer authority chains."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/four-four-short-centre"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("short_centre_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
out = tmp / "serotine90-four-four-short-centre-evidence"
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
    "serotine90-four-four-short-centre-verification.json",
    "serotine90-four-four-short-centre-verification.log",
    "serotine90-four-four-short-centre-intake.json",
    "serotine90-four-four-short-centre-acceptance.json",
]:
    copy(tmp / name, name)

donors = {tag: tmp / dirname for tag, dirname in intake_tools.SHORT_RUNTIME_DONORS.items()}
assert set(donors) == {"original_centre", "even_centre"}
producer_specs = {
    "original_centre": {
        "report": intake_tools.CENTRE_PRODUCER_REPORT,
        "acceptance": intake_tools.CENTRE_PRODUCER_ACCEPTANCE,
        "intake": intake_tools.CENTRE_PRODUCER_INTAKE,
        "packet": intake_tools.CENTRE_PRODUCER_PACKET,
        "fixed": intake_tools.CENTRE_PRODUCER_FIXED_FILES,
        "modules": intake_tools.CENTRE_PRODUCER_MODULES,
        "log": "serotine90-state21-original-centre-verification.log",
    },
    "even_centre": {
        "report": intake_tools.EVEN_PRODUCER_REPORT,
        "acceptance": intake_tools.EVEN_PRODUCER_ACCEPTANCE,
        "intake": intake_tools.EVEN_PRODUCER_INTAKE,
        "packet": intake_tools.EVEN_PRODUCER_PACKET,
        "fixed": intake_tools.EVEN_PRODUCER_FIXED_FILES,
        "modules": intake_tools.EVEN_PRODUCER_MODULES,
        "log": "serotine90-state21-even-centre-verification.log",
    },
}
receipt_path = tmp / "serotine90-four-four-short-centre-intake.json"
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
    for module in intake_tools.SHORT_ACCEPTED_MODULES:
        if intake_tools.SHORT_DEPENDENCY_DONORS[module] == tag:
            original_names.update(
                intake_tools.short_input_path(module, name)
                for name in [intake_tools.source_path(module), *intake_tools.build_paths(module)])
    for module in provider["modules"]:
        original_names.update([intake_tools.source_path(module), *intake_tools.build_paths(module)])
    original_names.update(consumed[tag])
    prefix = "original/" + tag + "/"
    for name in sorted(original_names):
        copy(intake_tools.safe_path(donor, name), prefix + name)
    for path in sorted((donor / provider["packet"]).rglob("*")):
        if path.is_file():
            name = path.relative_to(donor).as_posix()
            copy(path, prefix + name)
    for path in sorted((donor / "original").rglob("*")):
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
    "scope": "Actual copies only. Acceptance requires unchanged original inputs, one first official SAME-object replay and two endpoint audits. Every consumed physical path is preserved under original/original_centre or original/even_centre. The complete successful OriginalCentre 1/2 and EvenCentre 2/3 receipts, their earlier authority chains and the original failed Even cache provenance are retained. Install only 35 OriginalCentre root sets plus EvenCentre seven products, with the genuine unchanged OriginalCentre ledger. Control580 is provenance only.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in [
    "artifact-bindings.json", "serotine90-four-four-short-centre-verification.json",
    intake_tools.LEDGER, "serotine90-four-four-short-centre-acceptance.json",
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
