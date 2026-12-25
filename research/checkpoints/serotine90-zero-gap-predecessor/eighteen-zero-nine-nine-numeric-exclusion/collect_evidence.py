#!/usr/bin/env python3
"""Preserve the numeric root and the complete original Twelve producer chain."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-numeric-exclusion"
runtime = "serotine90-eighteen-zero-nine-nine-numeric-exclusion"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("numeric_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
out = tmp / (runtime + "-evidence")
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
for module in [*[row["module"] for row in manifest["targets"]], *manifest["accepted_dependencies"]]:
    paths += [intake_tools.source_path(module), *intake_tools.build_paths(module)]
paths += [path.as_posix() for path in packet.rglob("*") if path.is_file()]
for name in sorted(set(paths)):
    copy(root / name, name)
for suffix in ("-verification.json", "-verification.log", "-intake.json", "-acceptance.json"):
    copy(tmp / (runtime + suffix), runtime + suffix)

consumed = {}
receipt_path = tmp / (runtime + "-intake.json")
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict)
donor = tmp / (runtime + "-donor")
producer = intake_tools.NUMERIC_PRODUCER
original_names = {
    "artifact-bindings.json", intake_tools.LEDGER,
    producer["report"], producer["acceptance"], producer["intake"], producer["log"],
    *intake_tools.CONTROLS, *producer["fixed_files"],
}
for module in intake_tools.NUMERIC_ACCEPTED_MODULES:
    original_names.update(
        intake_tools.numeric_input_path(module, name)
        for name in [intake_tools.source_path(module), *intake_tools.build_paths(module)])
original_names.update(consumed)
prefix = "original/twelve/"
for name in sorted(original_names):
    copy(intake_tools.safe_path(donor, name), prefix + name)
for subtree in (producer["packet"], "original"):
    for path in sorted((donor / subtree).rglob("*")):
        if path.is_file():
            name = path.relative_to(donor).as_posix()
            copy(path, prefix + name)
for name, identity in consumed.items():
    assert copied.get(prefix + name) == identity, (
        "A consumed original Twelve member was not preserved exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Actual copies only. Acceptance requires eight unchanged original imports, one first official SAME-object replay and two imported endpoint audits. Every consumed physical member is preserved under original/twelve, including the complete original Twelve2/2/2 packet and its retained Entry3/3/8, Ten1/1/1, Odd/Even2/2/2 and earlier packet trees. The live ledger is the genuine original Twelve ledger plus only the fresh numeric key; four separately authenticated import keys stay absent.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ["artifact-bindings.json", runtime + "-verification.json",
             intake_tools.LEDGER, runtime + "-acceptance.json"]:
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
