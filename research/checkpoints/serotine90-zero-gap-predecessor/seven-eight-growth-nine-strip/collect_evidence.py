#!/usr/bin/env python3
"""Preserve growth-pair results and the complete accepted Neighbour authority chain."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("growth_nine_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
out = tmp / "serotine90-seven-eight-growth-nine-strip-evidence"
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
    "serotine90-seven-eight-growth-nine-strip-verification.json",
    "serotine90-seven-eight-growth-nine-strip-verification.log",
    "serotine90-seven-eight-growth-nine-strip-intake.json",
    "serotine90-seven-eight-growth-nine-strip-acceptance.json",
]:
    copy(tmp / name, name)

donor = tmp / "serotine90-seven-eight-growth-nine-strip-donor"
original_names = {
    "artifact-bindings.json", intake_tools.LEDGER,
    intake_tools.PRODUCER_REPORT, intake_tools.PRODUCER_ACCEPTANCE,
    intake_tools.PRODUCER_INTAKE,
    "serotine90-marker-neighbours-verification.log",
    *intake_tools.CONTROLS, *intake_tools.PRODUCER_FIXED_FILES,
}
for module in intake_tools.GROWTH_NINE_ACCEPTED_MODULES:
    original_names.update(
        intake_tools.growth_nine_input_path(module, name)
        for name in [intake_tools.source_path(module), *intake_tools.build_paths(module)])
for module in intake_tools.PRODUCER_MODULES:
    original_names.update([intake_tools.source_path(module), *intake_tools.build_paths(module)])
receipt_path = tmp / "serotine90-seven-eight-growth-nine-strip-intake.json"
consumed = {}
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", {})
    assert isinstance(consumed, dict)
    original_names.update(consumed)
for name in sorted(original_names):
    copy(intake_tools.safe_path(donor, name), "original/neighbour/" + name)
for path in sorted((donor / intake_tools.PRODUCER_PACKET).rglob("*")):
    if path.is_file():
        name = path.relative_to(donor).as_posix()
        copy(path, "original/neighbour/" + name)
for path in sorted((donor / "original").rglob("*")):
    if path.is_file():
        name = path.relative_to(donor).as_posix()
        copy(path, "original/neighbour/" + name)
for name, identity in consumed.items():
    assert copied.get("original/neighbour/" + name) == identity, (
        "A consumed original archive file was not preserved exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Actual copies only. Acceptance requires two unchanged original inputs, two first official SAME-object replays and three imported endpoint audits. Every consumed original archive path is preserved under original/neighbour. The complete original Neighbour 3/5 receipt, its predecessor ledger and original own/92af/forward/marker/strip/second-growth authorities remain available. Forward, Interior, MarkerOutput, SecondGrowth, Arithmetic, Physical and OneInverse products are producer provenance only.",

}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in [
    "artifact-bindings.json", "serotine90-seven-eight-growth-nine-strip-verification.json",
    intake_tools.LEDGER, "serotine90-seven-eight-growth-nine-strip-acceptance.json",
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
