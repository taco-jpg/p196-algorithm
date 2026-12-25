#!/usr/bin/env python3
"""Preserve the ancestry roots, three original producer chains, and consumed pending classifier custody."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-ancestry-exclusion"
runtime = "serotine90-eighteen-zero-nine-nine-ancestry-exclusion"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("twelve_edge_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
tags = intake_tools.TWELVE_PRODUCER_TAGS
assert tags == ["entry", "ten", "odd_even"]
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
for suffix in ("-verification.json", "-verification.log", "-fresh-build.log", "-intake.json",
               "-acceptance.json", "-pending-classifier.json", "-pending-classifier-postcheck.json"):
    copy(tmp / (runtime + suffix), runtime + suffix)

consumed = {tag: {} for tag in tags}
receipt_path = tmp / (runtime + "-intake.json")
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) == set(tags)
    assert all(isinstance(consumed[tag], dict) for tag in tags)
for tag in tags:
    donor = tmp / (runtime + "-" + tag + "-donor")
    producer = intake_tools.TWELVE_PRODUCERS[tag]
    original_names = {
        "artifact-bindings.json", intake_tools.LEDGER,
        producer["report"], producer["acceptance"], producer["intake"], producer["log"],
        *intake_tools.CONTROLS, *producer["fixed_files"],
    }
    for module in [intake_tools.FOUNDATION, *producer["modules"]]:
        original_names.update([intake_tools.source_path(module), *intake_tools.build_paths(module)])
    for module in intake_tools.TWELVE_ACCEPTED_MODULES:
        if intake_tools.TWELVE_MODULE_DONORS[module] == tag:
            original_names.update(
                intake_tools.twelve_input_path(module, name)
                for name in [intake_tools.source_path(module), *intake_tools.build_paths(module)])
    original_names.update(consumed[tag])
    prefix = "original/" + tag + "/"
    for name in sorted(original_names):
        copy(intake_tools.safe_path(donor, name), prefix + name)
    for subtree in (producer["packet"], "original"):
        for path in sorted((donor / subtree).rglob("*")):
            if path.is_file():
                name = path.relative_to(donor).as_posix()
                copy(path, prefix + name)
    for name, identity in consumed[tag].items():
        assert copied.get(prefix + name) == identity, (
            "A consumed original producer member was not preserved exactly", tag, name)

pending_donor = tmp / "serotine90-eighteen-zero-nine-nine-ancestry-exclusion-pending-classifier-donor"
pending_consumed = {}
for suffix, mode in (("pending-classifier.json", "restore"),
                     ("pending-classifier-postcheck.json", "check")):
    pending_receipt_path = tmp / ("serotine90-eighteen-zero-nine-nine-ancestry-exclusion-" + suffix)
    if pending_receipt_path.is_file() and not pending_receipt_path.is_symlink():
        pending_receipt = json.loads(pending_receipt_path.read_text())
        assert pending_receipt["schema"] == "serotine90-original-pending-classifier-seven-v1"
        assert pending_receipt["mode"] == mode
        assert pending_receipt["carrier_commit"] == os.environ["GITHUB_SHA"]
        used = pending_receipt["used_original_files"]
        assert isinstance(used, dict)
        for name, identity in used.items():
            assert name not in pending_consumed or pending_consumed[name] == identity, (
                "Pending classifier helper receipts disagree on an original input", name)
            pending_consumed[name] = identity
for name in sorted(pending_consumed):
    copy(intake_tools.safe_path(pending_donor, name), "original/compiled-classifier/" + name)
for name, identity in pending_consumed.items():
    assert copied.get("original/compiled-classifier/" + name) == identity, (
        "Consumed original pending classifier input was not retained exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Actual copies only. The classifier uses its seven original compiled products from failed run51786868393; only the repaired consumer is freshly compiled. Every helper-authenticated original pending classifier member, including the existing failed canonical report, is retained under original/compiled-classifier. Both actual helper receipts and complete fresh compiler output are retained at the artifact root. Acceptance requires six unchanged original imports, two first official SAME-object replays and two imported endpoint audits. Every consumed physical member is preserved under original/entry, original/ten or original/odd_even. Full original Entry3/3/8, Ten1/1/1 and Odd/Even2/2/2 scopes and their complete earlier packet trees remain separate. The live ledger is the genuine unchanged Entry ledger plus only the two fresh ancestry keys; four separately authenticated import keys are deliberately not inserted.",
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
