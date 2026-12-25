#!/usr/bin/env python3
"""Preserve actual uniform4875 outputs and complete original ZeroMarkerControl authority."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-growing-four-eight-seven-five"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("uniform4875_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-nine-fifteen-growing-four-eight-seven-five-evidence"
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

paths = [manifest["registry_path"], manifest["workflow_path"], t.LEDGER,
         *t.CONTROLS, *manifest["ownership_files"]]
for module in [*[row["module"] for row in manifest["targets"]],
               *manifest["accepted_dependencies"]]:
    paths += [t.source_path(module), *t.build_paths(module)]
paths += [path.as_posix() for path in packet.rglob("*") if path.is_file()]
for name in sorted(set(paths)):
    copy(root / name, name)
for suffix in ("verification.json", "verification.log", "intake.json", "acceptance.json"):
    name = "serotine90-nine-fifteen-growing-four-eight-seven-five-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-nine-fifteen-growing-four-eight-seven-five-donor"
consumed = {}
receipt_path = tmp / "serotine90-nine-fifteen-growing-four-eight-seven-five-intake.json"
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", {})
    assert isinstance(consumed, dict)
original_names = {
    "artifact-bindings.json", t.LEDGER,
    t.ZERO_CONTROL_PRODUCER["report"], t.ZERO_CONTROL_PRODUCER["acceptance"], t.ZERO_CONTROL_PRODUCER["intake"],
    t.ZERO_CONTROL_PRODUCER["log"],
    *t.CONTROLS, *t.ZERO_CONTROL_PRODUCER["fixed_files"],
}
for module in t.INCOMING_ACCEPTED_MODULES:
    original_names.update([t.source_path(module), *t.build_paths(module)])
original_names.update(consumed)
for name in sorted(original_names):
    copy(t.safe_path(donor, name), "original/zero_control/" + name)
for path in sorted(donor.rglob("*")):
    if path.is_file():
        name = path.relative_to(donor).as_posix()
        copy(path, "original/zero_control/" + name)
for name, identity in consumed.items():
    assert copied.get("original/zero_control/" + name) == identity, (
        "Consumed original ZeroMarkerControl authority was not retained exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Exactly one fresh uniform module receives one first official SAME-object replay and two complete unspecialized endpoint audits retaining all19 and20 explicit arguments. The actual imported closure is SecondPredecessor, NongrowthEntry and Foundation. Eleven original accepted modules remain restored custody with all77 products and the genuine5350-byte original ZeroMarkerControl ledger, Foundation absent and all original keys unchanged. Complete original ZeroMarkerControl2/2/3 and its nested official acceptance chain remain authenticated; no accepted-input build/replay or synthetic ledger entry is permitted. For arbitrary source widths and marker positions, the first endpoint excludes a SAME growing b to nongrowing p history with p1=9, the complete9910/nine strip and interior4/8/7/5 outputs. The second endpoint derives that the supplied predecessor is nongrowing from arbitrary B/W widths and the full finite join. Both retain every original hypothesis and all19/20 parameters, with j>=4 and j+3 below the predecessor width. No fixed-word, Bool instance, parity, central-location or actual196 hypothesis replaces either full theorem. Alternate17/16 suffixes remain outside this exclusion. Eight restored modules outside the actual imported closure remain authenticated original custody.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-nine-fifteen-growing-four-eight-seven-five-verification.json",
             t.LEDGER, "serotine90-nine-fifteen-growing-four-eight-seven-five-acceptance.json"):
    path = out / name
    if path.is_file():
        data = path.read_bytes()
        pins[name] = {
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        }
print(json.dumps({
    "status": "ORIGINAL_RECEIPT_IDENTITIES",
    "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
    "pins": pins,
}, sort_keys=True))
