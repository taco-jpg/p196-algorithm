#!/usr/bin/env python3
"""Preserve actual nine-fifteen suffix evidence and complete original nine-fifteen control authority."""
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
spec = importlib.util.spec_from_file_location("fourth_intake", packet / "restore_inputs.py")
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
    t.NINE15_PRODUCER["report"], t.NINE15_PRODUCER["acceptance"], t.NINE15_PRODUCER["intake"],
    t.NINE15_PRODUCER["log"],
    *t.CONTROLS, *t.NINE15_PRODUCER["fixed_files"],
}
for module in t.FOURTH_ACCEPTED_MODULES:
    original_names.update([t.source_path(module), *t.build_paths(module)])
original_names.update(consumed)
for name in sorted(original_names):
    copy(t.safe_path(donor, name), "original/nine15_control/" + name)
for path in sorted(donor.rglob("*")):
    if path.is_file():
        name = path.relative_to(donor).as_posix()
        copy(path, "original/nine15_control/" + name)
for name, identity in consumed.items():
    assert copied.get("original/nine15_control/" + name) == identity, (
        "Consumed original nine-fifteen control authority was not retained exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "One fresh nine-fifteen four/eight/seven/five module receives one first official SAME-object replay and two complete endpoint audits, preserving all 19 and 20 explicit arguments. Three accepted project modules form the actual imported closure. Twelve accepted original modules remain restored custody with all 84 original products and the genuine 5497-byte nine-fifteen control ledger. Foundation remains absent and the final ledger may add only the one genuinely accepted fresh key. The complete original nine-fifteen control 1/1/1 and its nested ZeroMarkerControl 2/2/3 authority remain authenticated; no accepted-input build, replay or synthetic ledger entry is permitted. The first endpoint excludes an actual growing b-to-p edge when p is nongrowing, p1=9, and the full successor prefix is 9,9,10 followed by nines through j-1 and the actual suffix4,8,7,5 at j..j+3, with j>=4 and sufficient source width. The second endpoint retains the complete finite join and arbitrary widths, derives carry b B=0 under those same prefix/suffix conditions, and keeps all 20 explicit arguments. The declarations are uniform in the supplied rows, widths and marker position. They do not assert actual196 occurrence, exclusion of a different suffix, or absence of all nongrowing histories. Nine restored modules outside the actual imported closure remain authenticated original custody.",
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
