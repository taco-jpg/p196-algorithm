#!/usr/bin/env python3
"""Preserve actual fixed-target fourth-ancestor evidence and complete original nine-fifteen control authority."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-fixed-target-fourth-ancestor"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("fourth_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-nine-fifteen-fixed-target-fourth-ancestor-evidence"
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
    name = "serotine90-nine-fifteen-fixed-target-fourth-ancestor-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-nine-fifteen-fixed-target-fourth-ancestor-donor"
consumed = {}
receipt_path = tmp / "serotine90-nine-fifteen-fixed-target-fourth-ancestor-intake.json"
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
    "scope": "One fresh fixed-target fourth-ancestor module receives one first official SAME-object replay and two complete endpoint audits, preserving all 17 and 20 explicit arguments. Four accepted project modules form the actual imported closure. Twelve accepted original modules remain restored custody with all 84 original products and the genuine 5497-byte nine-fifteen control ledger. Foundation remains absent and the final ledger may add only the one genuinely accepted fresh key. The complete original nine-fifteen control 1/1/1 and its nested ZeroMarkerControl 2/2/3 authority remain authenticated; no accepted-input build, replay or synthetic ledger entry is permitted. The first endpoint excludes a SAME four-row G/NG/NG/NG history ending at the exact accepted sharedRow0 target, with widths 47/48/48/48 and the actual p1=9 branch. The second endpoint derives the necessary earlier clocks and widths from complete supplied finite joins and the same fixed target, retaining all 20 hypotheses. Both conclusions are False only under their complete fixed-target premises. Neither endpoint asserts a uniform variable-length exclusion, an alternative suffix exclusion or actual196 orbit occurrence. Eight restored modules outside the actual imported closure remain authenticated original custody.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-nine-fifteen-fixed-target-fourth-ancestor-verification.json",
             t.LEDGER, "serotine90-nine-fifteen-fixed-target-fourth-ancestor-acceptance.json"):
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
