#!/usr/bin/env python3
"""Preserve actual nine15control output and complete original ZeroMarkerControl authority."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-minimum-gap-history-control"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("nine15control_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-nine-fifteen-minimum-gap-history-control-evidence"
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
    name = "serotine90-nine-fifteen-minimum-gap-history-control-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-nine-fifteen-minimum-gap-history-control-donor"
consumed = {}
receipt_path = tmp / "serotine90-nine-fifteen-minimum-gap-history-control-intake.json"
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
    "scope": "Exactly one fresh module receives one first official SAME-object replay and one complete69-field endpoint audit retaining its Bool argument. The actual imported closure is Foundation only. Eleven original accepted modules remain restored custody with all77 products and the genuine5350-byte original ZeroMarkerControl ledger, Foundation absent and all original keys unchanged. Complete original ZeroMarkerControl2/2/3 and its nested official acceptance chain remain authenticated; no accepted-input build/replay or synthetic ledger entry is permitted. One Bool argument chooses two complete69-field controls at j17/v24/L48. Each supplies two earlier nongrowing rows, the complete9/15 current entry with fourth4 or9, nine canonical numerals and eight actual reverse-add steps, every numeral divisible by11 and not by3, all physical joins, exact growth/nongrowth clocks, full F8/following9/nine collar/exit10 and final-low tail with dynamic widths. This is an explicit positive control, not actual196 membership or a uniform branch theorem. Ten restored modules outside the actual imported closure remain authenticated original custody.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-nine-fifteen-minimum-gap-history-control-verification.json",
             t.LEDGER, "serotine90-nine-fifteen-minimum-gap-history-control-acceptance.json"):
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
