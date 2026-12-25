#!/usr/bin/env python3
"""Preserve actual central minimum-gap output and complete original LookaheadStates authority."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-central-minimum-gap"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("central_minimum_gap_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-two-seven-seven-seven-central-minimum-gap-evidence"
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
    name = "serotine90-two-seven-seven-seven-central-minimum-gap-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-two-seven-seven-seven-central-minimum-gap-donor"
consumed = {}
receipt_path = tmp / "serotine90-two-seven-seven-seven-central-minimum-gap-intake.json"
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", {})
    assert isinstance(consumed, dict)
original_names = {
    "artifact-bindings.json", t.LEDGER,
    t.LOOKAHEAD_PRODUCER["report"], t.LOOKAHEAD_PRODUCER["acceptance"], t.LOOKAHEAD_PRODUCER["intake"],
    t.LOOKAHEAD_PRODUCER["log"],
    *t.CONTROLS, *t.LOOKAHEAD_PRODUCER["fixed_files"],
}
for module in t.CENTRAL_ACCEPTED_MODULES:
    original_names.update([t.source_path(module), *t.build_paths(module)])
original_names.update(consumed)
for name in sorted(original_names):
    copy(t.safe_path(donor, name), "original/lookahead/" + name)
for path in sorted(donor.rglob("*")):
    if path.is_file():
        name = path.relative_to(donor).as_posix()
        copy(path, "original/lookahead/" + name)
for name, identity in consumed.items():
    assert copied.get("original/lookahead/" + name) == identity, (
        "Consumed original LookaheadStates authority was not retained exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Actual copies only. Two fresh central minimum-gap modules, two first official SAME-object replays, and three complete endpoint audits. Six accepted modules form the actual imported closure. Eleven restored original modules retain77 products plus the genuine5350-byte original LookaheadStates ledger, with Foundation absent and every historical key retained. Complete original LookaheadStates2/2/3, Exit2/2/2, Sixth2/2/5, Nine1/1/1, PROFILE5/5/5, NG3/3/3, Control/Growth/Neighbour/Foundation authority remains preserved under original/lookahead. Five restored modules outside the imported closure remain authenticated custody; nine further historical modules remain provenance only. The two CORE endpoints exclude the correlated seven-column suffix [4,{8,17},{7,16},5,9,13,{2,11}] on the SAME supplied admissible q/r/p rows with G/NG/NG clocks, full finite successor joins and W=2*j+14. The first endpoint assumes an actual live inlet at j; the second obtains it from a supplied nine prefix starting in stripStates. The adapter derives the inlet from the actual2/7/7/7 zero-cut profile, the actual p fourth cuts1/0, j>=5, and output-nine from column4 through j-1, retaining every supplied suffix condition. All three conclusions are False. The finite certificate transfers21 states through30,40,18,15,11,4 and5 states; none of the final five satisfies both actual centre carry balances. This conditional minimum-gap exclusion does not assert original196 occurrence, exclude other gaps or resolve P196 globally.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-two-seven-seven-seven-central-minimum-gap-verification.json",
             t.LEDGER, "serotine90-two-seven-seven-seven-central-minimum-gap-acceptance.json"):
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
