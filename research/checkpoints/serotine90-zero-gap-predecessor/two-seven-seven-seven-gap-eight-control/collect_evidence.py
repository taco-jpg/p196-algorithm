#!/usr/bin/env python3
"""Preserve actual gap-eight control outputs and complete original ZeroMarkerControl authority."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-gap-eight-control"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("gap_eight_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-two-seven-seven-seven-gap-eight-control-evidence"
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
    name = "serotine90-two-seven-seven-seven-gap-eight-control-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-two-seven-seven-seven-gap-eight-control-donor"
consumed = {}
receipt_path = tmp / "serotine90-two-seven-seven-seven-gap-eight-control-intake.json"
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
    "scope": "Actual copies only. Two fresh gap-eight control modules each receive one first official SAME-object replay and one complete endpoint audit (119 and 130 output fields). Foundation is the sole old imported module; the incoming extension imports the freshly compiled base control. Eleven accepted original modules remain restored custody; all77 products retain original bytes and filesystem identities. The genuine5350-byte original ZeroMarkerControl ledger preserves both parent keys and every earlier Exit/Sixth/Nine/PROFILE/NG/Control historical key, with Foundation absent. Complete original ZeroMarkerControl2/2/3 and the nested official acceptance chain remain authenticated; no accepted-input build/replay or synthetic ledger entry is permitted. Ten restored modules outside the imported closure remain authenticated custody; nine further historical modules remain provenance only. The base119-field endpoint certifies the complete gap-eight F8/exit10 physical history, nine canonical reverse-add steps, all eight pair joins, the2777 and fifth-entry profiles, the final low row, and11-divisibility. The130-field incoming extension provides a concrete earlier edge to a different canonical realization of the SAME qColumns, preserves the full downstream history, and retains113 base fields while replacing exactly six seed-related fields and adding eleven parent fields. Neither endpoint asserts original196 occurrence or a preimage of the base endpoint's exact seed numeral.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-two-seven-seven-seven-gap-eight-control-verification.json",
             t.LEDGER, "serotine90-two-seven-seven-seven-gap-eight-control-acceptance.json"):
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
