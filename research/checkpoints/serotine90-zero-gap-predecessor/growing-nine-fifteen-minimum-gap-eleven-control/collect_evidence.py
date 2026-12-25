#!/usr/bin/env python3
"""Preserve actual growing-nine/fifteen control outputs and complete original ZeroMarkerControl authority."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/growing-nine-fifteen-minimum-gap-eleven-control"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("eleven_control_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-evidence"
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
    name = "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-donor"
consumed = {}
receipt_path = tmp / "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-intake.json"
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
    "scope": "Actual copies only. Two fresh growing-nine/fifteen control modules each receive one first official SAME-object replay and one complete endpoint audit (49 and 69 output fields, both closed with zero explicit arguments). Foundation is the sole old imported module; the incoming extension imports the freshly compiled base control. Eleven accepted original modules remain restored custody; all77 products retain original bytes and filesystem identities. The genuine5350-byte original ZeroMarkerControl ledger preserves both parent keys and every earlier Exit/Sixth/Nine/PROFILE/NG/Control historical key, with Foundation absent. Complete original ZeroMarkerControl2/2/3 and the nested official acceptance chain remain authenticated; no accepted-input build/replay or synthetic ledger entry is permitted. Ten restored modules outside the imported closure remain authenticated custody; nine further historical modules remain provenance only. The parent49-field endpoint provides one complete explicit j47/v54 coefficient9/15 F8 minimum-gap control with NG/G/NG ancestry, all canonical numerals and paired values divisible11/nondivisible3, and every finite numeric/physical join. The69-field incoming extension adds one NG107 edge reaching the SAME oldest pair row, explicitly distinguishes its reached numeral from the old chosen seed, merges at controlNumber1, and retains all49 parent fields verbatim. Neither theorem asserts actual196 membership or a further earlier ancestor. The repaired parent uses local add_pair_congr instead of unavailable congrArg2.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-verification.json",
             t.LEDGER, "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-acceptance.json"):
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
