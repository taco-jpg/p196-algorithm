#!/usr/bin/env python3
"""Preserve actual odd/even output, original Control authority, and consumed pending Even custody."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/odd-even-ancestry-exclusions"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("odd_even_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-odd-even-ancestry-exclusions-evidence"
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
for suffix in ("verification.json", "verification.log", "intake.json", "acceptance.json",
               "pending-even.json", "pending-even-postcheck.json"):
    name = "serotine90-odd-even-ancestry-exclusions-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-odd-even-ancestry-exclusions-donor"
consumed = {}
receipt_path = tmp / "serotine90-odd-even-ancestry-exclusions-intake.json"
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", {})
    assert isinstance(consumed, dict)
original_names = {
    "artifact-bindings.json", t.LEDGER,
    t.CONTROL_PRODUCER_REPORT, t.CONTROL_PRODUCER_ACCEPTANCE, t.CONTROL_PRODUCER_INTAKE,
    t.CONTROL_RUNTIME + "-verification.log",
    *t.CONTROLS, *t.CONTROL_PRODUCER_FIXED_FILES,
}
for module in t.ODD_EVEN_ACCEPTED_MODULES:
    original_names.update([t.source_path(module), *t.build_paths(module)])
original_names.update(consumed)
for name in sorted(original_names):
    copy(t.safe_path(donor, name), "original/control/" + name)
for path in sorted(donor.rglob("*")):
    if path.is_file():
        name = path.relative_to(donor).as_posix()
        copy(path, "original/control/" + name)
for name, identity in consumed.items():
    assert copied.get("original/control/" + name) == identity, (
        "Consumed original Control authority was not retained exactly", name)

pending_donor = tmp / "serotine90-odd-even-ancestry-exclusions-pending-even-donor"
pending_consumed = {}
for suffix, mode in (("pending-even.json", "restore"),
                     ("pending-even-postcheck.json", "check")):
    pending_receipt_path = tmp / ("serotine90-odd-even-ancestry-exclusions-" + suffix)
    if pending_receipt_path.is_file() and not pending_receipt_path.is_symlink():
        pending_receipt = json.loads(pending_receipt_path.read_text())
        assert pending_receipt["schema"] == "serotine90-original-pending-even-seven-v1"
        assert pending_receipt["mode"] == mode
        assert pending_receipt["carrier_commit"] == os.environ["GITHUB_SHA"]
        used = pending_receipt["used_original_files"]
        assert isinstance(used, dict)
        for name, identity in used.items():
            assert name not in pending_consumed or pending_consumed[name] == identity, (
                "Pending Even helper receipts disagree on an original input", name)
            pending_consumed[name] = identity
for name in sorted(pending_consumed):
    copy(t.safe_path(pending_donor, name), "original/compiled-even/" + name)
for name, identity in pending_consumed.items():
    assert copied.get("original/compiled-even/" + name) == identity, (
        "Consumed original pending Even input was not retained exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Actual copies only. Two changed odd/even ancestry targets, one fresh Odd compilation, seven original pending Even products reused from failed run51782404112, two first official SAME-object replays, and two ordered endpoint audits. One accepted Foundation import and seven original products remain unchanged. Original Control source/products are provenance only. Its complete successful1/1/1 packet and Growth2/3, Neighbour3/5, and92af Foundation custody are retained under original/control. Only helper-authenticated original pending Even inputs are retained under original/compiled-even, with both actual helper receipts; no complete failed-artifact copy is made. No synthetic ledger entry or actual196 occurrence is asserted.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-odd-even-ancestry-exclusions-verification.json",
             t.LEDGER, "serotine90-odd-even-ancestry-exclusions-acceptance.json"):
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
