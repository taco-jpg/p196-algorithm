#!/usr/bin/env python3
"""Preserve actual prefix-structure output and the complete original Precursor packet."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("growth_prefix_structure_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-seven-eight-growth-prefix-structure-evidence"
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
    name = "serotine90-seven-eight-growth-prefix-structure-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-seven-eight-growth-prefix-structure-donor"
consumed = {}
receipt_path = tmp / "serotine90-seven-eight-growth-prefix-structure-intake.json"
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", {})
    assert isinstance(consumed, dict)
original_names = {
    "artifact-bindings.json", t.LEDGER,
    t.PRECURSOR_PRODUCER_REPORT, t.PRECURSOR_PRODUCER_ACCEPTANCE, t.PRECURSOR_PRODUCER_INTAKE,
    t.PRECURSOR_PRODUCER_REPORT.replace(".json", ".log"),
    *t.CONTROLS, *t.PRECURSOR_PRODUCER_FIXED_FILES,
}
for module in t.PREFIX_ACCEPTED_MODULES:
    original_names.update([t.source_path(module), *t.build_paths(module)])
original_names.update(consumed)
for name in sorted(original_names):
    copy(t.safe_path(donor, name), "original/precursor/" + name)
for path in sorted(donor.rglob("*")):
    if path.is_file():
        name = path.relative_to(donor).as_posix()
        copy(path, "original/precursor/" + name)
for name, identity in consumed.items():
    assert copied.get("original/precursor/" + name) == identity, (
        "Consumed original Precursor authority was not retained exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Actual copies only. One prefix-structure module, one first official SAME-object replay and two endpoint audits. Four accepted Foundation/Control/GrowthObstruction/Precursor imports and 28 original products remain unchanged. The complete original Precursor1/1/2 packet and nested GrowthObstruction1/1/2, Control1/1/1, Growth2/3, Neighbour3/5 and92af Foundation custody are retained under original/precursor. The genuine partial ledger retains its absent Foundation key. The result constrains the SAME actual growth predecessor; no converse or actual196 occurrence is asserted.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-seven-eight-growth-prefix-structure-verification.json",
             t.LEDGER, "serotine90-seven-eight-growth-prefix-structure-acceptance.json"):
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
