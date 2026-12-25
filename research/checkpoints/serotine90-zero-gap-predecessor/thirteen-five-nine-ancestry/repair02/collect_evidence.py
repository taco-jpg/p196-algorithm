#!/usr/bin/env python3
"""Preserve actual thirteen-five-nine evidence and complete original bc77 authority."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("uniform_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-thirteen-five-nine-ancestry-evidence"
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
    name = "serotine90-thirteen-five-nine-ancestry-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-thirteen-five-nine-ancestry-donor"
consumed = {}
receipt_path = tmp / "serotine90-thirteen-five-nine-ancestry-intake.json"
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", {})
    assert isinstance(consumed, dict)
original_names = {
    "artifact-bindings.json", t.LEDGER,
    t.UNIFORM_BC77_PRODUCER["report"], t.UNIFORM_BC77_PRODUCER["acceptance"], t.UNIFORM_BC77_PRODUCER["intake"],
    t.UNIFORM_BC77_PRODUCER["log"],
    *t.CONTROLS, *t.UNIFORM_BC77_PRODUCER["fixed_files"],
}
for module in t.UNIFORM_ACCEPTED_MODULES:
    original_names.update(t.uniform_input_path(module, name)
                          for name in [t.source_path(module), *t.build_paths(module)])
original_names.update(consumed)
for name in sorted(original_names):
    copy(t.safe_path(donor, name), "original/bc77/" + name)
for path in sorted(donor.rglob("*")):
    if path.is_file():
        name = path.relative_to(donor).as_posix()
        copy(path, "original/bc77/" + name)
for name, identity in consumed.items():
    assert copied.get("original/bc77/" + name) == identity, (
        "Consumed original bc77 authority was not retained exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Four fresh thirteen-five-nine ancestry modules receive four first official SAME-object replays and eight complete endpoint audits, with explicit argument counts 8/13, 9/8/24/0, 23, and 0. The closed final control preserves its full 58-field statement. Foundation and ThirteenFiveNinePredecessor are the two actual imported project modules. Fourteen accepted modules remain restored custody with all 98 original products and the genuine 5645-byte bc77 ledger. The promoted ThirteenFiveNinePredecessor source and seven products are read only from its authenticated nested original NG 3/3/3 path; its existing accepted key remains in the genuine ledger. Foundation remains absent, and only four genuinely accepted fresh keys may be added. Complete original bc77 1/1/2 and every nested historical authority remain authenticated without accepted-input build or replay. The incoming-clock source preserves its full growing 6/12/14 profile and the thirteen-five-nine clock split. The conditional ancestry source retains its 9/8/24-argument statements plus the closed width-10 three-row control. The four-row composition retains all 23 supplied-row, admissibility, width, complete finite join, and output assumptions while deriving the fourth-nine entry without an incoming-clock premise. The closed 58-field control records the exact 519999290701 decimal trajectory, five complete paired rows and finite joins, actual clocks, and modulo-11/modulo-3 facts. These statements do not assert occurrence in the original 196 orbit or a full F8 target. Twelve restored modules outside the actual imported closure remain authenticated original custody.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-thirteen-five-nine-ancestry-verification.json",
             t.LEDGER, "serotine90-thirteen-five-nine-ancestry-acceptance.json"):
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

# Emit the complete diagnostic tail already retained by the canonical report.
# This changes evidence visibility only; report bytes and verification stay exact.
diagnostic_name = "serotine90-thirteen-five-nine-ancestry-verification.json"
diagnostic_path = out / diagnostic_name
if diagnostic_path.is_file():
    diagnostic_report = json.loads(diagnostic_path.read_text())
    diagnostic_build = diagnostic_report.get("phases", {}).get("build", {})
    if isinstance(diagnostic_build, dict) and isinstance(diagnostic_build.get("diagnostic_tail"), str):
        print(json.dumps({
            "status": "ORIGINAL_BUILD_DIAGNOSTIC_TAIL",
            "source_commit": os.environ["GITHUB_SHA"],
            "run_id": os.environ["GITHUB_RUN_ID"],
            "report_identity": pins[diagnostic_name],
            "build_phase": diagnostic_build,
        }, sort_keys=True))
