#!/usr/bin/env python3
"""Preserve actual1359 evidence and complete original generic1359 authority."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/actual-thirteen-five-nine-second-predecessor"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual1359_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-actual-thirteen-five-nine-second-predecessor-evidence"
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
    name = "serotine90-actual-thirteen-five-nine-second-predecessor-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-actual-thirteen-five-nine-second-predecessor-donor"
consumed = {}
receipt_path = tmp / "serotine90-actual-thirteen-five-nine-second-predecessor-intake.json"
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", {})
    assert isinstance(consumed, dict)
original_names = {
    "artifact-bindings.json", t.LEDGER,
    t.GENERIC1359_PRODUCER["report"], t.GENERIC1359_PRODUCER["acceptance"], t.GENERIC1359_PRODUCER["intake"],
    t.GENERIC1359_PRODUCER["log"],
    *t.CONTROLS, *t.GENERIC1359_PRODUCER["fixed_files"],
}
for module in t.ACTUAL1359_ACCEPTED_MODULES:
    original_names.update(t.actual1359_input_path(module, name)
                          for name in [t.source_path(module), *t.build_paths(module)])
original_names.update(consumed)
for name in sorted(original_names):
    copy(t.safe_path(donor, name), "original/generic1359/" + name)
for path in sorted(donor.rglob("*")):
    if path.is_file():
        name = path.relative_to(donor).as_posix()
        copy(path, "original/generic1359/" + name)
for name, identity in consumed.items():
    assert copied.get("original/generic1359/" + name) == identity, (
        "Consumed original generic1359 authority was not retained exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "Two fresh actual1359 modules receive two first official SAME-object replays and five complete endpoint audits, with explicit argument counts 10/10/10/16/17. Seven accepted project modules form the actual imported closure. Eighteen accepted modules remain restored custody with all 126 original products and the genuine successful generic1359 parent ledger. Every selected source and seven-product set is read from that authenticated parent artifact root; its original validator retains the prior nested NG promotion and complete historical chain. Foundation remains absent, and only two genuinely accepted fresh keys may be added. Complete original generic1359 4/4/8 authority, original bc77 1/1/2 authority, and all older original records remain authenticated without accepted-input build or replay. The first source preserves three full ten-argument actual196 theorems: successor13/5/9 with fourth9 or14 forces the fourth-nine entry and exact cuts; successor13/5/9/14 is impossible; the current canonical pair13/5/9/14 is impossible. It adds no width, time, clock, or predecessor-existence premise. The second source preserves both full16/17-argument SAME actual canonical predecessor statements, complete finite joins, the nongrowing99109 target and all accepted correlated support. Its conditional growing predecessor has fourth9 and the exact13/5/9/9 profile; a fourth4 target forces a nongrowing predecessor with the exact2/4/17/11 profile. The existing admissibility, width, clock, and prefix assumptions of those two statements remain explicit. No whole F8 exclusion or resolution of the original196 problem is claimed. Eleven restored modules outside the actual imported closure remain authenticated original custody.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-actual-thirteen-five-nine-second-predecessor-verification.json",
             t.LEDGER, "serotine90-actual-thirteen-five-nine-second-predecessor-acceptance.json"):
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
diagnostic_name = "serotine90-actual-thirteen-five-nine-second-predecessor-verification.json"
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
