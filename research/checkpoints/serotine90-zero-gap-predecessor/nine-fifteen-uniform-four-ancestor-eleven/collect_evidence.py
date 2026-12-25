#!/usr/bin/env python3
"""Preserve actual uniform four-ancestor evidence and complete original bc77 authority."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("uniform_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-nine-fifteen-uniform-four-ancestor-eleven-evidence"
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
               "pending-core-prepare.json", "pending-core-admit.json"):
    name = "serotine90-nine-fifteen-uniform-four-ancestor-eleven-" + suffix
    copy(tmp / name, name)

donor = tmp / "serotine90-nine-fifteen-uniform-four-ancestor-eleven-donor"
consumed = {}
receipt_path = tmp / "serotine90-nine-fifteen-uniform-four-ancestor-eleven-intake.json"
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
    original_names.update([t.source_path(module), *t.build_paths(module)])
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

# Retain the complete original failed producer, including the genuine nested bc77 donor.
pending_donor = tmp / (t.UNIFORM_RUNTIME + "-pending-original")
pending_consumed = {}
prepare_path = tmp / (t.UNIFORM_RUNTIME + "-pending-core-prepare.json")
if prepare_path.is_file():
    prepared = json.loads(prepare_path.read_text())
    pending_consumed = prepared.get("used_original_files", {})
    assert isinstance(pending_consumed, dict)
for path in sorted(pending_donor.rglob("*")):
    if path.is_file() or path.is_symlink():
        name = path.relative_to(pending_donor).as_posix()
        copy(path, "original/compiled-core-budget02/" + name)
for name, identity in pending_consumed.items():
    assert copied.get("original/compiled-core-budget02/" + name) == identity, (
        "Consumed original pending-core authority was not retained exactly", name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "scope": "One new bridge compilation; the seven compiled-only842e core products from original51841571765 are reused unchanged and remain subject to their first official replay/full23 audit. Both preparation/admission receipts and the entire original failed producer are retained. Two fresh uniform four-ancestor modules receive two first official SAME-object replays and two complete endpoint audits, preserving all 23 and 26 explicit arguments. Five accepted project modules form the actual imported closure. Thirteen accepted original modules remain restored custody with all 91 original products and the genuine 5645-byte bc77 ledger. Foundation remains absent and the final ledger may add only the two genuinely accepted fresh keys. The complete original bc77 1/1/2 with full19/20 audits and its nested NineFifteenControl1/1/1 and ZeroMarkerControl2/2/3 authority remain authenticated; no accepted-input build, replay or synthetic ledger entry is permitted. The first endpoint excludes supplied q,a,b,p rows with exact G/NG/NG/NG clocks, three complete finite joins, width L+1=2*j+14, j>=14, p1=9, and p's complete successor prefix9,9,10 followed by nines through j-1 and the actual suffix4,8,7,5,9,13,11 at j..j+6. The second endpoint retains arbitrary supplied widths, all three actual nextWidth equalities and complete finite joins, and only the explicit terminal nongrowth premise for p before deriving the same impossibility. Both conclusions retain every public hypothesis; no actual196 occurrence or different central target is asserted. Eight restored modules outside the actual imported closure remain authenticated original custody.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"]}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-nine-fifteen-uniform-four-ancestor-eleven-verification.json",
             t.LEDGER, "serotine90-nine-fifteen-uniform-four-ancestor-eleven-acceptance.json",
             t.UNIFORM_RUNTIME + "-pending-core-prepare.json",
             t.UNIFORM_RUNTIME + "-pending-core-admit.json"):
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
diagnostic_name = "serotine90-nine-fifteen-uniform-four-ancestor-eleven-verification.json"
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
