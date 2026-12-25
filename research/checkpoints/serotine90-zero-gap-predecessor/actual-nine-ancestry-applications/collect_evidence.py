#!/usr/bin/env python3
"""Preserve the actual two-consumer result and both complete authenticated original authorities."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-ancestry-applications"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-actual-nine-ancestry-applications-evidence"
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
         *t.CONTROLS, *manifest["ownership_files"], *t.APPLICATION_SUPPORT_FILES,
         *[row["path"] for row in t.APPLICATION_AUTHORITY_HELPERS.values()]]
for module in [*[row["module"] for row in manifest["targets"]],
               *manifest["accepted_dependencies"]]:
    paths += [t.source_path(module), *t.build_paths(module)]
paths += [path.as_posix() for path in packet.rglob("*") if path.is_file()]
for name in sorted(set(paths)):
    copy(root / name, name)
for suffix in ("verification.json", "verification.log", "intake.json", "acceptance.json"):
    name = "serotine90-actual-nine-ancestry-applications-" + suffix
    copy(tmp / name, name)

consumed = {tag: {} for tag in t.PRODUCER_TAGS}
receipt_path = tmp / (t.APPLICATION_RUNTIME + "-intake.json")
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) <= set(t.PRODUCER_TAGS)
custody_errors = []
for tag in t.PRODUCER_TAGS:
    donor = tmp / (t.APPLICATION_RUNTIME + "-" + tag + "-donor")
    original = t.PRODUCERS[tag]
    used = consumed.get(tag, {})
    assert isinstance(used, dict)
    original_names = {
        "artifact-bindings.json", t.LEDGER,
        original["report"], original["acceptance"], original["intake"], original["log"],
        *t.CONTROLS, *original["fixed_files"], *original["additional_fixed_files"], *original["raw_receipt_pins"],
    }
    for module in t.APPLICATION_ACCEPTED_MODULES:
        if t.APPLICATION_MODULE_DONORS[module] == tag:
            original_names.update([t.source_path(module), *t.build_paths(module)])
    original_names.update(used)
    prefix = "original/" + tag + "/"
    for name in sorted(original_names):
        copy(t.safe_path(donor, name), prefix + name)
    for name, identity in used.items():
        if copied.get(prefix + name) != identity:
            custody_errors.append({"donor": tag, "path": name, "expected": identity,
                                   "copied": copied.get(prefix + name)})

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "custody_errors": custody_errors,
    "scope": "Two fresh consumer modules receive two FIRST official SAME-object replays and three complete13/17/20-argument audits. The actual imported closure has22 modules;30 accepted originals remain restored custody with210 original products and20 ownership files. The genuine5937-byte uniform ledger is the only installed ledger; all selected memberships are observed from its authenticated bytes and only the two fresh keys may be added. The separate3888-byte history ledger is retained unchanged as evidence. Both complete original2/2/2 acceptances, the uniform compiled-core preparation/admission and first-replay provenance, and the three actual-history original producer branches remain separate and complete. All accepted source/product bytes and filesystem identities are protected; accepted-input build/replay and synthetic ledger entries are forbidden. Two conditional modules preserve the complete original13/17/20-argument theorem types. The actual196 endpoint excludes a supplied canonical nine branch with the exact9910/nine-strip/fixed4,8,7,5,9,13,11 suffix and width2*j+14. The fixed-target endpoints exclude supplied four-row histories ending at sharedRow0, first with explicit G/NG/NG/NG clocks, then with arbitrary earlier clocks and only the stated terminal nongrowth premise. They invoke the accepted uniform23/26 results; no finite checker is duplicated and no occurrence of the assumed target is asserted. The separate incoming-clock8/13 source is excluded from this gate.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"], "custody_errors": custody_errors}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-actual-nine-ancestry-applications-verification.json",
             t.LEDGER, "serotine90-actual-nine-ancestry-applications-acceptance.json",
             "serotine90-actual-nine-ancestry-applications-intake.json"):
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
diagnostic_name = "serotine90-actual-nine-ancestry-applications-verification.json"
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

if custody_errors:
    raise RuntimeError("Consumed original authority was not retained exactly; see preserved inventory")
