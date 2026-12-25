#!/usr/bin/env python3
"""Preserve the actual F8 result and both complete authenticated original authorities."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-f8-minimum-gap-exclusion"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("f8_minimum_gap_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-two-seven-seven-seven-f8-minimum-gap-exclusion-evidence"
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
         *t.CONTROLS, *manifest["ownership_files"], *t.F8_SUPPORT_FILES,
         *[row["path"] for row in t.F8_AUTHORITY_HELPERS.values()]]
for module in [*[row["module"] for row in manifest["targets"]],
               *manifest["accepted_dependencies"]]:
    paths += [t.source_path(module), *t.build_paths(module)]
paths += [path.as_posix() for path in packet.rglob("*") if path.is_file()]
for name in sorted(set(paths)):
    copy(root / name, name)
for suffix in ("verification.json", "verification.log", "intake.json", "acceptance.json"):
    name = "serotine90-two-seven-seven-seven-f8-minimum-gap-exclusion-" + suffix
    copy(tmp / name, name)

consumed = {tag: {} for tag in t.PRODUCER_TAGS}
receipt_path = tmp / (t.F8_RUNTIME + "-intake.json")
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) <= set(t.PRODUCER_TAGS)
custody_errors = []
for tag in t.PRODUCER_TAGS:
    donor = tmp / (t.F8_RUNTIME + "-" + tag + "-donor")
    original = t.PRODUCERS[tag]
    used = consumed.get(tag, {})
    assert isinstance(used, dict)
    original_names = {
        "artifact-bindings.json", t.LEDGER,
        original["report"], original["acceptance"], original["intake"], original["log"],
        *t.CONTROLS, *original["fixed_files"], *original["raw_receipt_pins"],
    }
    for module in t.F8_ACCEPTED_MODULES:
        if t.F8_MODULE_DONORS[module] == tag:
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
    "scope": "Actual copies only. One fresh F8 adapter, one first official SAME-object replay and one complete40-argument audit. All54 accepted imports retain378 products plus the one genuine4671-byte Suffix ledger. Both original successful artifacts, Suffix1/1/2 and Central2/2/3, remain complete under original/suffix/ and original/central/ with their separate bindings, raw receipts, all authenticated nested histories and unchanged39 ownership files. The original ledger's54 selected memberships are observed; exactly the five proved-absence constraints are required, without assuming Foundation absence or inserting any accepted-input key. Both immutable authority helpers and the unchanged growth authority support are retained. Failure receipts and every authenticated partial consumed map are preserved. One complete40-argument F8 minimum-gap endpoint excludes the SAME supplied admissible q/r/p history with G/NG/NG clocks, both full finite successor joins, the actual2777 zero-cut predecessor profile and p fourth cuts1/0, full target9910/nine-prefix/four-marker conditions, V=2*v and v=j+7, the later three nongrowth clocks and final-low row, F8, following-nine, complete nine collar and exit10. The accepted suffix witness is matched to the supplied first exit before the accepted minimum-gap obstruction is used. No actual196 occurrence, larger-gap exclusion or global P196 conclusion is asserted.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"], "custody_errors": custody_errors}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-two-seven-seven-seven-f8-minimum-gap-exclusion-verification.json",
             t.LEDGER, "serotine90-two-seven-seven-seven-f8-minimum-gap-exclusion-acceptance.json"):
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
if custody_errors:
    raise RuntimeError("Consumed original authority was not retained exactly; see preserved inventory")
