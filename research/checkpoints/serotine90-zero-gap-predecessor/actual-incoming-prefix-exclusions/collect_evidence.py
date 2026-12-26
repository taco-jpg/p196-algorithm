#!/usr/bin/env python3
"""Preserve seven incoming-prefix results and both complete original custody archives without duplicate nested copies."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/actual-incoming-prefix-exclusions"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-actual-incoming-prefix-exclusions-evidence"
out.mkdir(parents=True, exist_ok=True)
copied, missing = {}, []

def copy(source, name, link_original=False):
    if not source.is_file() or source.is_symlink():
        missing.append(name)
        return
    destination = out / name
    destination.parent.mkdir(parents=True, exist_ok=True)
    if link_original:
        # Only immutable donor payloads are linked; checked live products are copied separately.
        if destination.exists():
            assert destination.is_file() and not destination.is_symlink()
            assert destination.read_bytes() == source.read_bytes()
        else:
            os.link(source, destination)
    else:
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
for suffix in ("verification.json", "verification.log", "intake.json", "acceptance.json",
               "full-imported-audits.json", "host-boundary.json"):
    name = "serotine90-actual-incoming-prefix-exclusions-" + suffix
    copy(tmp / name, name)

consumed = {tag: {} for tag in t.PRODUCER_TAGS}
receipt_path = tmp / (t.APPLICATION_RUNTIME + "-intake.json")
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) <= set(t.PRODUCER_TAGS)
custody_errors = []
donor = tmp / (t.APPLICATION_RUNTIME + "-centralone-donor")
original = t.PRODUCERS["centralone"]
original_names = {
    "artifact-bindings.json", t.LEDGER,
    original["report"], original["acceptance"], original["intake"], original["log"],
    *t.CONTROLS, *original["fixed_files"], *original["additional_fixed_files"], *original["raw_receipt_pins"],
}
for module in t.APPLICATION_ACCEPTED_MODULES:
    if t.APPLICATION_MODULE_DONORS[module] != "actual1359":
        original_names.update([t.source_path(module), *t.build_paths(module)])
original_names.update(consumed.get("centralone", {}))
for tag in ("uniform", "history"):
    original_names.update("original/" + tag + "/" + name for name in consumed.get(tag, {}))
for name in sorted(original_names):
    copy(t.safe_path(donor,name), "original/centralone/" + name, link_original=True)
# Retain every bound original member, including any member not selected as a live input.
# These are two physical archives; uniform/history remain views inside centralone.
physical_originals = {
    "centralone": (donor, "original/centralone/", 15809),
    "actual1359": (tmp / (t.APPLICATION_RUNTIME + "-actual1359-donor"),
                   "original/actual1359/", 1976),
}
for tag, (directory, prefix, expected_payloads) in physical_originals.items():
    binding_path = t.safe_path(directory, "artifact-bindings.json")
    if not binding_path.is_file() or binding_path.is_symlink():
        copy(binding_path, prefix + "artifact-bindings.json", link_original=True)
        continue
    original_binding = t.parse_json(
        t.regular_bytes(directory, "artifact-bindings.json"), tag + " original binding")
    original_files = original_binding.get("files")
    t.require(isinstance(original_files, dict),
              "Original payload inventory is not a mapping: " + tag)
    if len(original_files) != expected_payloads:
        custody_errors.append({"donor": tag, "error": "original_payload_count",
                               "expected": expected_payloads, "actual": len(original_files)})
    for name in sorted(set(original_files) | {"artifact-bindings.json"}):
        copy(t.safe_path(directory, name), prefix + name, link_original=True)
    for name, identity in original_files.items():
        if copied.get(prefix + name) != identity:
            custody_errors.append({"donor": tag, "path": name,
                                   "expected": identity, "copied": copied.get(prefix + name)})
view_prefixes = {"centralone":"original/centralone/",
                 "uniform":"original/centralone/original/uniform/",
                 "history":"original/centralone/original/history/",
                 "actual1359":"original/actual1359/"}
for tag in t.PRODUCER_TAGS:
    used = consumed.get(tag,{})
    assert isinstance(used,dict)
    for name, identity in used.items():
        actual = copied.get(view_prefixes[tag] + name)
        if actual != identity:
            custody_errors.append({"donor":tag,"path":name,"expected":identity,"copied":actual})
audit_directory = tmp / (t.APPLICATION_RUNTIME + "-full-imported-audits")
if audit_directory.is_dir() and not audit_directory.is_symlink():
    for path in sorted(audit_directory.iterdir()):
        if path.is_file() and not path.is_symlink():
            copy(path, "full-imported-audits/" + path.name)

binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "custody_errors": custody_errors,
    "preserved_original_view_prefixes": view_prefixes,
    "scope": "Seven fresh sources receive seven FIRST official SAME-object replays and twenty complete registered/imported audits, retaining all188 explicit arguments and complete result types. Foundation is the only actual project import;38 accepted originals/266 products/23 ownership files remain restored unchanged. Complete centralone and actual1359 archives preserve original authority and the genuine6535 live ledger; archived6517 is not installed or unioned. All315 old/new product bytes and stat identities are protected. The exact generic/numeric incoming-prefix restrictions retain every width, clock, canonical-digit and time guard; no whole F8 or P196 resolution is claimed. No accepted proof recompilation/replay or synthetic key is allowed.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"], "custody_errors": custody_errors}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-actual-incoming-prefix-exclusions-verification.json",
             t.LEDGER, "serotine90-actual-incoming-prefix-exclusions-acceptance.json",
             "serotine90-actual-incoming-prefix-exclusions-intake.json",
             "serotine90-actual-incoming-prefix-exclusions-full-imported-audits.json"):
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
diagnostic_name = "serotine90-actual-incoming-prefix-exclusions-verification.json"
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
