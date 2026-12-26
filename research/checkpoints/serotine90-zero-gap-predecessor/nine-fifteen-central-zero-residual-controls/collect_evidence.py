#!/usr/bin/env python3
"""Preserve seven fresh results and one complete authenticated central-one archive with nested histories."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-nine-fifteen-central-zero-residual-controls-evidence"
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
               "full-imported-audits.json", "host-boundary.json",
               "compiled-prefix-intake.json", "compiled-prefix-after.json"):
    name = "serotine90-nine-fifteen-central-zero-residual-controls-" + suffix
    copy(tmp / name, name)

consumed = {tag: {} for tag in t.PRODUCER_TAGS}
receipt_path = tmp / (t.APPLICATION_RUNTIME + "-intake.json")
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) <= set(t.PRODUCER_TAGS)
custody_errors = []
donor190 = tmp / (t.APPLICATION_RUNTIME + "-compiled190-donor")
view_prefixes = {
    "compiled190": "original/compiled190/",
    "centralone": "original/compiled190/original/centralone/",
    "uniform": "original/compiled190/original/centralone/original/uniform/",
    "history": "original/compiled190/original/centralone/original/history/",
}
original_binding_path = donor190 / "artifact-bindings.json"
if original_binding_path.is_file() and not original_binding_path.is_symlink():
    original_binding_raw = original_binding_path.read_bytes()
    assert t.git_blob(original_binding_raw) == "e4eba17c7f0569d26eb9fc02e5848e50341d1b0f"
    t.check_record(original_binding_raw, {
        "bytes": 5555944,
        "sha256": "68c4e118eb540459485897a30d743e0dc34c71e2994f95e56bba0369ebaf1913",
    }, "Exact original190 binding")
    original_binding = json.loads(original_binding_raw)
    assert original_binding["source_commit"] == "078ac61aa70fd0436d6a5a442301d5fb4e6ffde0"
    assert str(original_binding["run_id"]) == "51875879691"
    assert str(original_binding["run_attempt"]) == "1"
    assert original_binding["custody_errors"] == []
    original_files = original_binding["files"]
    assert isinstance(original_files, dict) and len(original_files) == 16254
    copy(original_binding_path, view_prefixes["compiled190"] + "artifact-bindings.json",
         link_original=True)
    for name, identity in sorted(original_files.items()):
        source = t.safe_path(donor190, name)
        if source.is_file() and not source.is_symlink():
            t.check_record(source.read_bytes(), identity, "Preserved original190 member: " + name)
        copy(source, view_prefixes["compiled190"] + name, link_original=True)
        if copied.get(view_prefixes["compiled190"] + name) != identity:
            custody_errors.append({"donor": "compiled190", "path": name,
                                   "expected": identity,
                                   "copied": copied.get(view_prefixes["compiled190"] + name)})
else:
    missing.append(view_prefixes["compiled190"] + "artifact-bindings.json")
for tag in t.PRODUCER_TAGS:
    used = consumed.get(tag, {})
    assert isinstance(used, dict)
    for name, identity in used.items():
        actual = copied.get(view_prefixes[tag] + name)
        if actual != identity:
            custody_errors.append({"donor": tag, "path": name,
                                   "expected": identity, "copied": actual})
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
    "compiled_prefix_original": {"source_commit": "078ac61aa70fd0436d6a5a442301d5fb4e6ffde0",
                                 "run_id": 51875879691, "artifact_id": 17882863798,
                                 "reused_compiled_modules": 6, "reused_products": 42,
                                 "all_seven_FIRST_replays_required": True,
                                 "complete_original_retained_prefix": "original/compiled190/"},
    "scope": "One complete original190 archive preserves six previously compiled modules and its exact Geometry failure, plus the complete embedded centralone/uniform/history originals. The six compiled42 products must remain byte/stat-identical; only corrected Geometry compiles. Seven fresh modules receive seven FIRST official SAME-object replays and nine complete 23/17/26/13/13/0/27/5/11-argument registered audits. Seven byte-pinned imported-example files independently compile all nine full public types without output objects. The actual imported closure has26 modules;34 accepted originals remain restored custody with238 products and21 ownership files. Only the genuine6535-byte current central-one ledger is installed and only seven fresh keys may be added. Complete uniform/history originals and current original518675, including original518620 compilation and exact prior2/new2 first-replay partition, remain authenticated. One current whole archive is retained; no duplicate nested donor copies are created. All accepted source/product bytes and filesystem identities are protected. No accepted input compilation, accepted proof replay, or synthetic ledger entry is allowed. The first four modules exclude only central-zero selectors000/010/100 under complete generic/growing/all-clock/actual13 premises. The fifth combines these exclusions with accepted central-one to retain the correlated17/16/2 tail. The closed0/102 control proves a fixed arbitrary canonical twelve-number history satisfying the stated modular, six-ancestor and full F8 continuation conditions; it makes no actual196 occurrence claim. Three full27/5/11 geometric theorems retain all actual six-row transition and centre assumptions. No residual110 exclusion, whole F8 exclusion, or original196 resolution is claimed.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"], "custody_errors": custody_errors}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-nine-fifteen-central-zero-residual-controls-verification.json",
             t.LEDGER, "serotine90-nine-fifteen-central-zero-residual-controls-acceptance.json",
             "serotine90-nine-fifteen-central-zero-residual-controls-intake.json",
             "serotine90-nine-fifteen-central-zero-residual-controls-full-imported-audits.json",
             "serotine90-nine-fifteen-central-zero-residual-controls-compiled-prefix-intake.json",
             "serotine90-nine-fifteen-central-zero-residual-controls-compiled-prefix-after.json"):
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
diagnostic_name = "serotine90-nine-fifteen-central-zero-residual-controls-verification.json"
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
