#!/usr/bin/env python3
"""Preserve the complete original213 once, all current receipts, and thirteen full continuation results."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-nine-fifteen-outer-five-second-growth-exclusion-evidence"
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
               "compiled-prefix-intake.json", "compiled-prefix-after.json", "compiled-prefix-progress.json",
               "original213-download.json", "original213-artifact-metadata.json"):
    name = "serotine90-nine-fifteen-outer-five-second-growth-exclusion-" + suffix
    copy(tmp / name, name)

failure_name = t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json"
if (tmp / failure_name).is_file():
    copy(tmp / failure_name, failure_name)

consumed = {tag: {} for tag in t.PRODUCER_TAGS}
receipt_path = tmp / (t.APPLICATION_RUNTIME + "-intake.json")
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) <= set(t.PRODUCER_TAGS)
custody_errors = []
# Preserve the sole authenticated ZIP if exact extraction failed. This is
# archival failure evidence only; no missing aliases or accepted keys are made.
download_status = None
download_path = tmp / (t.APPLICATION_RUNTIME + "-original213-download.json")
if download_path.is_file() and not download_path.is_symlink():
    try:
        download_status = t.parse_json(download_path.read_bytes(), "Download status")["status"]
    except (KeyError, ValueError, TypeError) as error:
        custody_errors.append({"donor": "compiled213", "error": "download_receipt_invalid",
                               "detail": type(error).__name__ + ": " + str(error)})
complete_extraction = download_status == "EXACT_ORIGINAL213_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"
raw_zip_custody = {
    "original_run_id": 51904249085, "original_artifact_id": 17895183389,
    "expected_bytes": 1556744619,
    "expected_sha256": "bc74f1fb18b4d84979e9f4025f17a0f6afaa03c8757b67f3eb81e557ee3a8094",
    "download_status": download_status, "accepted_result_claimed": False,
    "case_aliases_synthesized": 0,
    "status": "NOT_DUPLICATED_AFTER_COMPLETE_EXTRACTION" if complete_extraction
              else "NO_COMPLETE_AUTHENTICATED_ZIP_AVAILABLE",
}
if not complete_extraction:
    zip_source = tmp / (t.APPLICATION_RUNTIME + "-original213.zip")
    if zip_source.is_file() and not zip_source.is_symlink():
        before_zip = zip_source.stat()
        digest, count = hashlib.sha256(), 0
        with zip_source.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
                count += len(chunk)
        after_zip = zip_source.stat()
        stable = (before_zip.st_dev, before_zip.st_ino, before_zip.st_size, before_zip.st_mtime_ns) == (
            after_zip.st_dev, after_zip.st_ino, after_zip.st_size, after_zip.st_mtime_ns)
        raw_zip_custody["observed"] = {"bytes": count, "sha256": digest.hexdigest(),
                                     "stable_during_hash": stable}
        if (stable and count == before_zip.st_size == raw_zip_custody["expected_bytes"]
                and digest.hexdigest() == raw_zip_custody["expected_sha256"]):
            zip_name = "original/compiled213.zip"
            destination = out / zip_name
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists():
                assert destination.is_file() and not destination.is_symlink()
                assert os.path.samefile(zip_source, destination)
            else:
                os.link(zip_source, destination)
            copied[zip_name] = {"bytes": count, "sha256": digest.hexdigest()}
            raw_zip_custody.update({
                "status": "EXACT_ORIGINAL213_ZIP_PRESERVED_AFTER_INCOMPLETE_EXTRACTION",
                "path": zip_name, "identity": dict(copied[zip_name]),
                "qualification": "Whole pinned ZIP preserved from the sole acquisition; extraction/admission failed. No proof or acceptance is inferred.",
            })
        else:
            custody_errors.append({"donor": "compiled213", "error": "incomplete_or_changed_zip",
                                   "observed": raw_zip_custody["observed"]})

# A complete extraction is preserved once as the original authority tree.
# An incomplete extraction is retained separately as unauthenticated diagnostics.
directory = tmp / (t.APPLICATION_RUNTIME + "-compiled213-donor")
prefix = "original/compiled213/"
partial_original_files = {}
if complete_extraction:
    binding_path = t.safe_path(directory, "artifact-bindings.json")
    if binding_path.is_file() and not binding_path.is_symlink():
        original_binding = t.parse_json(
            t.regular_bytes(directory, "artifact-bindings.json"), "Original213 complete binding")
        original_files = original_binding.get("files")
        t.require(isinstance(original_files, dict), "Original213 inventory is not a mapping")
        if len(original_files) != 18887:
            custody_errors.append({"donor": "compiled213", "error": "original_payload_count",
                                   "expected": 18887, "actual": len(original_files)})
        for name in sorted(set(original_files) | {"artifact-bindings.json"}):
            copy(t.safe_path(directory, name), prefix + name, link_original=True)
        for name, identity in original_files.items():
            if copied.get(prefix + name) != identity:
                custody_errors.append({"donor": "compiled213", "path": name,
                                       "expected": identity, "copied": copied.get(prefix + name)})
    else:
        copy(binding_path, prefix + "artifact-bindings.json", link_original=True)
elif directory.is_dir() and not directory.is_symlink():
    for path in sorted(directory.rglob("*")):
        if path.is_symlink():
            custody_errors.append({"donor": "compiled213", "error": "partial_directory_symlink",
                                   "path": path.relative_to(directory).as_posix()})
        elif path.is_file():
            name = path.relative_to(directory).as_posix()
            diagnostic_name = "diagnostics/original213-partial/" + name
            copy(path, diagnostic_name, link_original=True)
            partial_original_files[name] = copied.get(diagnostic_name)
view_prefixes = {
    "compiled213": "original/compiled213/",
    "compiled194": "original/compiled213/original/compiled194/",
    "centralone": "original/compiled213/original/compiled194/original/centralone/",
    "uniform": "original/compiled213/original/compiled194/original/centralone/original/uniform/",
    "history": "original/compiled213/original/compiled194/original/centralone/original/history/",
    "actual1359": "original/compiled213/original/compiled194/original/actual1359/"
}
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
    "original213_raw_zip_custody": raw_zip_custody,
    "original213_partial_directory_diagnostics": partial_original_files,
    "scope": "One exact original213 ZIP retains the complete original194 once, all nested accepted authorities, and four original194 compiled but unreplayed sources. Original213 before294 receipts and failed diagnostics remain intact; no missing historical after snapshot is invented. Only their28 complete products are admitted; two historical failed partial ileans remain archived diagnostics. A new real294 pre-native fingerprint epoch protects266 accepted and28 reused products; no historical after snapshot is invented. Nine remaining sources build. The complete original213 binding and18887 payloads are preserved once under original/compiled213, including all raw failed receipts. Thirteen fresh modules receive thirteen FIRST official SAME-object replays and twenty complete registered audits with373 explicit arguments. Thirteen byte-pinned imported-example files independently compile all twenty full public types without output objects. The actual imported closure has29 modules;38 accepted originals remain restored custody with266 products and23 ownership files. Only the genuine6535-byte current central-one ledger is installed and only thirteen fresh keys may be added. Complete uniform/history originals and original518675, including original518620 compilation and exact prior2/new2 first-replay partition, remain authenticated inside one central-one archive. One separate originalactual1359 archive retains all1976 payloads plus binding and the complete nestedgeneric1359 history; selected4 sources/28 products/two owners are authenticated separately. Its archived6517 ledger is never installed or unioned. All357 current old-plus-new product bytes and filesystem identities are protected. No accepted input compilation, accepted proof replay, or synthetic ledger entry is allowed. The thirteen targets develop same-row five-column and double-growth certificates and exclude the second-growth placement of the actual outer-five configuration while preserving the complete parent bindings and the T=3 alternative. No whole F8 exclusion or original196 resolution is claimed.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"], "custody_errors": custody_errors}))
print(json.dumps({"status": "ORIGINAL213_RAW_ZIP_CUSTODY", "custody": raw_zip_custody,
                  "partial_diagnostic_files": len(partial_original_files)}, sort_keys=True))
pins = {}
for name in ("artifact-bindings.json", "serotine90-nine-fifteen-outer-five-second-growth-exclusion-verification.json",
             t.LEDGER, "serotine90-nine-fifteen-outer-five-second-growth-exclusion-acceptance.json",
             "serotine90-nine-fifteen-outer-five-second-growth-exclusion-intake.json",
             "serotine90-nine-fifteen-outer-five-second-growth-exclusion-full-imported-audits.json",
             t.APPLICATION_RUNTIME + "-compiled-prefix-intake.json",
             t.APPLICATION_RUNTIME + "-compiled-prefix-after.json",
             t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json",
             t.APPLICATION_RUNTIME + "-compiled-prefix-progress.json",
             t.APPLICATION_RUNTIME + "-original213-download.json",
             t.APPLICATION_RUNTIME + "-original213-artifact-metadata.json"):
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
diagnostic_name = "serotine90-nine-fifteen-outer-five-second-growth-exclusion-verification.json"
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
