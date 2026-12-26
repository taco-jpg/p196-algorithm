#!/usr/bin/env python3
"""Preserve the complete original226 once, all current receipts, and thirteen full continuation results."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-post220-streamed"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-thirteen-post220-streamed-evidence"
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
               "original226-download.json", "original226-artifact-metadata.json"):
    name = "serotine90-thirteen-post220-streamed-" + suffix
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
download_path = tmp / (t.APPLICATION_RUNTIME + "-original226-download.json")
if download_path.is_file() and not download_path.is_symlink():
    try:
        download_status = t.parse_json(download_path.read_bytes(), "Download status")["status"]
    except (KeyError, ValueError, TypeError) as error:
        custody_errors.append({"donor": "compiled226", "error": "download_receipt_invalid",
                               "detail": type(error).__name__ + ": " + str(error)})
complete_extraction = download_status == "EXACT_ORIGINAL226_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"
raw_zip_custody = {
    "original_run_id": 51921126532, "original_artifact_id": 17901178292,
    "expected_bytes": 1595963780,
    "expected_sha256": "435c0e5c8c1ead306801d3430f8a2ed1bac6715ed18cb0160209ba88de8971f8",
    "download_status": download_status, "accepted_result_claimed": False,
    "case_aliases_synthesized": 0,
    "status": "NOT_DUPLICATED_AFTER_COMPLETE_EXTRACTION" if complete_extraction
              else "NO_COMPLETE_AUTHENTICATED_ZIP_AVAILABLE",
}
if not complete_extraction:
    zip_source = tmp / (t.APPLICATION_RUNTIME + "-original226.zip")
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
            zip_name = "original/compiled226.zip"
            destination = out / zip_name
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists():
                assert destination.is_file() and not destination.is_symlink()
                assert os.path.samefile(zip_source, destination)
            else:
                os.link(zip_source, destination)
            copied[zip_name] = {"bytes": count, "sha256": digest.hexdigest()}
            raw_zip_custody.update({
                "status": "EXACT_ORIGINAL226_ZIP_PRESERVED_AFTER_INCOMPLETE_EXTRACTION",
                "path": zip_name, "identity": dict(copied[zip_name]),
                "qualification": "Whole pinned ZIP preserved from the sole acquisition; extraction/admission failed. No proof or acceptance is inferred.",
            })
        else:
            custody_errors.append({"donor": "compiled226", "error": "incomplete_or_changed_zip",
                                   "observed": raw_zip_custody["observed"]})

# A complete extraction is preserved once as the original authority tree.
# An incomplete extraction is retained separately as unauthenticated diagnostics.
directory = tmp / (t.APPLICATION_RUNTIME + "-compiled226-donor")
prefix = "original/compiled226/"
partial_original_files = {}
if complete_extraction:
    binding_path = t.safe_path(directory, "artifact-bindings.json")
    if binding_path.is_file() and not binding_path.is_symlink():
        original_binding_raw = t.regular_bytes(directory, "artifact-bindings.json")
        assert {**t.record(original_binding_raw), "computed_git_blob": t.git_blob(original_binding_raw)} == {"bytes":7724777,"computed_git_blob":"4e9536e724344a9c1794daf823cc13b57e6e44bb","sha256":"6b2391677834959d0a70a840f52e07dbc68fa28e511420485c4a80ba6440791e"}
        original_binding = t.parse_json(original_binding_raw, "Original226 complete binding")
        original_files = original_binding.get("files")
        t.require(isinstance(original_files, dict), "Original226 inventory is not a mapping")
        if len(original_files) != 19527:
            custody_errors.append({"donor": "compiled226", "error": "original_payload_count",
                                   "expected": 19527, "actual": len(original_files)})
        for name in sorted(set(original_files) | {"artifact-bindings.json"}):
            copy(t.safe_path(directory, name), prefix + name, link_original=True)
        for name, identity in original_files.items():
            if copied.get(prefix + name) != identity:
                custody_errors.append({"donor": "compiled226", "path": name,
                                       "expected": identity, "copied": copied.get(prefix + name)})
    else:
        copy(binding_path, prefix + "artifact-bindings.json", link_original=True)
elif directory.is_dir() and not directory.is_symlink():
    for path in sorted(directory.rglob("*")):
        if path.is_symlink():
            custody_errors.append({"donor": "compiled226", "error": "partial_directory_symlink",
                                   "path": path.relative_to(directory).as_posix()})
        elif path.is_file():
            name = path.relative_to(directory).as_posix()
            diagnostic_name = "diagnostics/original226-partial/" + name
            copy(path, diagnostic_name, link_original=True)
            partial_original_files[name] = copied.get(diagnostic_name)
view_prefixes = {
    "compiled226": "original/compiled226/",
    "compiled220": "original/compiled226/original/original220/",
    "compiled213": "original/compiled226/original/original220/original/compiled213/",
    "compiled194": "original/compiled226/original/original220/original/compiled213/original/compiled194/",
    "centralone": "original/compiled226/original/original220/original/compiled213/original/compiled194/original/centralone/",
    "uniform": "original/compiled226/original/original220/original/compiled213/original/compiled194/original/centralone/original/uniform/",
    "history": "original/compiled226/original/original220/original/compiled213/original/compiled194/original/centralone/original/history/",
    "actual1359": "original/compiled226/original/original220/original/compiled213/original/compiled194/original/actual1359/"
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

# Preserve every owned streamed byte, including incomplete stage logs and progress.
streamed_directory = tmp / t.APPLICATION_RUNTIME
streamed_records = {}
if streamed_directory.is_dir() and not streamed_directory.is_symlink():
    for path in sorted(streamed_directory.rglob("*")):
        if path.is_symlink():
            custody_errors.append({"error": "streamed_symlink", "path": str(path)})
        elif path.is_file():
            relative = path.relative_to(streamed_directory).as_posix()
            name = "streamed-build/" + relative
            copy(path, name)
            streamed_records[relative] = copied.get(name)
        elif not path.is_dir():
            custody_errors.append({"error": "streamed_special_file", "path": str(path)})
for suffix in ("prepare.log", "after.log", "check.log", "native-wrapper.log"):
    source = tmp / (t.APPLICATION_RUNTIME + "-" + suffix)
    if source.is_file() and not source.is_symlink():
        copy(source, source.name)


binding = {
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "files": copied,
    "missing": sorted(set(missing)),
    "custody_errors": custody_errors,
    "preserved_original_view_prefixes": view_prefixes,
    "original226_raw_zip_custody": raw_zip_custody,
    "original226_partial_directory_diagnostics": partial_original_files,
    "owned_streamed_files": streamed_records,
    "historical_original220_failed_module": None,
    "historical_original220_compiler_location": None,
    "scope": "One exact original226 DATA carrier is preserved once with its complete220/213/194 lineage and all older authorities. Complete raw streamed logs, progress and canonical reports are retained even on failure; no compiler location is inferred from original220 rules-only incomplete report. Five complete original product sets35 are reusable; all others remain unbuilt/failed until the current gate. One live invocation authenticates all historical sources/receipts, restores266 accepted products and admits35. Current301 pre-native fingerprints and357 final fingerprints stay distinct from historical before294; no missing historical after snapshot is invented. Eight selected builds use the unchanged1800/1790-second limit; unchanged canonical verification requires13 FIRSTs and20 full source audits/373 arguments, followed by13 full imported-example files. Genuine6535 remains the only installed baseline, with exactly13 actual current object/trace keys and no union of archived6517. Original accepted modules38/imports29/owners23 and all source/control authority remain exact. No whole F8 or actual196 resolution is asserted.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"], "custody_errors": custody_errors}))
print(json.dumps({"status": "ORIGINAL226_RAW_ZIP_CUSTODY", "custody": raw_zip_custody,
                  "partial_diagnostic_files": len(partial_original_files)}, sort_keys=True))
pins = {}
for name in ("artifact-bindings.json", "serotine90-thirteen-post220-streamed-verification.json",
             t.LEDGER, "serotine90-thirteen-post220-streamed-acceptance.json",
             "serotine90-thirteen-post220-streamed-intake.json",
             "serotine90-thirteen-post220-streamed-full-imported-audits.json",
             t.APPLICATION_RUNTIME + "-compiled-prefix-intake.json",
             t.APPLICATION_RUNTIME + "-compiled-prefix-after.json",
             t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json",
             t.APPLICATION_RUNTIME + "-compiled-prefix-progress.json",
             t.APPLICATION_RUNTIME + "-original226-download.json",
             t.APPLICATION_RUNTIME + "-original226-artifact-metadata.json"):
    path = out / name
    if path.is_file():
        data = path.read_bytes()
        pins[name] = {
            "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        }
for relative in streamed_records:
    path = out / "streamed-build" / relative
    raw = path.read_bytes()
    pins["streamed-build/" + relative] = {**t.record(raw), "computed_git_blob": t.git_blob(raw)}
print(json.dumps({
    "status": "ORIGINAL_RECEIPT_IDENTITIES",
    "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
    "pins": pins,
}, sort_keys=True))
# Emit the complete diagnostic tail already retained by the canonical report.
# This changes evidence visibility only; report bytes and verification stay exact.
diagnostic_name = "serotine90-thirteen-post220-streamed-verification.json"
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
