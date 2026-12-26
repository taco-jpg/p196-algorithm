#!/usr/bin/env python3
"""Preserve the complete original237 once, all current receipts, and thirteen full continuation results."""
import base64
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
               "original237-download.json", "original237-artifact-metadata.json"):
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
download_path = tmp / (t.APPLICATION_RUNTIME + "-original237-download.json")
if download_path.is_file() and not download_path.is_symlink():
    try:
        download_status = t.parse_json(download_path.read_bytes(), "Download status")["status"]
    except (KeyError, ValueError, TypeError) as error:
        custody_errors.append({"donor": "compiled237", "error": "download_receipt_invalid",
                               "detail": type(error).__name__ + ": " + str(error)})
complete_extraction = download_status == "EXACT_ORIGINAL237_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"
raw_zip_custody = {
    "original_run_id": 51934057440, "original_artifact_id": 17906942833,
    "expected_bytes": 1642941145,
    "expected_sha256": "19359a9baee5967aed12048ed9808a947e21310eb038a7279fc0ffbc6ec7ed32",
    "download_status": download_status, "accepted_result_claimed": False,
    "case_aliases_synthesized": 0,
    "status": "NOT_DUPLICATED_AFTER_COMPLETE_EXTRACTION" if complete_extraction
              else "NO_COMPLETE_AUTHENTICATED_ZIP_AVAILABLE",
}
if not complete_extraction:
    zip_source = tmp / (t.APPLICATION_RUNTIME + "-original237.zip")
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
            zip_name = "original/compiled237.zip"
            destination = out / zip_name
            destination.parent.mkdir(parents=True, exist_ok=True)
            if destination.exists():
                assert destination.is_file() and not destination.is_symlink()
                assert os.path.samefile(zip_source, destination)
            else:
                os.link(zip_source, destination)
            copied[zip_name] = {"bytes": count, "sha256": digest.hexdigest()}
            raw_zip_custody.update({
                "status": "EXACT_ORIGINAL237_ZIP_PRESERVED_AFTER_INCOMPLETE_EXTRACTION",
                "path": zip_name, "identity": dict(copied[zip_name]),
                "qualification": "Whole pinned ZIP preserved from the sole acquisition; extraction/admission failed. No proof or acceptance is inferred.",
            })
        else:
            custody_errors.append({"donor": "compiled237", "error": "incomplete_or_changed_zip",
                                   "observed": raw_zip_custody["observed"]})

# A complete extraction is preserved once as the original authority tree.
# An incomplete extraction is retained separately as unauthenticated diagnostics.
directory = tmp / (t.APPLICATION_RUNTIME + "-compiled237-donor")
prefix = "original/compiled237/"
partial_original_files = {}
if complete_extraction:
    binding_path = t.safe_path(directory, "artifact-bindings.json")
    if binding_path.is_file() and not binding_path.is_symlink():
        original_binding_raw = t.regular_bytes(directory, "artifact-bindings.json")
        assert {**t.record(original_binding_raw), "computed_git_blob": t.git_blob(original_binding_raw)} == {"bytes":8783257,"computed_git_blob":"64141d3b65b30e92db82f3f0f3c82d345f688d57","sha256":"a2c7d3fdee8b413dbabcacbf028743d31ce102d02e5d9651588f6222866dedbb"}
        original_binding = t.parse_json(original_binding_raw, "Original237 complete binding")
        original_files = original_binding.get("files")
        t.require(isinstance(original_files, dict), "Original237 inventory is not a mapping")
        if len(original_files) != 20810:
            custody_errors.append({"donor": "compiled237", "error": "original_payload_count",
                                   "expected": 20810, "actual": len(original_files)})
        for name in sorted(set(original_files) | {"artifact-bindings.json"}):
            copy(t.safe_path(directory, name), prefix + name, link_original=True)
        for name, identity in original_files.items():
            if copied.get(prefix + name) != identity:
                custody_errors.append({"donor": "compiled237", "path": name,
                                       "expected": identity, "copied": copied.get(prefix + name)})
    else:
        copy(binding_path, prefix + "artifact-bindings.json", link_original=True)
elif directory.is_dir() and not directory.is_symlink():
    for path in sorted(directory.rglob("*")):
        if path.is_symlink():
            custody_errors.append({"donor": "compiled237", "error": "partial_directory_symlink",
                                   "path": path.relative_to(directory).as_posix()})
        elif path.is_file():
            name = path.relative_to(directory).as_posix()
            diagnostic_name = "diagnostics/original237-partial/" + name
            copy(path, diagnostic_name, link_original=True)
            partial_original_files[name] = copied.get(diagnostic_name)
view_prefixes = {
    "compiled237": "original/compiled237/",
    "compiled233": "original/compiled237/original/original233/",
    "compiled226": "original/compiled237/original/original233/original/compiled226/",
    "compiled220": "original/compiled237/original/original233/original/compiled226/original/original220/",
    "compiled213": "original/compiled237/original/original233/original/compiled226/original/original220/original/compiled213/",
    "compiled194": "original/compiled237/original/original233/original/compiled226/original/original220/original/compiled213/original/compiled194/",
    "centralone": "original/compiled237/original/original233/original/compiled226/original/original220/original/compiled213/original/compiled194/original/centralone/",
    "uniform": "original/compiled237/original/original233/original/compiled226/original/original220/original/compiled213/original/compiled194/original/centralone/original/uniform/",
    "history": "original/compiled237/original/original233/original/compiled226/original/original220/original/compiled213/original/compiled194/original/centralone/original/history/",
    "actual1359": "original/compiled237/original/original233/original/compiled226/original/original220/original/compiled213/original/compiled194/original/actual1359/"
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
    "original237_raw_zip_custody": raw_zip_custody,
    "original237_partial_directory_diagnostics": partial_original_files,
    "owned_streamed_files": streamed_records,
    "historical_original220_failed_module": None,
    "historical_original220_compiler_location": None,
    "scope": "One exact original237 DATA carrier is retained once, including complete233/226/220/213/194 and all older authorities. Original233 historical a1e3 source and complete failed-stage logs remain unchanged; only current FiveRow selects the reviewed kernel-mode mitigation. Five complete original sets35 are reused and eight roots remain to build. All13 FIRST replays and20 complete source/imported audits373args remain mandatory. The accepted38/imported29/products266/owners23 scope, genuine6535 ledger and1800/1790 native limits are unchanged. A new301 before epoch and357 final fingerprints remain separate from original233 before301 and original220 before294. No historical after record or source-level stack-overflow hotspot is invented. Complete current raw receipts, all owned stage logs and the whole old carrier are retained regardless of success; bounded stdout is raw-byte transport with no acceptance claim.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"], "custody_errors": custody_errors}))
print(json.dumps({"status": "ORIGINAL237_RAW_ZIP_CUSTODY", "custody": raw_zip_custody,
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
             t.APPLICATION_RUNTIME + "-original237-download.json",
             t.APPLICATION_RUNTIME + "-original237-artifact-metadata.json"):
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

# Export current native authority as raw bytes, independently of its semantic status.
# Full artifact files stay authoritative; this bounded transport never parses them.
CURRENT_RAW_EXPORT_LIMITS = {
    "chunk_raw_bytes": 49152,
    "file_raw_bytes": 32 * 1024 * 1024,
    "total_raw_bytes": 64 * 1024 * 1024,
}
current_raw_names = [
    t.APPLICATION_RUNTIME + "-verification.json",
    t.APPLICATION_RUNTIME + "-acceptance.json",
    t.APPLICATION_RUNTIME + "-full-imported-audits.json",
    "streamed-build/streamed-build-progress.json",
    *["streamed-build/%02d.log" % i for i in range(10)],
]
current_raw_files, current_raw_unavailable = [], []
current_raw_total = 0
for current_name in current_raw_names:
    current_path = out / current_name
    if current_name not in copied or not current_path.is_file() or current_path.is_symlink():
        current_raw_unavailable.append({"member": current_name, "reason": "NO_PRESERVED_REGULAR_FILE"})
        continue
    current_size = current_path.stat().st_size
    if current_size > CURRENT_RAW_EXPORT_LIMITS["file_raw_bytes"]:
        current_raw_unavailable.append({
            "member": current_name, "reason": "FILE_RAW_BYTE_LIMIT",
            "bytes": current_size, "artifact_identity": pins.get(current_name),
            "complete_file_retained": True})
        continue
    if current_raw_total + current_size > CURRENT_RAW_EXPORT_LIMITS["total_raw_bytes"]:
        current_raw_unavailable.append({
            "member": current_name, "reason": "TOTAL_RAW_BYTE_LIMIT",
            "bytes": current_size, "artifact_identity": pins.get(current_name),
            "complete_file_retained": True})
        continue
    current_raw = current_path.read_bytes()
    current_identity = {**t.record(current_raw), "computed_git_blob": t.git_blob(current_raw)}
    t.require(len(current_raw) == current_size
              and t.record(current_raw) == copied[current_name]
              and current_identity == pins[current_name],
              "Preserved current raw receipt changed before export: " + current_name)
    current_chunks = []
    for offset in range(0, len(current_raw), CURRENT_RAW_EXPORT_LIMITS["chunk_raw_bytes"]):
        chunk = current_raw[offset:offset + CURRENT_RAW_EXPORT_LIMITS["chunk_raw_bytes"]]
        chunk_identity = {**t.record(chunk), "computed_git_blob": t.git_blob(chunk)}
        encoded = base64.b64encode(chunk)
        transport_identity = {**t.record(encoded), "computed_git_blob": t.git_blob(encoded)}
        current_chunks.append({"offset": offset, **chunk_identity,
                               "transport_identity": transport_identity})
        print(json.dumps({
            "schema": "p196-thirteen-source-current-raw-receipt-chunk-v1",
            "source_commit": os.environ["GITHUB_SHA"],
            "run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "member": current_name, "identity": current_identity,
            "offset": offset, "chunk_identity": chunk_identity,
            "transport_identity": transport_identity,
            "encoding": "base64_text", "data": encoded.decode("ascii"),
            "mathematical_acceptance_claim": False,
        }, sort_keys=True))
    current_raw_files.append({"member": current_name, **current_identity,
                              "chunks": current_chunks})
    current_raw_total += len(current_raw)
print(json.dumps({
    "schema": "p196-thirteen-source-current-raw-receipt-export-index-v1",
    "status": ("ALL_FOURTEEN_CURRENT_RAW_RECORDS_EXPORTED"
               if len(current_raw_files) == 14 else "PARTIAL_CURRENT_RAW_VISIBILITY_FILES_RETAINED"),
    "source_commit": os.environ["GITHUB_SHA"],
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "expected_members": current_raw_names, "files": current_raw_files,
    "unavailable": current_raw_unavailable,
    "limits": CURRENT_RAW_EXPORT_LIMITS, "total_raw_bytes": current_raw_total,
    "complete_artifact_files_authoritative": True,
    "json_reserialization": False, "new_original_acquisitions": 0,
    "mathematical_acceptance_claim": False,
}, sort_keys=True))

if custody_errors:
    raise RuntimeError("Consumed original authority was not retained exactly; see preserved inventory")
