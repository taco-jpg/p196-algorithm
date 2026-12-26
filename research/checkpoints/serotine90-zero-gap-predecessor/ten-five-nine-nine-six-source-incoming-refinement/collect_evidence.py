#!/usr/bin/env python3
"""Preserve six-source results and the complete original211 carrier with its untouched nested208 authority."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-six-source-incoming-refinement"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
out = tmp / "serotine90-ten-five-nine-nine-six-source-incoming-refinement-evidence"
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

paths = ["AGENTS.md", manifest["registry_path"], manifest["workflow_path"], t.LEDGER,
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
    name = "serotine90-ten-five-nine-nine-six-source-incoming-refinement-" + suffix
    copy(tmp / name, name)

consumed = {tag: {} for tag in t.PRODUCER_TAGS}
receipt_path = tmp / (t.APPLICATION_RUNTIME + "-intake.json")
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) <= set(t.PRODUCER_TAGS)
custody_errors = []
carrier = tmp / (t.APPLICATION_RUNTIME + "-carrier211-donor")
directory = t.safe_path(carrier, t.CARRIER211["original208_view"].rstrip("/"))
prefix = "original/carrier211/"
binding_path = t.safe_path(carrier, "artifact-bindings.json")
if not binding_path.is_file() or binding_path.is_symlink():
    copy(binding_path, prefix + "artifact-bindings.json", link_original=True)
else:
    original_raw = t.regular_bytes(carrier, "artifact-bindings.json")
    t.check_pin(original_raw, t.CARRIER211["binding_pin"],
                "Pinned original211 transport binding")
    original_binding = t.parse_json(original_raw, "Complete original211 transport binding")
    original_files = original_binding.get("files")
    t.require(isinstance(original_files, dict), "Original payload inventory is not a mapping")
    if len(original_files) != t.CARRIER211["expected_bound_payloads"]:
        custody_errors.append({"donor": "carrier211", "error": "original_payload_count",
                               "expected": t.CARRIER211["expected_bound_payloads"],
                               "actual": len(original_files)})
    # The complete physical parent is copied once. All older views stay nested inside it.
    for name in sorted(set(original_files) | {"artifact-bindings.json"}):
        copy(t.safe_path(carrier, name), prefix + name, link_original=True)
    for name, identity in original_files.items():
        if copied.get(prefix + name) != identity:
            custody_errors.append({"donor": "carrier211", "path": name,
                                   "expected": identity, "copied": copied.get(prefix + name)})
view_prefixes = {"carrier211": prefix,
                 "continuation202": prefix + t.CARRIER211["original208_view"]}
for name, identity in consumed.get("continuation202", {}).items():
    actual = copied.get(view_prefixes["continuation202"] + name)
    if actual != identity:
        custody_errors.append({"donor": "continuation202", "path": name,
                               "expected": identity, "copied": actual})
if receipt_path.is_file():
    for name, identity in receipt.get("protected_checkout_files", {}).items():
        if name not in copied:
            copy(t.safe_path(root, name), name)
        if copied.get(name) != identity:
            custody_errors.append({"context": "protected_checkout", "path": name,
                                   "expected": identity, "copied": copied.get(name)})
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
    "acquisition_carrier": t.carrier_metadata(),
    "scope": "Six fresh sources receive six FIRST official SAME-object replays and nine full source/imported audits with all106 explicit arguments and complete results. The actual old imported closure has3 modules;45 accepted originals/315 products/24 owners remain unchanged. One complete original211 transport carrier is retained once, including its unrelated nine-source failure and its complete successful208 continuation. Only the nested208 authority supplies accepted original45 and the genuine7514 ledger. No outer211 new source, object, ledger, key or proof result is admitted. All357 current product bytes and full imported-audit stat identities are protected. The original205/original202/older histories remain inside the authentic208 view.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"], "custody_errors": custody_errors}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-ten-five-nine-nine-six-source-incoming-refinement-verification.json",
             t.LEDGER, "serotine90-ten-five-nine-nine-six-source-incoming-refinement-acceptance.json",
             "serotine90-ten-five-nine-nine-six-source-incoming-refinement-intake.json",
             "serotine90-ten-five-nine-nine-six-source-incoming-refinement-full-imported-audits.json"):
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
diagnostic_name = "serotine90-ten-five-nine-nine-six-source-incoming-refinement-verification.json"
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

# Export only three already-authenticated small original208 records from this same
# necessary archive acquisition. These are raw bytes, not JSON reserialization.
export_names = [t.CONTINUATION_PRODUCER[key] for key in ("intake", "imported", "acceptance")]
export_payloads = []
for name in export_names:
    path = directory / name
    if path.is_file() and not path.is_symlink():
        raw = t.regular_bytes(directory, name)
        pin = t.CONTINUATION_PRODUCER["raw_receipt_pins"][name]
        t.check_pin(raw, pin, "Selected original208 raw export: " + name)
        assert len(raw) <= 512 * 1024
        export_payloads.append((name, raw, pin))
if len(export_payloads) == 3:
    assert sum(len(raw) for _, raw, _ in export_payloads) <= 1024 * 1024
    chunk_size = 49152
    export_index = []
    for name, raw, pin in export_payloads:
        chunks = []
        for offset in range(0, len(raw), chunk_size):
            chunk = raw[offset:offset + chunk_size]
            chunk_pin = {**t.record(chunk), "computed_git_blob": t.git_blob(chunk)}
            chunks.append({"offset": offset, **chunk_pin})
            print(json.dumps({
                "schema": "p196-original208-selected-raw-base64-chunk-v1",
                "original_source_commit": t.CONTINUATION_PRODUCER["source_commit"],
                "original_run_id": t.CONTINUATION_PRODUCER["run_id"],
                "original_artifact_id": t.CONTINUATION_PRODUCER["artifact"]["id"],
                "original_member": name, "original_identity": pin,
                "offset": offset, "chunk_identity": chunk_pin,
                "encoding": "base64_text", "data": base64.b64encode(chunk).decode("ascii"),
                "mathematical_acceptance_claim": False,
            }, sort_keys=True))
        export_index.append({"original_member": name, **pin, "chunks": chunks})
    print(json.dumps({
        "schema": "p196-original208-selected-raw-export-index-v1",
        "original_run_id": t.CONTINUATION_PRODUCER["run_id"],
        "files": export_index, "total_raw_bytes": sum(len(raw) for _, raw, _ in export_payloads),
        "single_existing_archive_acquisition": True, "new_original_acquisitions": 0,
        "json_reserialization": False, "mathematical_acceptance_claim": False,
    }, sort_keys=True))
else:
    print(json.dumps({"status": "ORIGINAL208_SELECTED_RAW_EXPORT_UNAVAILABLE",
                      "available_files": len(export_payloads)}, sort_keys=True))

# Export one exact saved original211 verification record from this same carrier.
# Its full build diagnostics are evidence only; this neither retries nor accepts that build.
carrier_report_name = t.CARRIER211["diagnostic_report"]
carrier_report_path = carrier / carrier_report_name
if carrier_report_path.is_file() and not carrier_report_path.is_symlink():
    raw = t.regular_bytes(carrier, carrier_report_name)
    pin = t.CARRIER211["raw_receipt_pins"][carrier_report_name]
    t.check_pin(raw, pin, "Exact original211 diagnostic report export")
    assert len(raw) == 834998 and len(raw) <= 1024 * 1024
    chunks = []
    for offset in range(0, len(raw), 49152):
        chunk = raw[offset:offset + 49152]
        chunk_pin = {**t.record(chunk), "computed_git_blob": t.git_blob(chunk)}
        chunks.append({"offset": offset, **chunk_pin})
        print(json.dumps({
            "schema": "p196-original211-verification-raw-base64-chunk-v1",
            "original_source_commit": t.CARRIER211["source_commit"],
            "original_run_id": t.CARRIER211["run_id"],
            "original_artifact_id": t.CARRIER211["artifact"]["id"],
            "original_member": carrier_report_name, "original_identity": pin,
            "offset": offset, "chunk_identity": chunk_pin,
            "encoding": "base64_text", "data": base64.b64encode(chunk).decode("ascii"),
            "mathematical_acceptance_claim": False,
        }, sort_keys=True))
    assert len(chunks) == 17
    print(json.dumps({
        "schema": "p196-original211-verification-raw-export-index-v1",
        "original_run_id": t.CARRIER211["run_id"],
        "files": [{"original_member": carrier_report_name, **pin, "chunks": chunks}],
        "total_raw_bytes": len(raw), "single_existing_archive_acquisition": True,
        "new_original_acquisitions": 0, "json_reserialization": False,
        "mathematical_acceptance_claim": False,
    }, sort_keys=True))
else:
    print(json.dumps({"status": "ORIGINAL211_VERIFICATION_RAW_EXPORT_UNAVAILABLE",
                      "original_member": carrier_report_name}, sort_keys=True))


if custody_errors:
    raise RuntimeError("Consumed original authority was not retained exactly; see preserved inventory")
