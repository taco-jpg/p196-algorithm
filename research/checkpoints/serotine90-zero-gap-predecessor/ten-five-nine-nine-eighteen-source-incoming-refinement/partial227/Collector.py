#!/usr/bin/env python3
"""Preserve eighteen-FIRST results and the complete original223 carrier with all nested authorities."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
admission_path = packet / "admit_compiled223.py"
assert t.git_blob(admission_path.read_bytes()) == "a608a8a476af63eba48a6ffd3d093ec67f1e48c5"
admission_spec = importlib.util.spec_from_file_location("collector_original223_admission", admission_path)
assert admission_spec is not None and admission_spec.loader is not None
admission = importlib.util.module_from_spec(admission_spec)
admission_spec.loader.exec_module(admission)
carrier_spec = admission.SPEC["future_carrier"]
out = tmp / "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-evidence"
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
paths += [admission.SPEC["reader_authority"][name] for name in ("path", "target_path")]
for name in sorted(set(paths)):
    copy(root / name, name)
for suffix in ("verification.json", "verification.log", "intake.json", "acceptance.json",
               "full-imported-audits.json", "host-boundary.json",
               "compiled-prefix-preparation.json", "compiled-prefix-intake.json", "compiled-prefix-after.json"):
    name = "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-" + suffix
    copy(tmp / name, name)

failure_name = t.APPLICATION_RUNTIME + "-compiled-prefix-failure.json"
failure_path = tmp / failure_name
if failure_path.exists() or failure_path.is_symlink():
    copy(failure_path, failure_name)

consumed = {tag: {} for tag in t.PRODUCER_TAGS}
receipt_path = tmp / (t.APPLICATION_RUNTIME + "-intake.json")
if receipt_path.is_file():
    receipt = json.loads(receipt_path.read_text())
    consumed = receipt.get("used_original_files", consumed)
    assert isinstance(consumed, dict) and set(consumed) <= set(t.PRODUCER_TAGS)
custody_errors = []
carrier_directory = tmp / carrier_spec["directory_name"]
carrier_prefix = "original/compiled223-carrier/"
directory = carrier_directory / carrier_spec["original208_view"]
prefix = carrier_prefix + carrier_spec["original208_view"]
binding_path = t.safe_path(carrier_directory, "artifact-bindings.json")
if not binding_path.is_file() or binding_path.is_symlink():
    copy(binding_path, carrier_prefix + "artifact-bindings.json", link_original=True)
else:
    original_raw = t.regular_bytes(carrier_directory, "artifact-bindings.json")
    t.check_pin(original_raw, carrier_spec["binding_pin"], "Pinned physical future-carrier binding")
    original_binding = t.parse_json(original_raw, "Complete physical future-carrier binding")
    original_files = original_binding.get("files")
    t.require(isinstance(original_files, dict), "Future carrier inventory is not a mapping")
    if len(original_files) != carrier_spec["expected_bound_payloads"]:
        custody_errors.append({"donor": "compiled223_carrier", "error": "original_payload_count",
                               "expected": carrier_spec["expected_bound_payloads"],
                               "actual": len(original_files)})
    if original_binding.get("missing", []) != carrier_spec["expected_missing"]:
        custody_errors.append({"donor": "compiled223_carrier", "error": "original_missing_inventory"})
    if original_binding.get("custody_errors", []) != carrier_spec["expected_custody_errors"]:
        custody_errors.append({"donor": "compiled223_carrier", "error": "original_custody_errors"})
    # One physical copy preserves every nested original; logical208 is never duplicated.
    for name in sorted(set(original_files) | {"artifact-bindings.json"}):
        copy(t.safe_path(carrier_directory, name), carrier_prefix + name, link_original=True)
    for name, identity in original_files.items():
        if copied.get(carrier_prefix + name) != identity:
            custody_errors.append({"donor": "compiled223_carrier", "path": name,
                                   "expected": identity, "copied": copied.get(carrier_prefix + name)})
view_prefixes = {
    "compiled223_carrier": carrier_prefix,
    "original218": carrier_prefix + carrier_spec["original218_view"],
    "original215": carrier_prefix + carrier_spec["original215_view"],
    "original211": carrier_prefix + carrier_spec["original211_view"],
    "continuation202": prefix,
}
for name, identity in consumed.get("continuation202", {}).items():
    actual = copied.get(prefix + name)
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
    "scope": "Three complete original223 compiled sets are reused unchanged; fifteen remaining source roots build before all eighteen FIRST official SAME-object replays and29 complete source/imported audits with321 explicit arguments. The old three-module import closure and45 accepted originals/315 products/24 owners stay exact. The315 plus21 reused products have336 exact current before/after fingerprints; final441 products are protected across imported audits. One physical original223 carrier preserves its complete218,215,211 and logical208/205/202 history. Historical223 failed before official replay or imported audit acceptance. Only genuine7514 ledger plus eighteen actual SAME-object keys is allowed. Full raw223 report bytes are exported without reconstructing text omitted from the canonical8000-character failure tail.",
}
(out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
print(json.dumps({"copied_files": len(copied), "missing": binding["missing"], "custody_errors": custody_errors}))
pins = {}
for name in ("artifact-bindings.json", "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.json",
             t.LEDGER, "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-acceptance.json",
             "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-intake.json",
             "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-full-imported-audits.json",
             "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-preparation.json",
             "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-intake.json",
             "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-after.json",
             "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-compiled-prefix-failure.json"):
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
diagnostic_name = "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.json"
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

# Export the one newly needed exact original223 report during this same acquisition.
# All older208/215 records remain byte-exact within the retained whole carrier.
# The raw export is independent of native acceptance and is never JSON reserialized.
original = admission.SPEC["original223"]
original_report_name = original["diagnostic_report"]
original_report_path = carrier_directory / original_report_name
if original_report_path.is_file() and not original_report_path.is_symlink():
    original_raw = t.regular_bytes(carrier_directory, original_report_name)
    original_pin = original["raw_receipt_pins"][original_report_name]
    t.check_pin(original_raw, original_pin, "Exact original223 raw report export")
    assert len(original_raw) == 831884 and len(original_raw) <= 1024 * 1024
    original_chunks = []
    for offset in range(0, len(original_raw), 49152):
        chunk = original_raw[offset:offset + 49152]
        chunk_pin = {**t.record(chunk), "computed_git_blob": t.git_blob(chunk)}
        original_chunks.append({"offset": offset, **chunk_pin})
        print(json.dumps({
            "schema": "p196-original223-selected-raw-base64-chunk-v1",
            "original_source_commit": original["source_commit"],
            "original_run_id": original["run_id"],
            "original_artifact_id": original["artifact"]["id"],
            "original_member": original_report_name, "original_identity": original_pin,
            "offset": offset, "chunk_identity": chunk_pin,
            "encoding": "base64_text", "data": base64.b64encode(chunk).decode("ascii"),
            "mathematical_acceptance_claim": False,
        }, sort_keys=True))
    assert len(original_chunks) == 17
    print(json.dumps({
        "schema": "p196-original223-selected-raw-export-index-v1",
        "original_run_id": original["run_id"],
        "files": [{"original_member": original_report_name, **original_pin, "chunks": original_chunks}],
        "total_raw_bytes": len(original_raw), "single_existing_archive_acquisition": True,
        "new_original_acquisitions": 0, "json_reserialization": False,
        "mathematical_acceptance_claim": False,
        "earlier_discarded_build_stdout_reconstructed": False,
    }, sort_keys=True))
else:
    print(json.dumps({"status": "ORIGINAL223_SELECTED_RAW_EXPORT_UNAVAILABLE",
                      "original_member": original_report_name}, sort_keys=True))

if custody_errors:
    raise RuntimeError("Consumed original authority was not retained exactly; see preserved inventory")
