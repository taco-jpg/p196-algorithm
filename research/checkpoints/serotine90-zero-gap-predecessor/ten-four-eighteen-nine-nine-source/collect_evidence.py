#!/usr/bin/env python3
"""Preserve current native9 evidence and one complete original247 carrier.

This collector never compiles, replays, downloads or promotes a partial run.
An authenticated owned ZIP is retained before member traversal, and is removed
from the output only when every original member has been preserved exactly.
"""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import stat
import sys
import time

sys.dont_write_bytecode = True
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/ten-four-eighteen-nine-nine-source"
RUNTIME = "serotine90-ten-four-eighteen-nine-nine-source"
SPEC_PIN = "e3a7e73d41d84b9044ed06af91cbd91bd7c4773d"
INPUTS_PIN = "525a5f44808c7e7fdb58a0267a16ab416c1f2075"
CARRIER_SPEC_PIN = "ff816dc39c016e2a2674e6a7d3aa1238514080ef"
FETCH_PIN = "4fa10ca5b2d2622cba763e3a8fcb292319faccf5"
ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
TMP = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
OUTPUT = TMP / (RUNTIME + "-evidence")
DEADLINE = time.monotonic() + 290
MAX_RAW_FILE = 32 * 1024 * 1024
MAX_RAW_TOTAL = 64 * 1024 * 1024
RAW_CHUNK = 49152

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

inputs_path = ROOT / PACKET / "native9_inputs.py"
require(inputs_path.is_file() and not inputs_path.is_symlink()
        and git_blob(inputs_path.read_bytes()) == INPUTS_PIN, "Immutable collector input primitives differ")
loader = importlib.util.spec_from_file_location("native9_collector_inputs", inputs_path)
require(loader is not None and loader.loader is not None, "Collector primitives unavailable")
c = importlib.util.module_from_spec(loader)
loader.loader.exec_module(c)
t = c.t
spec_raw = c.regular_bytes(ROOT, PACKET + "/original239-spec.json")
require(git_blob(spec_raw) == SPEC_PIN, "Original239 collector specification differs")
SPEC = c.parse_json(spec_raw, "Original239 collector specification")
carrier_raw = c.regular_bytes(ROOT, PACKET + "/original247-spec.json")
require(git_blob(carrier_raw) == CARRIER_SPEC_PIN, "Original247 collector specification differs")
CARRIER = c.parse_json(carrier_raw, "Original247 collector specification")
fetch_path = ROOT / PACKET / "fetch_original247.py"
require(fetch_path.is_file() and not fetch_path.is_symlink()
        and git_blob(c.regular_bytes(ROOT, PACKET + "/fetch_original247.py")) == FETCH_PIN,
        "Exact original247 view validator differs")
fetch_loader = importlib.util.spec_from_file_location("native9_collector_retained247", fetch_path)
require(fetch_loader is not None and fetch_loader.loader is not None, "Original247 view validator unavailable")
f = importlib.util.module_from_spec(fetch_loader)
fetch_loader.loader.exec_module(f)
require(f.SPEC == CARRIER, "Original247 helper specification differs")
require(not OUTPUT.exists() and not OUTPUT.is_symlink(), "Evidence output already exists")
OUTPUT.mkdir()
FILES = {}
IDENTITIES = {}
MISSING = []
ERRORS = []
ORIGINAL_LINKED = False
ZIP_FALLBACK = None
FALLBACK_BYTES = 0
CURRENT247_ACQUISITIONS = None

def remaining():
    require(time.monotonic() < DEADLINE, "Collector290-second member-work deadline expired")

def record_small(name, value):
    global FALLBACK_BYTES
    c._relative(name)
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")
    FALLBACK_BYTES += len(raw)
    require(FALLBACK_BYTES <= 2 * 1024 * 1024, "Small failure/checkpoint record bound exceeded")
    path = OUTPUT.joinpath(*c._relative(name))
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.is_symlink(), "Small evidence record path is a symlink")
    path.write_bytes(raw)
    full = c.record(raw)
    FILES[name] = {"bytes": full["bytes"], "sha256": full["sha256"]}
    IDENTITIES[name] = full
    return full

def stream_identity(base, name):
    remaining()
    base = Path(base).resolve(strict=True)
    path = base
    for part in c._relative(name):
        path = path / part
        require(not path.is_symlink(), "Symlink in evidence source: " + name)
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode), "Special evidence source: " + name)
    h = hashlib.sha256()
    g = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
    count = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "Evidence source changed before open")
        with os.fdopen(fd, "rb", closefd=False) as source:
            while True:
                remaining()
                chunk = source.read(1024 * 1024)
                if not chunk:
                    break
                count += len(chunk)
                require(count <= before.st_size, "Evidence source grew while hashing")
                h.update(chunk)
                g.update(chunk)
        require(count == before.st_size
                and c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before),
                "Evidence source changed while hashing: " + name)
    finally:
        os.close(fd)
    return {"bytes": count, "sha256": h.hexdigest(), "computed_git_blob": g.hexdigest()}

def copy_exact(base, name, destination, expected=None):
    remaining()
    c._relative(destination)
    require(destination not in FILES, "Duplicate evidence destination: " + destination)
    original = Path(base).joinpath(*c._relative(name))
    if not original.exists():
        require(not original.is_symlink(), "Missing evidence source is a symlink")
        MISSING.append(destination)
        return False
    full = stream_identity(base, name)
    pin = {"bytes": full["bytes"], "sha256": full["sha256"]}
    require(expected is None or pin == expected, "Evidence source differs from original binding: " + name)
    path = OUTPUT.joinpath(*c._relative(destination))
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists() and not path.is_symlink(), "Evidence destination already exists")
    before = original.lstat()
    try:
        os.link(original, path, follow_symlinks=False)
        after = original.lstat()
        same = path.lstat()
        require((before.st_dev, before.st_ino, before.st_mode, before.st_size, before.st_mtime_ns)
                == (after.st_dev, after.st_ino, after.st_mode, after.st_size, after.st_mtime_ns)
                and (same.st_dev, same.st_ino) == (after.st_dev, after.st_ino),
                "Evidence source changed during owned hardlink")
    except OSError:
        require(not path.exists() and not path.is_symlink(), "Failed hardlink left an occupied path")
        shutil.copyfile(original, path, follow_symlinks=False)
        require(stream_identity(OUTPUT, destination) == full, "Copied evidence bytes differ")
    FILES[destination] = pin
    IDENTITIES[destination] = full
    return True

def early_original_zip_fallback():
    global ZIP_FALLBACK, CURRENT247_ACQUISITIONS
    receipt = TMP / (RUNTIME + "-original247-download.json")
    if receipt.exists():
        require(receipt.is_file() and not receipt.is_symlink(), "Current247 download receipt redirected")
        observed = c.parse_json(c.regular_bytes(TMP, receipt.name), "Current247 acquisition counter")
        require(observed["schema"] == "p196-original247-authenticated-download-v1"
                and observed["source_commit"] == os.environ["GITHUB_SHA"]
                and observed["original"] == CARRIER["original247"]
                and type(observed["current247_acquisitions"]) is int
                and observed["current247_acquisitions"] in (0, 1)
                and observed["archive_acquisitions"] == observed["current247_acquisitions"]
                and observed["original239_acquisitions"] == 0,
                "Current247 local acquisition counter differs")
        CURRENT247_ACQUISITIONS = observed["current247_acquisitions"]
    download = TMP / (RUNTIME + "-original247-download.json")
    archive = TMP / (RUNTIME + "-original247.zip")
    if not archive.exists():
        return
    require(not archive.is_symlink() and archive.is_file(), "Original ZIP path is not a regular file")
    if not download.exists() or download.is_symlink():
        return
    state = c.parse_json(c.regular_bytes(TMP, download.name), "Current authenticated download")
    if state.get("archive_hash_verified") is not True:
        return
    require(state["original"]["artifact"] == CARRIER["original247"]["artifact"]
            and state["original"]["source_commit"] == CARRIER["original247"]["source_commit"]
            and state["source_commit"] == os.environ["GITHUB_SHA"]
            and state["archive_acquisitions"] == state["current247_acquisitions"] == 1
            and state["original239_acquisitions"] == state["original423_provider_acquisitions"]
                == state["original423_git_blob_acquisitions"] == 0
            and state["archive"] == {
                "path": archive.name, "bytes": CARRIER["original247"]["artifact"]["bytes"],
                "sha256": CARRIER["original247"]["artifact"]["sha256"]},
            "The authenticated ZIP receipt does not name this exact original")
    saved = state["verified_zip_stat"]
    actual = archive.lstat()
    require(saved == {"dev": actual.st_dev, "ino": actual.st_ino, "mode": actual.st_mode,
                      "size": actual.st_size, "mtime_ns": actual.st_mtime_ns,
                      "ctime_ns": actual.st_ctime_ns},
            "The actual hashed ZIP object changed before fallback retention")
    name = "original247-verified-carrier.zip"
    output = OUTPUT / name
    # Both files are under RUNNER_TEMP: retain the same owned inode without another1.8GB read.
    os.link(archive, output, follow_symlinks=False)
    retained = output.lstat()
    require((retained.st_dev, retained.st_ino, retained.st_size, retained.st_mtime_ns)
            == (actual.st_dev, actual.st_ino, actual.st_size, actual.st_mtime_ns),
            "ZIP fallback is not the SAME verified owned object")
    FILES[name] = {"bytes": CARRIER["original247"]["artifact"]["bytes"], "sha256": CARRIER["original247"]["artifact"]["sha256"]}
    ZIP_FALLBACK = name
    record_small("original247-custody-checkpoint.json", {
        "schema": "p196-native9-original247-custody-checkpoint-v1",
        "status": "VERIFIED_ZIP_RETAINED_MEMBER_LINKING_PENDING",
        "original": CARRIER["original247"]["artifact"], "same_verified_owned_zip": True,
        "original_linked": False, "acceptance_claimed": False,
    })

def preserve_original():
    global ORIGINAL_LINKED, ZIP_FALLBACK
    directory = TMP / CARRIER["directory_name"]
    require(directory.is_dir() and not directory.is_symlink(), "Complete original247 directory unavailable")
    raw = c.regular_bytes(directory, "artifact-bindings.json", max_bytes=CARRIER["binding"]["bytes"])
    c.check_record(raw, CARRIER["binding"], "Full original247 binding")
    binding = c.parse_json(raw, "Full original247 binding")
    files = binding["files"]
    original = CARRIER["original247"]
    require(len(files) == CARRIER["expected_payloads"] == 22818
            and binding["schema"] == CARRIER["expected_binding_schema"]
            and binding["copied_files"] == len(files)
            and binding["source_commit"] == original["source_commit"]
            and str(binding["run_id"]) == str(original["run_id"])
            and str(binding["run_attempt"]) == str(original["run_attempt"])
            and binding["missing"] == CARRIER["expected_missing"]
            and binding["custody_errors"] == [],
            "Original247 binding identity or exact failed-current inventory differs")
    actual = set()
    for path in directory.rglob("*"):
        remaining()
        require(not path.is_symlink(), "Symlink in complete original247")
        if path.is_file():
            actual.add(path.relative_to(directory).as_posix())
        else:
            require(path.is_dir(), "Special original247 member")
    require(actual == set(files) | {"artifact-bindings.json"}, "Complete original247 inventory differs")
    retained = f.validate_retained_inputs(directory, binding, remaining)
    require(retained["original239"]["files"] == 22643
            and retained["original423"]["published_zip"] == CARRIER["original423_zip"],
            "Nested unchanged239/423 custody differs")
    prefix = CARRIER["output_prefix"]
    require(prefix == "original/original247/", "Original247 output prefix differs")
    for name, pin in sorted(files.items()):
        require(copy_exact(directory, name, prefix + name, pin), "An original247 member vanished")
    require(copy_exact(directory, "artifact-bindings.json", prefix + "artifact-bindings.json"),
            "Original247 binding vanished")
    ORIGINAL_LINKED = True
    record_small("original247-custody-checkpoint.json", {
        "schema": "p196-native9-original247-custody-checkpoint-v1",
        "status": "ALL22819_ORIGINAL_FILES_PRESERVED",
        "original": original["artifact"], "binding": c.record(raw),
        "original_linked": True, "original239_complete": True,
        "nested_original239_files": 22643, "original423_zip_retained_in_place": True,
        "acceptance_claimed": False,
    })
    if ZIP_FALLBACK is not None:
        (OUTPUT / ZIP_FALLBACK).unlink()
        FILES.pop(ZIP_FALLBACK)
        IDENTITIES.pop(ZIP_FALLBACK, None)
        ZIP_FALLBACK = None
    views = {
        "original247": prefix,
        "original239": prefix + CARRIER["original239_prefix"],
        "original423_published_zip": prefix + CARRIER["original423_zip_member"],
    }
    for key, value in binding["preserved_original_view_prefixes"].items():
        require(isinstance(value, str) and value.endswith("/"), "Historical view prefix is not a directory")
        c._relative(value.rstrip("/"))
        views["original247_" + key] = prefix + value
    return views

def preserve_current():
    manifest_raw = c.regular_bytes(ROOT, PACKET + "/candidate-inputs.json")
    manifest = c.parse_json(manifest_raw, "Current candidate for evidence enumeration")
    names = {
        PACKET + "/candidate-inputs.json", PACKET + "/restore_inputs.py", PACKET + "/Registry.json",
        t.APPLICATION_WORKFLOW, "lean/registry.json", "lean/registry.d/" + t.APPLICATION_PROJECT + ".json",
        ".github/workflows/verify.yml", "AGENTS.md",
    }
    names.update(PACKET + "/" + name for name in manifest["helper_blobs"])
    names.update(manifest["protected_source_pins"])
    names.update(manifest["protected_control_sha256"])
    names.update(manifest["protected_control_paths"])
    names.update(SPEC["fixed_files"])
    names.update(SPEC["owner_pins"])
    for module in [*t.PLANNED_RETAINED_MODULES_IF_ORIGINAL239_SUCCEEDS, *t.APPLICATION_MODULES]:
        names.add(c.source_path(module))
        names.update(c.build_paths(module))
    names.add("lean/.lake/kernel-replay-ok.json")
    names.update(row["path"] for row in t.APPLICATION_SOURCE_INPUTS)
    names.update(row["path"] for row in t.APPLICATION_IMPORTED_AUDIT_INPUTS)
    names.update(PACKET + "/authority/" + name for name in (
        "originalVerification.json", "originalDependencies.json", "originalBinding.json", "originalTrace.json"))
    for name in list(names):
        parent = Path(name).parent
        while parent != Path("."):
            instruction = (parent / "AGENTS.md").as_posix()
            if (ROOT / instruction).exists():
                names.add(instruction)
            parent = parent.parent
    for name in sorted(names):
        c._relative(name)
        copy_exact(ROOT, name, name)
    for suffix in (
        "-original247-download.json", "-original247-artifact-metadata.json",
        "-preparation.json", "-intake.json",
        "-verification.json", "-verification.log", "-full-imported-audits.json",
        "-after.json", "-acceptance.json", "-check-failure.json",
    ):
        name = RUNTIME + suffix
        path = TMP / name
        if path.exists():
            copy_exact(TMP, name, name)
        elif suffix not in ("-check-failure.json",):
            MISSING.append(name)
    # The exact published423 ZIP and its original metadata are retained once inside original247.
    work = TMP / (RUNTIME + "-full-imported-audits")
    if work.exists():
        require(work.is_dir() and not work.is_symlink(), "Imported work path is redirected")
        for path in sorted(work.iterdir()):
            require(path.is_file() and not path.is_symlink()
                    and path.name in {n for i in range(9) for n in ("Audit" + str(i) + ".lean", "Audit" + str(i) + ".log")},
                    "Unexpected imported audit work file")
            copy_exact(work, path.name, RUNTIME + "-full-imported-audits/" + path.name)

def export_current_raw_receipts():
    records = []
    total = 0
    for suffix in ("-verification.json", "-acceptance.json", "-full-imported-audits.json"):
        name = RUNTIME + suffix
        if name not in FILES:
            records.append({"member": name, "status": "UNAVAILABLE_ORIGINAL_FILE_NOT_PRESERVED",
                            "acceptance_inferred": False})
            continue
        pin = IDENTITIES[name]
        if pin["bytes"] > MAX_RAW_FILE or total + pin["bytes"] > MAX_RAW_TOTAL:
            records.append({"member": name, "status": "ARTIFACT_ONLY_EXPLICIT_RAW_BOUND",
                            "identity": pin, "single_limit": MAX_RAW_FILE,
                            "total_limit": MAX_RAW_TOTAL, "acceptance_inferred": False})
            continue
        raw = c.regular_bytes(OUTPUT, name, max_bytes=MAX_RAW_FILE)
        require(c.record(raw) == pin, "Raw current receipt changed after preservation")
        total += len(raw)
        parts = []
        for ordinal, offset in enumerate(range(0, len(raw), RAW_CHUNK)):
            remaining()
            block = raw[offset:offset + RAW_CHUNK]
            encoded = base64.b64encode(block).decode("ascii")
            envelope = {
                "schema": "P196_NATIVE9_CURRENT_RAW_RECEIPT_CHUNK_V1",
                "member": name, "whole": pin, "ordinal": ordinal, "offset": offset,
                "raw": c.record(block), "base64_ascii": c.record(encoded.encode("ascii")),
                "base64": encoded, "json_reserialized": False,
            }
            text = json.dumps(envelope, sort_keys=True)
            print(text, flush=True)
            parts.append({"ordinal": ordinal, "offset": offset, "raw": envelope["raw"],
                          "base64_ascii": envelope["base64_ascii"]})
        records.append({"member": name, "status": "LOSSLESS_RAW_BYTES_EXPORTED",
                        "identity": pin, "chunks": parts, "json_reserialized": False})
    record_small("native9-raw-receipt-export.json", {
        "schema": "p196-native9-bounded-current-raw-receipt-export-v1",
        "single_raw_limit": MAX_RAW_FILE, "total_raw_limit": MAX_RAW_TOTAL,
        "chunk_raw_bytes": RAW_CHUNK, "raw_bytes_exported": total,
        "original239_large_acceptance_exported": False,
        "records": records, "semantic_acceptance_claimed_by_exporter": False,
    })

def retain_small_failure_sources():
    # This bounded path deliberately does not reuse an expired member-work deadline.
    for suffix in ("-original247-download.json", "-original247-artifact-metadata.json",
                   "-preparation.json", "-check-failure.json"):
        name = RUNTIME + suffix
        if name in FILES:
            continue
        path = TMP / name
        if path.is_file() and not path.is_symlink() and path.stat().st_size <= 512 * 1024:
            raw = c.regular_bytes(TMP, name, max_bytes=512 * 1024)
            global FALLBACK_BYTES
            FALLBACK_BYTES += len(raw)
            require(FALLBACK_BYTES <= 2 * 1024 * 1024, "Combined small cleanup bound exceeded")
            destination = OUTPUT / name
            require(not destination.exists() and not destination.is_symlink(), "Failure receipt destination occupied")
            destination.write_bytes(raw)
            full = c.record(raw)
            FILES[name] = {"bytes": full["bytes"], "sha256": full["sha256"]}
            IDENTITIES[name] = full

def main():
    views = {}
    try:
        early_original_zip_fallback()
        preserve_current()
        views = preserve_original()
        export_current_raw_receipts()
    except BaseException as error:
        ERRORS.append({"type": type(error).__name__, "message": str(error),
                       "original_linked": ORIGINAL_LINKED, "verified_zip_retained": ZIP_FALLBACK is not None})
        try:
            retain_small_failure_sources()
            record_small("collection-failure.json", {
                "status": "FAILED_CLOSED_WITH_AVAILABLE_CUSTODY",
                "errors": ERRORS, "original_linked": ORIGINAL_LINKED,
                "verified_zip_retained": ZIP_FALLBACK, "acceptance_claimed": False})
        except BaseException as cleanup_error:
            ERRORS.append({"type": type(cleanup_error).__name__, "message": str(cleanup_error),
                           "phase": "BOUNDED_SMALL_RECORD_CLEANUP"})
    # The final inventory covers exactly what was actually preserved, including partial work.
    binding = {
        "schema": "p196-native9-complete-evidence-binding-v1",
        "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "files": dict(sorted(FILES.items())), "copied_files": len(FILES),
        "missing": sorted(set(MISSING)), "custody_errors": ERRORS,
        "preserved_original_view_prefixes": views,
        "original247_complete": ORIGINAL_LINKED, "original247_verified_zip_fallback": ZIP_FALLBACK,
        "original247_artifact": CARRIER["original247"]["artifact"],
        "original239_complete": ORIGINAL_LINKED, "original239_artifact": SPEC["artifact"],
        "original239_acquisitions": 0, "current247_acquisitions": CURRENT247_ACQUISITIONS,
        "current247_acquisition_upper_bound": 1,
        "original423_provider_acquisitions": 0, "original423_git_blob_acquisitions": 0,
        "parent_products": 441, "additional423_products": 7, "retained_products": 448,
        "fresh_products": 63, "final_products_if_native_succeeds": 511,
        "native_acceptance_claimed_by_collector": False,
        "raw_visibility_single_limit": MAX_RAW_FILE, "raw_visibility_total_limit": MAX_RAW_TOTAL,
    }
    raw = (json.dumps(binding, indent=2, sort_keys=True) + "\n").encode("utf-8")
    require(len(raw) <= 32 * 1024 * 1024, "Final complete evidence binding exceeds explicit bound")
    (OUTPUT / "artifact-bindings.json").write_bytes(raw)
    actual = {path.relative_to(OUTPUT).as_posix() for path in OUTPUT.rglob("*") if path.is_file()}
    require(all(not path.is_symlink() for path in OUTPUT.rglob("*"))
            and actual == set(FILES) | {"artifact-bindings.json"},
            "Final evidence output contains an unbound or missing file")
    print(json.dumps({"copied_files": len(FILES), "missing": sorted(set(MISSING)),
                      "custody_errors": ERRORS, "original247_complete": ORIGINAL_LINKED,
                      "original239_complete": ORIGINAL_LINKED,
                      "original239_acquisitions": 0, "current247_acquisitions": CURRENT247_ACQUISITIONS,
                      "verified_zip_fallback": ZIP_FALLBACK,
                      "binding": c.record(raw), "acceptance_claimed": False}, sort_keys=True))
    if ERRORS:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
