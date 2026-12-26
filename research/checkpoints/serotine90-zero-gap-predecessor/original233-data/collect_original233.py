#!/usr/bin/env python3
"""Verify and preserve original233 DATA; export exact raw records without proof execution."""
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import stat
import time

FETCH_BLOB = "2e2e84190175f92ba97ff55d337f56bace39df84"
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/original233-data"
RUNTIME = "serotine90-original233-data"
WORKFLOW = ".github/workflows/research-serotine90-original233-data.yml"
MAX_SECONDS = 290

def record(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "computed_git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def regular_path(directory, name, canonical_name):
    relative = canonical_name(name)
    current = directory
    require(current.is_dir() and not current.is_symlink(), "Unsafe donor root")
    for part in relative.parts:
        current = current / part
        require(not current.is_symlink(), "Symlink in member path: " + name)
    require(current.is_file() and stat.S_ISREG(current.stat().st_mode),
            "Missing regular member: " + name)
    return current

def file_record(path, remaining):
    require(path.is_file() and not path.is_symlink(), "Nonregular data file")
    initial = path.stat()
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(initial.st_size).encode() + b"\0")
    size = 0
    with path.open("rb") as stream:
        while True:
            remaining()
            chunk = stream.read(1024 * 1024)
            if not chunk:
                break
            size += len(chunk)
            require(size <= initial.st_size, "Data file grew while reading")
            sha.update(chunk)
            git.update(chunk)
    final = path.stat()
    require(size == initial.st_size == final.st_size
            and (initial.st_dev, initial.st_ino, initial.st_mtime_ns, initial.st_ctime_ns)
            == (final.st_dev, final.st_ino, final.st_mtime_ns, final.st_ctime_ns),
            "Data file changed during integrity verification")
    return {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}

def inventory(directory, remaining):
    require(directory.is_dir() and not directory.is_symlink(), "Original directory is absent")
    names = set()
    for path in directory.rglob("*"):
        remaining()
        require(not path.is_symlink(), "Symlink in original inventory")
        if path.is_file():
            require(stat.S_ISREG(path.stat().st_mode), "Special original file")
            names.add(path.relative_to(directory).as_posix())
        else:
            require(path.is_dir(), "Special original member")
    return names

def main():
    root = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    require(os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux"
            and str(root).startswith("/home/runner/work/")
            and str(tmp).startswith("/home/runner/work/"),
            "Only isolated Linux GitHub-hosted storage is allowed")
    packet = root / PACKET
    fetch_path = packet / "fetch_original233.py"
    require(record(fetch_path.read_bytes())["computed_git_blob"] == FETCH_BLOB,
            "Pinned authenticated downloader differs")
    module_spec = importlib.util.spec_from_file_location("original233_read_only_data_authority", fetch_path)
    require(module_spec is not None and module_spec.loader is not None, "Downloader import unavailable")
    authority = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(authority)
    spec = authority.SPEC
    require(spec["runtime"] == RUNTIME and spec["packet"] == PACKET
            and spec["workflow"] == WORKFLOW, "DATA route differs")
    original = spec["original"]
    directory = tmp / (RUNTIME + "-original233-donor")
    download_receipt = tmp / (RUNTIME + "-original233-download.json")
    metadata_path = tmp / (RUNTIME + "-original233-artifact-metadata.json")
    zip_path = tmp / (RUNTIME + "-original233.zip")
    out = tmp / (RUNTIME + "-evidence")
    require(not out.exists() and not out.is_symlink(), "DATA evidence destination already exists")
    out.mkdir()
    deadline = time.monotonic() + MAX_SECONDS
    copied, missing, custody_errors = {}, [], []
    verified_files = {}
    original_verified = False
    original_linked = False
    zip_retained = False
    cleanup_bytes = 0
    download = None
    failure = None
    state = {"schema": "p196-original233-data-receipt-v1", "status": "STARTED",
             "source_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
             "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "original": original,
             "archive_acquisitions_by_this_collector": 0,
             "lean_invocations": 0, "kernel_replays": 0, "source_axiom_audits": 0,
             "ledger_writes": 0, "accepted_keys_created": 0,
             "mathematical_acceptance_claim": False,
             "report_semantics": spec["evidence_scope"]["report_semantics"]}

    def remaining():
        require(time.monotonic() < deadline, "Original233 DATA collection deadline expired")

    stdout_bytes = 0
    def emit(value):
        nonlocal stdout_bytes
        line = json.dumps(value, sort_keys=True)
        encoded_bytes = len(line.encode("utf-8")) + 1
        require(encoded_bytes <= 70001, "DATA stdout line exceeds its bound")
        stdout_bytes += encoded_bytes
        require(stdout_bytes <= spec["stdout_max_total_bytes"],
                "DATA stdout exceeds its complete transport bound")
        print(line, flush=True)

    def write(name, raw):
        authority.canonical_name(name)
        destination = out.joinpath(*Path(name).parts)
        destination.parent.mkdir(parents=True, exist_ok=True)
        require(not destination.exists() and not destination.is_symlink(), "Duplicate evidence file: " + name)
        destination.write_bytes(raw)
        identity = record(raw)
        copied[name] = {"bytes": identity["bytes"], "sha256": identity["sha256"]}
        return identity

    def copy(source, name, identity=None, link_original=False, check_deadline=True):
        nonlocal cleanup_bytes
        if check_deadline:
            remaining()
            guard = remaining
        else:
            require(not link_original and identity is None,
                    "Deadline-independent cleanup is restricted to small current records")
            require(source.is_file() and not source.is_symlink(), "Missing cleanup source")
            cleanup_bytes += source.stat().st_size
            require(cleanup_bytes <= 2 * 1024 * 1024, "Current cleanup exceeds its total byte bound")
            guard = lambda: None
        authority.canonical_name(name)
        require(source.is_file() and not source.is_symlink(), "Missing copy source: " + name)
        destination = out.joinpath(*Path(name).parts)
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            require(destination.is_file() and not destination.is_symlink(), "Evidence path collision")
            if link_original:
                require(os.path.samefile(source, destination), "Original was duplicated or replaced")
                return
            raise RuntimeError("Duplicate copied evidence path")
        if identity is None:
            identity = file_record(source, guard)
        if link_original:
            os.link(source, destination)
            require(os.path.samefile(source, destination), "Original retention link differs")
        else:
            shutil.copyfile(source, destination)
            require(file_record(destination, guard) == identity, "Copied data bytes differ")
        copied[name] = {"bytes": identity["bytes"], "sha256": identity["sha256"]}

    def retain_verified_zip(download):
        nonlocal zip_retained
        name = "transport/original233.zip"
        destination = out / name
        if zip_retained:
            require(destination.is_file() and not destination.is_symlink()
                    and os.path.samefile(zip_path, destination), "Retained ZIP object changed")
            return
        require(isinstance(download, dict) and download["original"] == original
                and download["source_commit"] == os.environ["GITHUB_SHA"]
                and download["archive_acquisitions"] == 1,
                "Verified ZIP receipt belongs to another acquisition")
        archive = download["archive"]
        require(isinstance(archive, dict)
                and set(archive) == {"path", "bytes", "sha256", "fingerprint"}
                and archive["path"] == zip_path.name
                and archive["bytes"] == original["artifact"]["bytes"]
                and archive["sha256"] == original["artifact"]["sha256"],
                "Verified ZIP receipt identity differs")
        require(zip_path.is_file() and not zip_path.is_symlink(), "Verified ZIP is absent")
        initial = zip_path.stat()
        actual = {"device": initial.st_dev, "inode": initial.st_ino, "mode": initial.st_mode,
                  "size": initial.st_size, "mtime_ns": initial.st_mtime_ns,
                  "ctime_ns": initial.st_ctime_ns}
        require(stat.S_ISREG(initial.st_mode) and actual == archive["fingerprint"],
                "Owned ZIP changed after downloader byte authentication")
        require(not destination.exists() and not destination.is_symlink(),
                "ZIP fallback destination already exists")
        destination.parent.mkdir(parents=True, exist_ok=True)
        os.link(zip_path, destination)
        final = zip_path.stat()
        require(os.path.samefile(zip_path, destination)
                and (initial.st_dev, initial.st_ino, initial.st_mode, initial.st_size, initial.st_mtime_ns)
                == (final.st_dev, final.st_ino, final.st_mode, final.st_size, final.st_mtime_ns),
                "ZIP fallback is not the same authenticated local object")
        copied[name] = {"bytes": archive["bytes"], "sha256": archive["sha256"]}
        zip_retained = True
        state["verified_transport_fallback_retained"] = True
        early = {"schema": "p196-original233-data-retention-start-v1",
                 "status": "EXACT_ZIP_RETAINED_FULL_DATA_CHECKS_PENDING",
                 "original": original, "transport_path": name, "transport_identity": copied[name],
                 "same_downloader_authenticated_local_object": True,
                 "original_tree_link_complete": False, "mathematical_acceptance_claim": False}
        write("original233-retention-start.json", (json.dumps(early, indent=2) + "\n").encode("utf-8"))
        early_binding = {"schema": 1, "source_commit": os.environ["GITHUB_SHA"],
                         "run_id": os.environ["GITHUB_RUN_ID"],
                         "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "files": dict(copied),
                         "missing": [], "custody_errors": [],
                         "status": "INCOMPLETE_DATA_ONLY_ZIP_FALLBACK",
                         "original233": original, "original_view": None,
                         "mathematical_acceptance_claim": False}
        (out / "artifact-bindings.json").write_text(json.dumps(early_binding, indent=2) + "\n")

    def retain_verified_original():
        nonlocal original_linked, zip_retained
        require(original_verified, "Unverified original cannot receive complete-carrier status")
        for name, identity in sorted(verified_files.items()):
            copy(regular_path(directory, name, authority.canonical_name),
                 "original/original233/" + name, identity, link_original=True)
        original_linked = True
        if zip_retained:
            (out / "transport/original233.zip").unlink()
            del copied["transport/original233.zip"]
            zip_retained = False
        state["verified_transport_fallback_retained"] = zip_retained

    try:
        require(download_receipt.is_file() and not download_receipt.is_symlink(),
                "Authenticated download receipt is absent")
        require(download_receipt.stat().st_size <= 1024 * 1024, "Download receipt exceeds its bound")
        download = json.loads(download_receipt.read_text(), object_pairs_hook=authority.unique_object)
        retain_verified_zip(download)
        require(download["status"] == "EXACT_ORIGINAL233_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"
                and download["original"] == original
                and download["source_commit"] == os.environ["GITHUB_SHA"]
                and download["archive_acquisitions"] == 1
                and download["bound_payloads"] == spec["expected_bound_payloads"]
                and download["original_binding"] == spec["binding_pin"]
                and download["archive"]["bytes"] == original["artifact"]["bytes"]
                and download["archive"]["sha256"] == original["artifact"]["sha256"],
                "Original233 authenticated acquisition did not complete")
        binding_path = regular_path(directory, "artifact-bindings.json", authority.canonical_name)
        binding_raw = binding_path.read_bytes()
        require(record(binding_raw) == spec["binding_pin"], "Original233 binding identity differs")
        binding = json.loads(binding_raw.decode("utf-8"), object_pairs_hook=authority.unique_object)
        files = binding["files"]
        require(isinstance(files, dict) and len(files) == spec["expected_bound_payloads"]
                and binding["source_commit"] == original["source_commit"]
                and str(binding["run_id"]) == str(original["run_id"])
                and str(binding["run_attempt"]) == str(original["run_attempt"])
                and binding.get("missing") == spec["exact_missing"]
                and binding.get("custody_errors") == [],
                "Original233 bound metadata differs")
        require(inventory(directory, remaining) == set(files) | {"artifact-bindings.json"},
                "Original233 full inventory has missing or extra members")
        verified_files["artifact-bindings.json"] = record(binding_raw)
        for name, expected in sorted(files.items()):
            remaining()
            require(isinstance(expected, dict) and set(expected) == {"bytes", "sha256"},
                    "Unexpected original file identity shape")
            actual = file_record(regular_path(directory, name, authority.canonical_name), remaining)
            require({"bytes": actual["bytes"], "sha256": actual["sha256"]} == expected,
                    "Original233 member integrity differs: " + name)
            verified_files[name] = actual
        original_verified = True
        state["original_binding"] = spec["binding_pin"]
        state["verified_payloads"] = len(files)
        state["verified_original_files_including_binding"] = len(verified_files)
        for name, expected in spec["raw_receipt_pins"].items():
            require(verified_files[name] == expected, "Pinned original receipt differs: " + name)
        require(all(name in verified_files for name in spec["preserved_additional_receipts"]),
                "An additionally preserved original receipt is absent")
        state["additional_preserved_receipts"] = {
            name: verified_files[name] for name in spec["preserved_additional_receipts"]}
        for module, source_pin in spec["source_blobs"].items():
            name = "lean/" + module.replace(".", "/") + ".lean"
            require(verified_files[name]["computed_git_blob"] == source_pin,
                    "Original module source differs: " + module)
        for row in spec["saved_source_authorities"].values():
            if "path" in row:
                require(verified_files[row["path"]]["computed_git_blob"] == row["git_blob"],
                        "Original authority source differs: " + row["path"])
        selected = []
        for module in spec["selected_modules"]:
            source_path = spec["selected_source_paths"][module]
            product_paths = spec["selected_product_paths"][module]
            require(len(product_paths) == 7 and len(set(product_paths)) == 7,
                    "Selected product set is not exactly seven")
            require(all(name in verified_files and name not in spec["exact_missing"]
                        for name in product_paths), "Selected original product is absent")
            selected.append({"module": module, "source_path": source_path,
                             "source": verified_files[source_path],
                             "classification": spec["selected_classification"][module],
                             "products": {name: verified_files[name] for name in product_paths},
                             "official_replay_or_mathematical_acceptance_claim": False})
        require(len(selected) == 5 and sum(len(row["products"]) for row in selected) == 35,
                "Exactly five complete source/product sets are required")
        require(len(spec["missing_product_paths"]) == 56
                and all(name in binding["missing"] and name not in verified_files
                        for name in spec["missing_product_paths"]),
                "Original eight-module missing-product boundary differs")
        metadata = {"schema": "p196-original233-five-complete-product-sets-v1",
                    "original": original, "binding": spec["binding_pin"],
                    "selected_modules": selected, "product_count": 35,
                    "missing_product_paths": spec["missing_product_paths"],
                    "metadata_derived_from_authenticated_member_bytes": True,
                    "pending_keys_created": 0, "mathematical_acceptance_claim": False}
        metadata_identity = write("original233-five-product-sets.json",
                                  (json.dumps(metadata, indent=2) + "\n").encode("utf-8"))
        export_files, chunk_count, total_bytes = [], 0, 0
        stdout_chunks, stdout_raw_bytes = 0, 0
        stdout_members = set(spec["stdout_export_members"])
        require(len(spec["export_members"]) == 11
                and len(set(spec["export_members"])) == 11
                and set(spec["export_members"]) == set(spec["raw_receipt_pins"])
                and len(spec["stdout_export_members"]) == len(stdout_members) == 8
                and stdout_members < set(spec["export_members"])
                and spec["export_chunk_bytes"] == 49152,
                "Exact raw export and stdout member partitions differ")
        for file_ordinal, name in enumerate(spec["export_members"]):
            remaining()
            source = regular_path(directory, name, authority.canonical_name)
            pin = spec["raw_receipt_pins"][name]
            require(source.stat().st_size == pin["bytes"]
                    and pin["bytes"] <= spec["max_export_member_bytes"],
                    "Selected raw record size exceeds its exact bounded identity")
            raw = source.read_bytes()
            require(record(raw) == pin, "Selected raw record identity differs")
            on_stdout = name in stdout_members
            require(not on_stdout or len(raw) <= 1024 * 1024,
                    "Large original receipt is not eligible for stdout")
            chunks = []
            for ordinal, offset in enumerate(range(0, len(raw), spec["export_chunk_bytes"])):
                remaining()
                chunk = raw[offset:offset + spec["export_chunk_bytes"]]
                chunk_pin = record(chunk)
                encoded = base64.b64encode(chunk)
                require(base64.b64decode(encoded, validate=True) == chunk,
                        "Base64 transport roundtrip differs")
                name_out = "exports/file" + str(file_ordinal) + ".part" + str(ordinal).zfill(3) + ".base64.txt"
                transport_pin = write(name_out, encoded)
                chunks.append({"path": name_out, "ordinal": ordinal, "offset": offset,
                               "raw_identity": chunk_pin, "transport_identity": transport_pin})
                if on_stdout:
                    emit({
                        "schema": "p196-original233-selected-raw-base64-chunk-v1",
                        "original_source_commit": original["source_commit"],
                        "original_run_id": original["run_id"],
                        "original_artifact_id": original["artifact"]["id"],
                        "original_member": name, "original_identity": pin,
                        "file_ordinal": file_ordinal, "chunk_ordinal": ordinal,
                        "offset": offset, "chunk_identity": chunk_pin,
                        "transport_identity": transport_pin,
                        "encoding": "base64_text", "data": encoded.decode("ascii"),
                        "mathematical_acceptance_claim": False,
                    })
                    stdout_chunks += 1
                chunk_count += 1
            require(sum(row["raw_identity"]["bytes"] for row in chunks) == len(raw)
                    and all(row["offset"] == ordinal * spec["export_chunk_bytes"]
                            for ordinal, row in enumerate(chunks)),
                    "Raw reconstruction coverage differs")
            export_files.append({"original_member": name, **pin, "chunks": chunks,
                                 "complete_raw_retained_at": "original/original233/" + name,
                                 "full_raw_stdout": on_stdout})
            total_bytes += len(raw)
            if on_stdout:
                stdout_raw_bytes += len(raw)
        require(len(export_files) == 11
                and chunk_count == spec["expected_export_chunk_count"] == 800
                and total_bytes == spec["expected_export_total_bytes"] == 38956225
                and stdout_chunks == spec["expected_stdout_chunk_count"] == 24
                and stdout_raw_bytes == spec["expected_stdout_total_bytes"] == 875361,
                "Complete raw export or bounded stdout scope differs")
        export_index = {"schema": "p196-original233-selected-raw-export-index-v1",
                        "original": original, "files": export_files,
                        "chunk_count": chunk_count, "total_raw_bytes": total_bytes,
                        "stdout_members": spec["stdout_export_members"],
                        "stdout_chunk_count": stdout_chunks,
                        "stdout_total_raw_bytes": stdout_raw_bytes,
                        "large_receipts_retained_only_count": 3,
                        "large_receipt_stdout_readback_claim": False,
                        "json_reserialization": False,
                        "report_fields_assumed": [],
                        "new_compiler_error_or_active_module_inference": False,
                        "new_original_acquisitions_by_collector": 0,
                        "mathematical_acceptance_claim": False}
        export_identity = write("original233-raw-export-index.json",
                                (json.dumps(export_index, indent=2) + "\n").encode("utf-8"))
        retain_verified_original()
        state.update({"status": "ORIGINAL233_DATA_ONLY_VERIFIED_EXPORTED_AND_RETAINED",
                      "original_view": "original/original233/",
                      "original_carrier_files": len(verified_files),
                      "selected_modules": 5, "selected_products": 35,
                      "product_metadata": metadata_identity,
                      "raw_export_index": export_identity,
                      "raw_export_files": 11, "raw_export_chunks": 800,
                      "raw_export_bytes": total_bytes,
                      "full_stdout_raw_files": 8, "full_stdout_raw_chunks": stdout_chunks,
                      "full_stdout_raw_bytes": stdout_raw_bytes,
                      "large_receipts_complete_in_artifact_only": 3,
                      "large_receipt_stdout_readback_claim": False,
                      "archive_acquisitions_in_download_step": 1})
        emit({"status": "ORIGINAL233_DATA_PRODUCT_METADATA",
              "identity": metadata_identity, "metadata": metadata})
        emit({"schema": "p196-original233-raw-export-index-summary-v1",
              "status": "COMPLETE_RAW_DATA_RETAINED_STDOUT_SUBSET_EXPLICIT",
              "index_path": "original233-raw-export-index.json", "index_identity": export_identity,
              "files": [{"original_member": row["original_member"],
                         "bytes": row["bytes"], "sha256": row["sha256"],
                         "computed_git_blob": row["computed_git_blob"],
                         "chunk_count": len(row["chunks"]), "full_raw_stdout": row["full_raw_stdout"]}
                        for row in export_files],
              "complete_retained_files": 11, "complete_retained_chunks": 800,
              "complete_retained_raw_bytes": total_bytes,
              "full_stdout_files": 8, "full_stdout_chunks": stdout_chunks,
              "full_stdout_raw_bytes": stdout_raw_bytes,
              "large_receipt_stdout_readback_claim": False,
              "mathematical_acceptance_claim": False})
    except BaseException as error:
        failure = {"type": type(error).__name__, "message": str(error)}
        state["status"] = "FAILED_CLOSED_DATA_ONLY"
        state["failure"] = failure
        custody_errors.append(failure)
        if not original_linked:
            try:
                retain_verified_zip(download)
            except BaseException as transport_error:
                custody_errors.append({"type": type(transport_error).__name__,
                                       "message": str(transport_error), "stage": "retain_verified_transport"})
        state["verified_transport_fallback_retained"] = zip_retained
        state["complete_original_tree_retained"] = original_linked
    finally:
        for source, name in [
            (download_receipt, "run/original233-download.json"),
            (metadata_path, "run/original233-artifact-metadata.json"),
            (tmp / (RUNTIME + "-download.log"), "run/original233-download.log"),
        ]:
            if source.is_file() and not source.is_symlink():
                try:
                    copy(source, name, check_deadline=False)
                except BaseException as copy_error:
                    custody_errors.append({"type": type(copy_error).__name__, "message": str(copy_error),
                                           "stage": "copy_current_receipt", "path": name})
            else:
                missing.append(name)
        for name in ("fetch_original233.py", "collect_original233.py",
                     "original233-data-spec.json", "candidate-inputs.json", "workflow.yml"):
            try:
                copy(packet / name, PACKET + "/" + name, check_deadline=False)
            except BaseException as copy_error:
                custody_errors.append({"type": type(copy_error).__name__, "message": str(copy_error),
                                       "stage": "copy_current_control", "path": name})
        for name in ("AGENTS.md", WORKFLOW):
            try:
                copy(root / name, name, check_deadline=False)
            except BaseException as copy_error:
                custody_errors.append({"type": type(copy_error).__name__, "message": str(copy_error),
                                       "stage": "copy_current_control", "path": name})
        if custody_errors or missing:
            state["status"] = "FAILED_CLOSED_DATA_ONLY"
        state["custody_errors"] = custody_errors
        state["missing_current_evidence"] = sorted(set(missing))
        receipt_identity = write("original233-data-receipt.json",
                                 (json.dumps(state, indent=2) + "\n").encode("utf-8"))
        binding = {"schema": 1, "source_commit": os.environ["GITHUB_SHA"],
                   "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                   "files": copied, "missing": sorted(set(missing)), "custody_errors": custody_errors,
                   "original233": original, "original_view": "original/original233/" if original_linked else None,
                   "scope": "DATA only. One authenticated original233 archive and every nested original are retained as one complete unchanged tree, with authenticated ZIP fallback on incomplete collection. Eleven exact raw files and all800 lossless chunks are retained; stdout carries only eight small full files in24 chunks. The three large receipts remain complete in the artifact, with no stdout full-readback claim. Five already-existing complete product sets are described from member bytes; no new build, Lean, official replay, source audit, ledger change or mathematical acceptance.",
                   "mathematical_acceptance_claim": False}
        (out / "artifact-bindings.json").write_text(json.dumps(binding, indent=2) + "\n")
        emit({"status": state["status"], "copied_files": len(copied),
              "missing": binding["missing"], "custody_errors": custody_errors,
              "receipt": receipt_identity,
              "binding": record((out / "artifact-bindings.json").read_bytes()),
              "stdout_bytes_before_summary": stdout_bytes,
              "mathematical_acceptance_claim": False})
    require(state["status"] == "ORIGINAL233_DATA_ONLY_VERIFIED_EXPORTED_AND_RETAINED",
            "Original233 DATA collection did not complete")

if __name__ == "__main__":
    main()
