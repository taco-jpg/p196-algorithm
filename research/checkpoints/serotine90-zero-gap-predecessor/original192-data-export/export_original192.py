#!/usr/bin/env python3
"""Export selected raw DATA from one pinned original192 ZIP; never execute payloads."""
import binascii
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import unicodedata
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
ORIGINAL = {
    "run_id": 51879520723, "job_id": 160395364662, "run_attempt": 1,
    "source_commit": "584578508a163f051f00c79f41dcfe42854330e6",
    "artifact_id": 17885261653, "archive_bytes": 1397815498,
    "archive_sha256": "e3cee3e363e509c4325924b84df736d2893ed31dd9d4030fc7b78f797d83e00d",
}
RUNTIME = "p196-original192-data-export"
PREFIX = "serotine90-nine-fifteen-central-zero-residual-controls"
BINDING = "artifact-bindings.json"
SELECTED = (
    BINDING, "lean/.lake/kernel-replay-ok.json",
    PREFIX + "-verification.json", PREFIX + "-verification.log",
    PREFIX + "-intake.json", PREFIX + "-acceptance.json",
    PREFIX + "-full-imported-audits.json",
    PREFIX + "-compiled-prefix-intake.json", PREFIX + "-compiled-prefix-after.json",
    PREFIX + "-host-boundary.json",
)
CHUNK_BYTES = 8 * 1024 * 1024
IO_BYTES = 1024 * 1024
MAX_BINDING_BYTES = 64 * 1024 * 1024
MAX_SELECTED_MEMBER_BYTES = 256 * 1024 * 1024
MAX_SELECTED_TOTAL_BYTES = 512 * 1024 * 1024
MAX_ARCHIVE_MEMBER_BYTES = 2 * 1024 * 1024 * 1024
MAX_ARCHIVE_TOTAL_BYTES = 16 * 1024 * 1024 * 1024
MAX_ARCHIVE_MEMBERS = 100000
COLLECTOR_SOURCE = "4a4a6db316a567c6f2524a0f610c416c8f60e87d"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def identity_bytes(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "computed_git_blob": hashlib.sha1(
                b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def identity_stream(handle, expected_size):
    sha256 = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(expected_size).encode("ascii") + b"\0")
    count = 0
    while True:
        block = handle.read(IO_BYTES)
        if not block:
            break
        count += len(block)
        require(count <= expected_size, "Stream exceeds its pinned size")
        sha256.update(block)
        git.update(block)
    require(count == expected_size, "Stream is shorter than its pinned size")
    return {"bytes": count, "sha256": sha256.hexdigest(), "computed_git_blob": git.hexdigest()}


def stable_stat(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns, info.st_ctime_ns)


def safe_member_name(name, directory=False):
    require(isinstance(name, str) and 0 < len(name) <= 4096, "Invalid ZIP name length")
    require(name == unicodedata.normalize("NFC", name), "Noncanonical Unicode ZIP name")
    require("\\" not in name and ":" not in name
            and all(ord(c) >= 32 and ord(c) != 127 for c in name), "Unsafe ZIP spelling")
    require(not name.startswith("/"), "Absolute ZIP member")
    spelling = name[:-1] if directory else name
    require(bool(spelling) and not spelling.endswith("/"), "Invalid ZIP directory spelling")
    require(all(p not in ("", ".", "..") for p in spelling.split("/")),
            "ZIP traversal or empty component")
    require(PurePosixPath(spelling).as_posix() == spelling, "Noncanonical ZIP member path")
    return spelling


def inspect_inventory(archive):
    infos = archive.infolist()
    require(len(infos) <= MAX_ARCHIVE_MEMBERS, "ZIP member count exceeds policy")
    files, directories, seen = {}, set(), set()
    total_uncompressed = total_compressed = 0
    for info in infos:
        require(info.orig_filename == info.filename, "Truncated or NUL-containing ZIP name")
        directory = info.is_dir()
        name = safe_member_name(info.filename, directory)
        require(name not in seen, "Duplicate ZIP member: " + name)
        seen.add(name)
        require(not (info.flag_bits & 1), "Encrypted ZIP member: " + name)
        require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                "Unsupported ZIP compression: " + name)
        mode = (info.external_attr >> 16) & 0o170000
        require(mode in (0, stat.S_IFREG, stat.S_IFDIR), "Nonregular ZIP member: " + name)
        require(not (directory and mode == stat.S_IFREG)
                and not (not directory and mode == stat.S_IFDIR),
                "ZIP file/directory attribute disagreement: " + name)
        require(0 <= info.file_size <= MAX_ARCHIVE_MEMBER_BYTES
                and 0 <= info.compress_size <= ORIGINAL["archive_bytes"],
                "ZIP member size exceeds policy: " + name)
        total_uncompressed += info.file_size
        total_compressed += info.compress_size
        require(total_uncompressed <= MAX_ARCHIVE_TOTAL_BYTES, "ZIP expanded-size total exceeds policy")
        if directory:
            require(info.file_size == 0, "Nonempty ZIP directory")
            directories.add(name)
        else:
            files[name] = info
    require(total_compressed <= ORIGINAL["archive_bytes"], "ZIP compressed-size total is invalid")
    for name in seen:
        parts = name.split("/")
        for cut in range(1, len(parts)):
            require("/".join(parts[:cut]) not in files, "ZIP parent is a regular file")
    require(BINDING in files, "Original artifact binding is missing")
    return files, {"zip_members": len(infos), "regular_members": len(files),
                   "directory_members": len(directories),
                   "declared_uncompressed_bytes": total_uncompressed,
                   "declared_compressed_bytes": total_compressed,
                   "unselected_member_payloads_opened": 0}


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate key in original binding JSON")
        result[key] = value
    return result


def reject_json_number(text):
    raise RuntimeError("Noninteger number in original collector binding: " + text)


def read_binding(archive, files):
    info = files[BINDING]
    require(info.file_size <= MAX_BINDING_BYTES, "Original binding JSON exceeds policy")
    with archive.open(info, "r") as handle:
        raw = handle.read(MAX_BINDING_BYTES + 1)
        require(handle.read(1) == b"", "Binding exceeds its ZIP member")
    require(len(raw) == info.file_size, "Original binding size mismatch")
    require((binascii.crc32(raw) & 0xFFFFFFFF) == info.CRC, "Original binding CRC mismatch")
    binding = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_object,
                         parse_int=int, parse_float=reject_json_number,
                         parse_constant=reject_json_number)
    require(isinstance(binding, dict), "Original binding is not an object")
    require(binding.get("source_commit") == ORIGINAL["source_commit"]
            and str(binding.get("run_id")) == str(ORIGINAL["run_id"])
            and str(binding.get("run_attempt")) == str(ORIGINAL["run_attempt"]),
            "Original binding producer identity differs")
    records = binding.get("files")
    require(isinstance(records, dict), "Original binding file map is absent")
    require(set(files) == set(records) | {BINDING} and BINDING not in records,
            "ZIP regular-member inventory differs from the complete original binding")
    for name, record in records.items():
        safe_member_name(name)
        require(isinstance(record, dict) and type(record.get("bytes")) is int
                and record["bytes"] == files[name].file_size
                and isinstance(record.get("sha256"), str)
                and re.fullmatch(r"[0-9a-f]{64}", record["sha256"]),
                "Original member binding/size identity differs: " + name)
    require(isinstance(binding.get("missing"), list)
            and isinstance(binding.get("custody_errors"), list),
            "Original collector status fields are malformed")
    return raw, binding, records


def write_exact(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(not path.exists() and not path.is_symlink(), "Export output already exists")
    with path.open("xb") as handle:
        require(handle.write(raw) == len(raw), "Short raw-data write")
        handle.flush()
        os.fsync(handle.fileno())
    with path.open("rb") as handle:
        actual = identity_stream(handle, len(raw))
    require(actual == identity_bytes(raw), "Exported raw-data write/readback differs")
    return actual


def export_member(archive, info, ordinal, staging, original_record):
    size = info.file_size
    require(size <= MAX_SELECTED_MEMBER_BYTES, "Selected raw member exceeds policy")
    chunked = size > CHUNK_BYTES
    part_count = max(1, (size + CHUNK_BYTES - 1) // CHUNK_BYTES)
    sha256 = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(size).encode("ascii") + b"\0")
    crc, offset, parts = 0, 0, []
    with archive.open(info, "r") as handle:
        for number in range(part_count):
            wanted = min(CHUNK_BYTES, size - offset)
            raw = handle.read(wanted)
            require(len(raw) == wanted, "Short selected member: " + info.filename)
            relative = ("chunks/" + str(ordinal).zfill(2) + "/part-"
                        + str(number).zfill(5) + ".raw") if chunked else "raw/" + info.filename
            copied = write_exact(staging / relative, raw)
            parts.append({"path": "payload/" + relative, "offset": offset, **copied})
            offset += len(raw)
            sha256.update(raw)
            git.update(raw)
            crc = binascii.crc32(raw, crc)
        require(handle.read(1) == b"", "Selected member exceeds its ZIP size")
    original_identity = {"bytes": offset, "sha256": sha256.hexdigest(),
                         "computed_git_blob": git.hexdigest()}
    require(offset == size and (crc & 0xFFFFFFFF) == info.CRC,
            "Selected original CRC/size differs: " + info.filename)
    if original_record is not None:
        require(original_identity["bytes"] == original_record["bytes"]
                and original_identity["sha256"] == original_record["sha256"],
                "Selected original binding hash differs: " + info.filename)
    # Independently re-read the numbered outputs and verify their concatenation.
    joined_sha = hashlib.sha256()
    joined_git = hashlib.sha1(b"blob " + str(size).encode("ascii") + b"\0")
    joined_count = 0
    for part in parts:
        path = staging / part["path"][len("payload/"):]
        require(path.is_file() and not path.is_symlink(), "Invalid reconstruction part")
        with path.open("rb") as handle:
            actual = identity_stream(handle, part["bytes"])
        require(actual == {k: part[k] for k in ("bytes", "sha256", "computed_git_blob")},
                "Reconstruction part identity differs")
        require(part["offset"] == joined_count, "Reconstruction offset discontinuity")
        with path.open("rb") as handle:
            while True:
                block = handle.read(IO_BYTES)
                if not block:
                    break
                joined_count += len(block)
                joined_sha.update(block)
                joined_git.update(block)
    require({"bytes": joined_count, "sha256": joined_sha.hexdigest(),
             "computed_git_blob": joined_git.hexdigest()} == original_identity,
            "Lossless reconstruction differs from the original selected member")
    return {"original_member": info.filename, **original_identity,
            "zip_crc32": format(info.CRC, "08x"),
            "zip_compressed_bytes": info.compress_size,
            "original_binding_identity": original_record,
            "storage": "numbered_raw_chunks" if chunked else "raw_file", "parts": parts,
            "reconstruction": "Concatenate parts in the listed order without decoding or reserialization.",
            "reconstruction_verified": True}


def save_manifest(out, manifest):
    raw = (json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=True) + "\n").encode("utf-8")
    require(len(raw) <= CHUNK_BYTES, "Export provenance manifest exceeds its transport limit")
    identity = write_exact(out / "export-manifest.json", raw)
    print(json.dumps({
        "status": manifest["status"], "schema": manifest["schema"],
        "original_run_id": ORIGINAL["run_id"], "original_artifact_id": ORIGINAL["artifact_id"],
        "exported_selected_members": len(manifest.get("selected_members", [])),
        "missing_selected_members": manifest.get("missing_selected_members", []),
        "export_manifest": {"path": "export-manifest.json", **identity},
        "proof_or_acceptance_status_asserted": False,
    }, sort_keys=True))


def main():
    require(len(sys.argv) == 3, "Usage: export_original192.py ARCHIVE OUTPUT_DIRECTORY")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong exporter repository")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1",
            "A rerun must not issue another original artifact request")
    require(os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux", "Isolated hosted runner required")
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    work = tmp / RUNTIME
    require(work.is_dir() and not work.is_symlink(), "Exact isolated directory is absent")
    archive_path, out = Path(sys.argv[1]).absolute(), Path(sys.argv[2]).absolute()
    require(archive_path == work / "original.zip" and out == work / "selected-data",
            "Unexpected archive or DATA-only output path")
    require(not out.exists() and not out.is_symlink(), "Export destination is not fresh")
    out.mkdir()
    staging = work / "payload-staging"
    manifest = {
        "schema": "p196-original192-selected-raw-data-export-v1", "status": "STARTED",
        "original": ORIGINAL,
        "export_run": {
            "repository": REPOSITORY, "run_id": os.environ.get("GITHUB_RUN_ID"),
            "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
            "source_commit": os.environ.get("GITHUB_SHA"),
            "exporter_source": identity_bytes(Path(__file__).read_bytes()),
            "download_step_outcome": os.environ.get("ORIGINAL192_DOWNLOAD_OUTCOME"),
        },
        "selected_member_allowlist": list(SELECTED),
        "collector_source_used_to_confirm_paths": COLLECTOR_SOURCE,
        "raw_data_reserialized": False, "original_json_integer_bytes_preserved": True,
        "original_proof_or_acceptance_status_asserted": False,
        "binary_payloads_extracted": 0, "native_compiler_replay_invocations": 0,
        "selected_members": [],
        "policy": {
            "chunk_bytes": CHUNK_BYTES, "max_binding_bytes": MAX_BINDING_BYTES,
            "max_selected_member_bytes": MAX_SELECTED_MEMBER_BYTES,
            "max_selected_total_bytes": MAX_SELECTED_TOTAL_BYTES,
            "max_archive_members": MAX_ARCHIVE_MEMBERS,
            "max_archive_member_bytes": MAX_ARCHIVE_MEMBER_BYTES,
            "max_archive_total_declared_bytes": MAX_ARCHIVE_TOTAL_BYTES,
        },
    }
    exit_code = 1
    try:
        require(os.environ.get("ORIGINAL192_DOWNLOAD_OUTCOME") == "success",
                "The sole original ZIP download did not complete successfully")
        require(archive_path.is_file() and not archive_path.is_symlink(), "Original ZIP is absent")
        require(not staging.exists() and not staging.is_symlink(), "Staging directory is not fresh")
        staging.mkdir()
        with archive_path.open("rb") as archive_file:
            before = os.fstat(archive_file.fileno())
            require(before.st_size == ORIGINAL["archive_bytes"], "Pinned original ZIP size differs")
            archive_identity = identity_stream(archive_file, ORIGINAL["archive_bytes"])
            require(archive_identity["sha256"] == ORIGINAL["archive_sha256"],
                    "Pinned original ZIP SHA256 differs")
            manifest["authenticated_archive"] = archive_identity
            archive_file.seek(0)
            with zipfile.ZipFile(archive_file, "r") as archive:
                files, inventory = inspect_inventory(archive)
                manifest["inventory"] = inventory
                binding_raw, binding, records = read_binding(archive, files)
                manifest["original_binding"] = {
                    **identity_bytes(binding_raw), "source_commit": binding["source_commit"],
                    "run_id": binding["run_id"], "run_attempt": binding["run_attempt"],
                    "bound_file_count": len(records),
                    "original_missing_count": len(binding["missing"]),
                    "original_custody_error_count": len(binding["custody_errors"]),
                    "status_interpretation": "Original arrays remain in the raw binding; no acceptance inference.",
                }
                missing = [name for name in SELECTED if name not in files]
                manifest["missing_selected_members"] = missing
                total = sum(files[name].file_size for name in SELECTED if name in files)
                require(total <= MAX_SELECTED_TOTAL_BYTES, "Selected DATA total exceeds policy")
                require(all(name.endswith((".json", ".log")) for name in SELECTED),
                        "A non-DATA member entered the fixed allowlist")
                for ordinal, name in enumerate(SELECTED):
                    if name in files:
                        manifest["selected_members"].append(
                            export_member(archive, files[name], ordinal, staging,
                                          None if name == BINDING else records[name]))
                manifest["selected_raw_bytes"] = total
            require(stable_stat(os.fstat(archive_file.fileno())) == stable_stat(before),
                    "Original ZIP changed during export")
        require(not (out / "payload").exists(), "Final DATA directory already exists")
        staging.rename(out / "payload")
        manifest["status"] = "DATA_ONLY_EXPORT_COMPLETE" if not missing else "DATA_ONLY_EXPORT_INCOMPLETE"
        exit_code = 0 if not missing else 2
    except BaseException as error:
        manifest["status"] = "DATA_ONLY_EXPORT_FAILED_CLOSED"
        manifest["failure"] = {"type": type(error).__name__, "message": str(error)}
        # Unfinished staging is outside the uploaded selected-data directory.
        manifest["selected_members"] = []
        manifest["unpublished_staging_is_not_exported"] = True
    save_manifest(out, manifest)
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
