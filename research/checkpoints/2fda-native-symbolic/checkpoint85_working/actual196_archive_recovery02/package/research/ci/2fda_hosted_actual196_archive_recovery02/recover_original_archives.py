#!/usr/bin/env python3
"""Recover pinned original archive bytes without invoking proof tools."""
import base64
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

REPOSITORY = "taco-jpg/p196-algorithm"
ARTIFACTS = {"A6": 17788453198}
ZIP_HASHES = {
    "A6": "a7431d38d9f5f0aebbcb41a44ada8553a16804954890d4e4ab02ab96664376a1",
}
SAFE_HEADERS = (
    "retry-after", "x-ratelimit-remaining", "x-ratelimit-reset",
    "x-ratelimit-resource", "x-github-request-id",
)

class RecoveryError(Exception):
    def __init__(self, code, details=None):
        super().__init__(code)
        self.code = code
        self.details = details or {}

def need(condition, code, details=None):
    if not condition:
        raise RecoveryError(code, details)

def no_duplicate_keys(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "DUPLICATE_JSON_KEY")
        result[key] = value
    return result

def digest(data):
    return hashlib.sha256(data).hexdigest()

def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

def text_pin(data):
    return {"sha256": digest(data), "git_blob_sha1_computed": blob_id(data),
            "bytes": len(data), "mode": 0o444}

def stable_stat(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns,
            info.st_ctime_ns, stat.S_IMODE(info.st_mode), info.st_nlink)

def safe_parents(path):
    for parent in (path, *path.parents):
        need(not parent.is_symlink(), "SYMLINK_PATH_COMPONENT")

def make_dir(path, fresh=False):
    safe_parents(path)
    path.mkdir(parents=True, exist_ok=not fresh)
    need(path.is_dir() and not path.is_symlink(), "INVALID_DIRECTORY")

def write_json(path, value):
    make_dir(path.parent)
    data = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(0o444)
    need(stat.S_IMODE(path.stat().st_mode) == 0o444, "OUTPUT_MODE")
    return text_pin(data)

def load_manifest(path):
    safe_parents(path)
    data = path.read_bytes()
    need(digest(data) == os.environ["RECOVERY_MANIFEST_SHA256"], "MANIFEST_HASH")
    own = Path(__file__).read_bytes()
    need(digest(own) == os.environ["RECOVERY_SOURCE_SHA256"], "SOURCE_HASH")
    manifest = json.loads(data, object_pairs_hook=no_duplicate_keys)
    need(manifest["schema"] == "p196.actual196-original-A6-recovery02-manifest.v1",
         "MANIFEST_SCHEMA")
    need(manifest["repository"] == REPOSITORY, "REPOSITORY")
    need(manifest["counts"]["recovery_pairs"] == 69 and
         manifest["counts"]["existing_exporter_pairs"] == 6 and
         manifest["counts"]["original01_recovered_pairs_excluded"] == 62 and
         manifest["counts"]["known_trace_records"] == 60 and
         manifest["counts"]["optional_unpinned_trace_records"] == 9 and
         manifest["counts"]["authority_union_pairs"] == 137, "SCOPE")
    need(len(manifest["targets"]) == 69, "TARGET_COUNT")
    prior = manifest["original01_recovered_pairs_excluded_from_new_binary_decode"]
    existing = manifest["existing_exporter04_pairs_excluded_from_new_binary_decode"]
    excluded = {item["module"] for item in prior + existing}
    need(len(prior) == 62 and len(existing) == 6 and len(excluded) == 68,
         "EXCLUDED_PAIR_COUNTS")
    need(not ({item["module"] for item in manifest["targets"]} & excluded),
         "EXCLUDED_PAIR_SELECTED")
    need(sum(item["trace"] is not None for item in manifest["targets"]) == 60,
         "REQUIRED_TRACE_COUNT")
    need(sum(item["historical_authority_archive"] == "Gate12"
             for item in manifest["targets"]) == 68, "GATE12_AUTHORITY_COUNT")
    need({item["module"] for item in manifest["targets"]
          if item["historical_authority_archive"] == "A6"} ==
         {"P196.Direct196Overflow.ALatePrefixExclusion"}, "ALATE_AUTHORITY_SCOPE")
    need({name: item["artifact_id"] for name, item in manifest["archives"].items()}
         == ARTIFACTS, "ARTIFACT_IDS")
    need({name: item["zip_sha256"] for name, item in manifest["archives"].items()}
         == ZIP_HASHES, "ZIP_HASHES")
    need(len({item["module"] for item in manifest["targets"]}) == 69,
         "DUPLICATE_TARGET")
    for item in manifest["targets"]:
        need(item["artifact_id"] == ARTIFACTS[item["archive"]], "TARGET_ARTIFACT")
        need(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+", item["module"])
             is not None, "MODULE_NAME")
        for kind in ("source", "object"):
            expected = item[kind]
            need(re.fullmatch(r"[0-9a-f]{64}", expected["sha256"]) is not None,
                 "MEMBER_HASH")
            need(expected["bytes"] is None or
                 (type(expected["bytes"]) is int and expected["bytes"] > 0),
                 "MEMBER_SIZE")
        need(re.fullmatch(r"[0-9a-f]{40}", item["source"]["git_blob_sha1"])
             is not None, "SOURCE_GIT_ID")
        need(re.fullmatch(r"[0-9a-f]{64}", item["historical_replay_key"])
             is not None, "HISTORICAL_REPLAY_KEY")
        if item["trace"] is None:
            optional = item["optional_trace_observation"]
            need(isinstance(optional, dict) and optional["sha256"] is None and
                 optional["bytes"] is None and optional["git_blob_sha1"] is None,
                 "OPTIONAL_TRACE_AUTHORITY")
        else:
            trace = item["trace"]
            need(item["optional_trace_observation"] is None and
                 re.fullmatch(r"[0-9a-f]{64}", trace["sha256"]) is not None and
                 type(trace["bytes"]) is int and trace["bytes"] > 0,
                 "REQUIRED_TRACE_AUTHORITY")
    return manifest, text_pin(data), text_pin(own)

def clean(value, token, limit=384):
    value = str(value)
    if token:
        value = value.replace(token, "[redacted-token]")
    value = re.sub(r"https?://[^\s\"<>]+", "[redacted-url]", value)
    value = re.sub(r"(?i)(authorization|bearer)\s*[:=]?\s*\S+",
                   "[redacted-authorization]", value)
    value = re.sub(r"(?:github_pat_|gh[pousr]_)[A-Za-z0-9_]+",
                   "[redacted-token]", value)
    return "".join(ch if 32 <= ord(ch) < 127 else " " for ch in value)[:limit]

def http_diagnostic(error, label, token):
    message = ""
    try:
        body = error.read(4096)
        parsed = json.loads(body, object_pairs_hook=no_duplicate_keys)
        if isinstance(parsed, dict) and isinstance(parsed.get("message"), str):
            message = clean(parsed["message"], token)
    except Exception:
        message = ""
    headers = {}
    for name in SAFE_HEADERS:
        values = error.headers.get_all(name) or []
        if len(values) == 1:
            headers[name] = clean(values[0], token, 160)
        elif values:
            headers[name] = "[duplicate-header]"
    return {"operation": label, "http_status": error.code,
            "headers": headers, "message": message, "retry_performed": False}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None

def opener():
    return urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())

def request_api(path, token):
    return urllib.request.Request("https://api.github.com/repos/" + REPOSITORY + path,
        headers={"Accept": "application/vnd.github+json",
                 "Authorization": "Bearer " + token,
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-original-archive-data-recovery02"},
        method="GET")

def download_artifact(manifest, name, incoming, observations):
    limits = manifest["limits"]
    token = os.environ.get("GH_TOKEN", "")
    need(bool(token), "TOKEN_MISSING")
    artifact_id = ARTIFACTS[name]
    client = opener()
    metadata_request = request_api("/actions/artifacts/" + str(artifact_id), token)
    try:
        with client.open(metadata_request, timeout=60) as response:
            need(response.status == 200 and response.geturl() == metadata_request.full_url,
                 "METADATA_RESPONSE_IDENTITY")
            data = response.read(limits["maximum_metadata_bytes"] + 1)
    except urllib.error.HTTPError as error:
        diagnostic = http_diagnostic(error, "artifact_metadata:" + name, token)
        error.close()
        observations.append(diagnostic)
        raise RecoveryError("ARTIFACT_METADATA_HTTP", diagnostic) from None
    need(len(data) <= limits["maximum_metadata_bytes"], "METADATA_SIZE")
    metadata = json.loads(data, object_pairs_hook=no_duplicate_keys)
    need(metadata.get("id") == artifact_id and metadata.get("expired") is False,
         "ARTIFACT_METADATA")
    size = metadata.get("size_in_bytes")
    need(type(size) is int and 0 < size <= limits["maximum_archive_bytes"],
         "ARTIFACT_METADATA_SIZE")
    expected_endpoint = "https://api.github.com/repos/" + REPOSITORY + (
        "/actions/artifacts/" + str(artifact_id) + "/zip")
    need(metadata.get("archive_download_url") == expected_endpoint,
         "ARTIFACT_DOWNLOAD_ENDPOINT")
    need(shutil.disk_usage(incoming).free >= size + 64 * 1024**2,
         "DOWNLOAD_DISK_BUDGET")
    request = request_api("/actions/artifacts/" + str(artifact_id) + "/zip", token)
    location = None
    try:
        with client.open(request, timeout=60) as response:
            raise RecoveryError("EXPECTED_ORIGINAL_ARTIFACT_302")
    except urllib.error.HTTPError as error:
        try:
            if error.code != 302:
                diagnostic = http_diagnostic(error, "artifact_redirect:" + name, token)
                observations.append(diagnostic)
                raise RecoveryError("ARTIFACT_REDIRECT_HTTP", diagnostic) from None
            need(error.geturl() == expected_endpoint, "ARTIFACT_REDIRECT_ENDPOINT")
            locations = error.headers.get_all("Location") or []
            need(len(locations) == 1, "ARTIFACT_LOCATION_COUNT")
            location = locations[0]
        finally:
            error.close()
    need(isinstance(location, str) and len(location) <= 16384 and
         all(ord(ch) >= 32 and ord(ch) != 127 for ch in location),
         "ARTIFACT_LOCATION_TEXT")
    parsed = urllib.parse.urlsplit(location)
    host = (parsed.hostname or "").lower()
    need(parsed.scheme == "https" and parsed.username is None and
         parsed.password is None and parsed.port in (None, 443) and not parsed.fragment,
         "ARTIFACT_LOCATION_ORIGIN")
    need(any(host.endswith(suffix) and host != suffix[1:]
             for suffix in manifest["transport_policy"]["storage_host_suffixes"]),
         "ARTIFACT_STORAGE_HOST")
    storage_request = urllib.request.Request(
        location, headers={"User-Agent": "p196-original-archive-data-recovery02"},
        method="GET")
    need(not storage_request.has_header("Authorization"), "STORAGE_AUTHORIZATION")
    partial = incoming / (name + ".zip.partial")
    destination = incoming / (name + ".zip")
    need(not partial.exists() and not destination.exists(), "DOWNLOAD_FRESH_PATH")
    total = 0
    sha = hashlib.sha256()
    deadline = time.monotonic() + limits["download_elapsed_check_budget_seconds"]
    try:
        with opener().open(storage_request, timeout=60) as response:
            need(response.status == 200 and response.geturl() == location,
                 "STORAGE_RESPONSE_IDENTITY")
            lengths = response.headers.get_all("Content-Length") or []
            need(len(lengths) <= 1, "STORAGE_LENGTH_COUNT")
            if lengths:
                need(lengths[0].isdigit() and int(lengths[0]) <=
                     limits["maximum_archive_bytes"], "STORAGE_LENGTH")
            with partial.open("xb") as output:
                while True:
                    need(time.monotonic() <= deadline, "DOWNLOAD_ELAPSED_BUDGET")
                    chunk = response.read(65536)
                    need(time.monotonic() <= deadline, "DOWNLOAD_ELAPSED_BUDGET")
                    if not chunk:
                        break
                    total += len(chunk)
                    need(total <= limits["maximum_archive_bytes"], "ZIP_SIZE_LIMIT")
                    sha.update(chunk)
                    output.write(chunk)
                output.flush()
                os.fsync(output.fileno())
            if lengths:
                need(total == int(lengths[0]), "STORAGE_LENGTH_MISMATCH")
    except urllib.error.HTTPError as error:
        diagnostic = http_diagnostic(error, "artifact_storage:" + name, token)
        error.close()
        observations.append(diagnostic)
        raise RecoveryError("ARTIFACT_STORAGE_HTTP", diagnostic) from None
    need(total > 0 and sha.hexdigest() == ZIP_HASHES[name], "ORIGINAL_ZIP_SHA256")
    need(total == manifest["original_A6_inventory"]["observed_original_zip_bytes"],
         "ORIGINAL_ZIP_OBSERVED_SIZE")
    partial.chmod(0o444)
    need(not destination.exists(), "DOWNLOAD_DESTINATION_EXISTS")
    partial.rename(destination)
    info = destination.stat()
    need(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and
         stat.S_IMODE(info.st_mode) == 0o444, "ZIP_FILE_IDENTITY")
    run = metadata.get("workflow_run") or {}
    return {
        "archive": name, "artifact_id": artifact_id,
        "zip_sha256": sha.hexdigest(), "zip_bytes": total,
        "metadata_sha256": digest(data), "metadata_bytes": len(data),
        "metadata_size_in_bytes": size, "metadata_size_matches_zip": size == total,
        "observed_original_workflow_run_id": run.get("id"),
        "observed_original_workflow_head_sha": run.get("head_sha"),
        "historical_source_commit": manifest["archives"][name]["source_commit"],
        "archive_fingerprint_verified_before_extraction": True,
        "artifact_redirects_followed": 1, "authorization_forwarded_to_storage": False,
        "storage_redirects_followed": 0, "retries": 0,
        "signed_location_published": False, "file_identity": list(stable_stat(info)),
    }

def safe_failure(error):
    if isinstance(error, RecoveryError):
        return {"type": type(error).__name__, "code": error.code,
                "details": error.details}
    return {"type": type(error).__name__, "code": "UNEXPECTED_DATA_OPERATION_FAILURE",
            "details": {}, "raw_exception_or_traceback_published": False}

def download_all(manifest, incoming, report, manifest_pin, source_pin):
    make_dir(incoming, fresh=True)
    make_dir(report)
    receipt = {
        "schema": "p196.original-A6-recovery02-data-download-receipt.v1",
        "manifest": manifest_pin, "reader_source": source_pin,
        "original_artifacts_only": True, "results": [], "errors": [],
        "safe_http_diagnostics": [], "proof_invocations": 0,
        "accepted_rebuilds": 0, "admission_delta": 0,
    }
    for name in ("A6",):
        try:
            receipt["results"].append(download_artifact(
                manifest, name, incoming, receipt["safe_http_diagnostics"]))
        except Exception as error:
            receipt["errors"].append({"archive": name, **safe_failure(error)})
    receipt["status"] = "VERIFIED_ORIGINAL_ZIPS" if not receipt["errors"] else "FAILED"
    write_json(report / "download_receipt.json", receipt)
    return 0 if not receipt["errors"] else 1

def valid_member_name(name, limit):
    if not isinstance(name, str) or len(name.encode("utf-8")) > limit:
        return False
    if not name or name.startswith("/") or "\\" in name or ":" in name:
        return False
    if any(ord(ch) < 32 or ord(ch) == 127 for ch in name):
        return False
    parts = name[:-1].split("/") if name.endswith("/") else name.split("/")
    return bool(parts) and all(part not in ("", ".", "..") for part in parts)

def archive_inventory(archive, manifest, name, report):
    infos = archive.infolist()
    need(len(infos) <= manifest["limits"]["maximum_zip_members"], "ZIP_MEMBER_LIMIT")
    names = set()
    rows = []
    unsafe = []
    by_name = {}
    for info in infos:
        valid = (info.orig_filename == info.filename and
                 valid_member_name(info.filename,
                                   manifest["limits"]["maximum_member_name_bytes"]))
        duplicate = info.filename in names
        names.add(info.filename)
        mode = info.external_attr >> 16
        row = {
            "name": info.filename, "directory": info.is_dir(),
            "raw_bytes": info.file_size, "compressed_bytes": info.compress_size,
            "crc32": f"{info.CRC:08x}", "compression": info.compress_type,
            "encrypted": bool(info.flag_bits & 1), "unix_mode": mode,
            "header_offset": info.header_offset,
            "safe_relative_name": valid, "duplicate_name": duplicate,
        }
        rows.append(row)
        if not valid or duplicate:
            unsafe.append(info.filename)
        if not info.is_dir() and valid and not duplicate:
            by_name[info.filename] = info
    result = {
        "schema": "p196.original-archive-central-directory.v1",
        "archive": name, "artifact_id": ARTIFACTS[name],
        "verified_original_zip_sha256": ZIP_HASHES[name],
        "entry_count": len(infos), "unsafe_or_duplicate_names": unsafe,
        "members": rows, "any_archive_member_executed": False,
    }
    pin = write_json(report / ("inventory_" + name + ".json"), result)
    expected_inventory = manifest["original_A6_inventory"]["pin"]
    need(pin["sha256"] == expected_inventory["sha256"] and
         pin["bytes"] == expected_inventory["bytes"] and
         pin["git_blob_sha1_computed"] == expected_inventory["blob"],
         "ORIGINAL_CENTRAL_DIRECTORY_IDENTITY")
    need(not unsafe, "UNSAFE_OR_DUPLICATE_ZIP_NAMES",
         {"archive": name, "inventory": pin, "count": len(unsafe)})
    return by_name, pin

def locate_member(by_name, expected):
    canonical = expected["canonical_path"]
    suffix = expected["logical_suffix"]
    observed = expected["original_container_member"]
    need(canonical == observed["name"] and canonical in by_name,
         "OBSERVED_CANONICAL_MEMBER_MISSING", {"canonical_path": canonical})
    info = by_name[canonical]
    route = "EXACT_PREVIOUSLY_OBSERVED_ORIGINAL_MEMBER"
    need(info.file_size == observed["raw_bytes"] and
         info.compress_size == observed["compressed_bytes"] and
         f"{info.CRC:08x}" == observed["crc32"] and
         info.compress_type == observed["compression"] and
         info.header_offset == observed["header_offset"] and
         (info.external_attr >> 16) == observed["unix_mode"] and
         info.is_dir() == observed["directory"] and
         bool(info.flag_bits & 1) == observed["encrypted"],
         "ORIGINAL_MEMBER_INVENTORY_IDENTITY", {"logical_suffix": suffix})
    need(not info.is_dir() and not info.flag_bits & 1, "MEMBER_TYPE_OR_ENCRYPTION")
    kind = stat.S_IFMT(info.external_attr >> 16)
    need(kind in (0, stat.S_IFREG), "NONREGULAR_ZIP_MEMBER")
    need(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
         "UNSUPPORTED_ORIGINAL_COMPRESSION")
    if expected["bytes"] is not None:
        need(info.file_size == expected["bytes"], "HISTORICAL_MEMBER_SIZE")
    return info, route

def export_member(archive, info, route, expected, manifest, record_id,
                  archive_name, module, kind, report, temporary, budget):
    limit = manifest["limits"]
    need(0 < info.file_size <= limit["maximum_selected_member_bytes"],
         "SELECTED_MEMBER_SIZE_LIMIT")
    need(budget["raw_bytes"] + info.file_size <= limit["maximum_selected_raw_bytes"],
         "SELECTED_RAW_BUDGET")
    budget["raw_bytes"] += info.file_size
    compressed = temporary / (record_id.replace("/", "_") + ".zlib")
    raw_sha = hashlib.sha256()
    git_sha = hashlib.sha1(b"blob " + str(info.file_size).encode("ascii") + b"\0")
    compressed_sha = hashlib.sha256()
    compressor = zlib.compressobj(level=9)
    total = 0
    compressed_bytes = 0
    try:
        with archive.open(info, "r") as source, compressed.open("xb") as output:
            while True:
                data = source.read(65536)
                if not data:
                    break
                total += len(data)
                need(total <= info.file_size and total <=
                     limit["maximum_selected_member_bytes"], "RAW_MEMBER_OVERRUN")
                raw_sha.update(data)
                git_sha.update(data)
                packed = compressor.compress(data)
                output.write(packed)
                compressed_sha.update(packed)
                compressed_bytes += len(packed)
            packed = compressor.flush()
            output.write(packed)
            compressed_sha.update(packed)
            compressed_bytes += len(packed)
        need(total == info.file_size, "RAW_MEMBER_LENGTH")
        if expected["sha256"] is not None:
            need(raw_sha.hexdigest() == expected["sha256"], "HISTORICAL_MEMBER_SHA256")
        if expected["git_blob_sha1"] is not None:
            need(git_sha.hexdigest() == expected["git_blob_sha1"], "HISTORICAL_SOURCE_GIT_ID")
        if expected["bytes"] is not None:
            need(total == expected["bytes"], "HISTORICAL_MEMBER_LENGTH")
        parts = []
        slice_bytes = limit["compressed_slice_bytes"]
        number = math.ceil(compressed_bytes / slice_bytes)
        offset = 0
        with compressed.open("rb") as stream:
            for index in range(number):
                data = stream.read(slice_bytes)
                need(bool(data), "EMPTY_COMPRESSED_SLICE")
                value = {
                    "schema": "p196.original-member-zlib-slice.v1",
                    "record_id": record_id, "slice_index": index,
                    "slice_count": number, "compressed_offset": offset,
                    "compressed_slice_bytes": len(data),
                    "compressed_slice_sha256": digest(data),
                    "compressed_stream_sha256": compressed_sha.hexdigest(),
                    "raw_member_sha256": raw_sha.hexdigest(),
                    "encoding": "base64-of-zlib-stream-slice",
                    "data": base64.b64encode(data).decode("ascii"),
                }
                relative = "members/" + record_id + f"/part-{index:04d}.json"
                part_pin = write_json(report / relative, value)
                parts.append({"path": relative, **part_pin,
                              "compressed_offset": offset,
                              "compressed_slice_bytes": len(data),
                              "compressed_slice_sha256": digest(data)})
                offset += len(data)
            need(stream.read(1) == b"" and offset == compressed_bytes,
                 "COMPRESSED_STREAM_LENGTH")
        descriptor = {
            "schema": "p196.original-archive-recovered-member.v1",
            "record_id": record_id, "module": module, "kind": kind,
            "origin": {"archive": archive_name, "artifact_id": ARTIFACTS[archive_name],
                       "zip_sha256": ZIP_HASHES[archive_name], "member": info.filename,
                       "locator": route, "member_crc32": f"{info.CRC:08x}",
                       "original_compression": info.compress_type,
                       "original_compressed_bytes": info.compress_size},
            "historical_expected": expected,
            "observed_raw": {"sha256": raw_sha.hexdigest(), "bytes": total,
                             "git_blob_sha1_computed": git_sha.hexdigest()},
            "prior_individual_hash_was_bound": expected["sha256"] is not None,
            "all_available_historical_identities_match": True,
            "compressed_transport": {
                "algorithm": "zlib", "bytes": compressed_bytes,
                "sha256": compressed_sha.hexdigest(), "parts": parts,
                "original_compressed_stream_reuse_claimed": False,
            },
            "original_bytes_preserved": True, "raw_source_or_object_executed": False,
            "new_proof_or_admission": False,
        }
        descriptor_path = "members/" + record_id + "/descriptor.json"
        descriptor_pin = write_json(report / descriptor_path, descriptor)
        return {"path": descriptor_path, **descriptor_pin,
                "module": module, "kind": kind, "record_id": record_id,
                "observed_raw": descriptor["observed_raw"],
                "prior_individual_hash_was_bound": expected["sha256"] is not None,
                "original_member": info.filename, "part_count": len(parts)}
    finally:
        if compressed.exists():
            compressed.unlink()

def recover_archive(manifest, name, incoming, report, temporary, budget):
    path = incoming / (name + ".zip")
    safe_parents(path)
    need(path.is_file() and not path.is_symlink(), "ORIGINAL_ZIP_MISSING")
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    result = {"archive": name, "artifact_id": ARTIFACTS[name],
              "zip_sha256": ZIP_HASHES[name], "pairs": [], "records": [],
              "required_errors": [], "optional_trace_observations": []}
    with os.fdopen(descriptor, "rb") as handle:
        initial = os.fstat(handle.fileno())
        need(stat.S_ISREG(initial.st_mode) and initial.st_nlink == 1 and
             stat.S_IMODE(initial.st_mode) == 0o444, "ORIGINAL_ZIP_READONLY_IDENTITY")
        need(0 < initial.st_size <= manifest["limits"]["maximum_archive_bytes"],
             "ORIGINAL_ZIP_SIZE")
        need(initial.st_size ==
             manifest["original_A6_inventory"]["observed_original_zip_bytes"],
             "ORIGINAL_ZIP_OBSERVED_SIZE")
        sha = hashlib.sha256()
        hashed_bytes = 0
        while True:
            data = handle.read(65536)
            if not data:
                break
            hashed_bytes += len(data)
            need(hashed_bytes <= initial.st_size, "ZIP_CHANGED_DURING_HASH")
            sha.update(data)
        need(hashed_bytes == initial.st_size and sha.hexdigest() == ZIP_HASHES[name],
             "ORIGINAL_ZIP_SHA256")
        need(stable_stat(os.fstat(handle.fileno())) == stable_stat(initial),
             "ZIP_CHANGED_DURING_HASH")
        handle.seek(0)
        result["zip_bytes"] = initial.st_size
        result["zip_hash_checked_before_ZipFile"] = True
        with zipfile.ZipFile(handle, mode="r") as archive:
            by_name, inventory_pin = archive_inventory(archive, manifest, name, report)
            result["inventory"] = inventory_pin
            for position, item in enumerate(manifest["targets"]):
                if item["archive"] != name:
                    continue
                pair = {"module": item["module"],
                        "historical_replay_key": item["historical_replay_key"],
                        "historical_authority_archive": item["historical_authority_archive"],
                        "historical_evidence": item["historical_evidence"],
                        "original_source_ref": item["original_source_ref"],
                        "transport_archive": name,
                        "source": None, "object": None, "trace": None}
                for kind in ("source", "object", "trace"):
                    expected = item[kind]
                    if expected is None:
                        continue
                    try:
                        info, route = locate_member(by_name, expected)
                        record = export_member(
                            archive, info, route, expected, manifest,
                            f"{position:04d}/{kind}", name, item["module"], kind,
                            report, temporary, budget)
                        pair[kind] = record
                        result["records"].append(record)
                    except Exception as error:
                        result["required_errors"].append({
                            "module": item["module"], "kind": kind,
                            **safe_failure(error)})
                if item["trace"] is None:
                    expected = item["optional_trace_observation"]
                    try:
                        info, route = locate_member(by_name, expected)
                        record = export_member(
                            archive, info, route, expected, manifest,
                            f"{position:04d}/trace", name, item["module"], "trace",
                            report, temporary, budget)
                        pair["trace"] = record
                        result["records"].append(record)
                        result["optional_trace_observations"].append({
                            "module": item["module"], "status": "ORIGINAL_CONTAINER_ONLY",
                            "record": record,
                            "prior_individual_trace_hash_claimed": False})
                    except Exception as error:
                        result["optional_trace_observations"].append({
                            "module": item["module"], "status": "NOT_RECOVERED",
                            "prior_individual_trace_hash_claimed": False,
                            **safe_failure(error)})
                pair["source_object_recovered"] = (
                    pair["source"] is not None and pair["object"] is not None)
                pair["required_trace_recovered"] = (
                    item["trace"] is None or pair["trace"] is not None)
                pair["new_proof_or_admission"] = False
                result["pairs"].append(pair)
        need(stable_stat(os.fstat(handle.fileno())) == stable_stat(initial),
             "ZIP_CHANGED_DURING_RECOVERY")
        result["original_zip_identity_unchanged"] = True
    result["recovered_pairs"] = sum(pair["source_object_recovered"]
                                     for pair in result["pairs"])
    result["status"] = ("RECOVERED_ORIGINAL_DATA_NO_PROOF" if
                        not result["required_errors"] else "INCOMPLETE")
    return result

def recover_all(manifest, incoming, report, manifest_pin, source_pin):
    make_dir(report)
    make_dir(report / "members", fresh=True)
    budget = {"raw_bytes": 0}
    receipt = {
        "schema": "p196.original-A6-data-recovery02-receipt.v1",
        "manifest": manifest_pin, "reader_source": source_pin,
        "source_commit": os.environ.get("GITHUB_SHA"),
        "recovery_run_context": {
            "run_id": os.environ.get("GITHUB_RUN_ID"),
            "attempt": os.environ.get("GITHUB_RUN_ATTEMPT")},
        "archive_results": [], "archive_errors": [], "graph_pairs": 136,
        "authority_union_pairs": 137, "supplemental_ALate_pairs": 1,
        "targeted_missing_pairs": 69, "existing_exporter_pairs_not_redecoded": 6,
        "original01_pairs_not_redecoded": 62,
        "historical_authority_counts": {"Gate12": 68, "A6": 1},
        "original01_preserved": manifest["original01_preserved"],
        "original_inventory_selection": manifest["original_A6_inventory"],
        "historical_toolchain_authority": manifest["toolchain_authority"],
        "proof_invocations": 0, "Lean_invocations": 0, "replays": 0,
        "accepted_rebuilds": 0, "admission_delta": 0,
        "pending_new_mathematical_modules_executed": False,
    }
    with tempfile.TemporaryDirectory(prefix="p196-original-archive-recovery02-",
                                      dir=os.environ.get("RUNNER_TEMP")) as workspace:
        temporary = Path(workspace)
        for name in ("A6",):
            try:
                receipt["archive_results"].append(
                    recover_archive(manifest, name, incoming, report, temporary, budget))
            except Exception as error:
                receipt["archive_errors"].append({"archive": name, **safe_failure(error)})
    recovered = sum(item["recovered_pairs"] for item in receipt["archive_results"])
    errors = sum(len(item["required_errors"]) for item in receipt["archive_results"])
    records = [record for item in receipt["archive_results"] for record in item["records"]]
    receipt["recovered_source_object_pairs"] = recovered
    receipt["required_member_errors"] = errors
    receipt["attempted_selected_raw_bytes"] = budget["raw_bytes"]
    receipt["validated_exported_raw_bytes"] = sum(row["observed_raw"]["bytes"]
                                                for row in records)
    receipt["exported_records"] = len(records)
    complete = recovered == 69 and errors == 0 and not receipt["archive_errors"]
    receipt["status"] = ("RECOVERED_69_HISTORICAL_PAIRS_NO_NEW_PROOF"
                         if complete else "INCOMPLETE_DATA_RECOVERY")
    index = {
        "schema": "p196.original-archive-recovery02-member-index.v1",
        "status": receipt["status"], "manifest": manifest_pin,
        "archives": {name: {"artifact_id": ARTIFACTS[name],
                           "zip_sha256": ZIP_HASHES[name]} for name in ARTIFACTS},
        "records": records, "record_count": len(records),
        "recovered_source_object_pairs": recovered,
        "six_prior_exporter_pairs_excluded": True,
        "sixty_two_original01_pairs_excluded": True,
        "historical_authority_counts": {"Gate12": 68, "A6": 1},
        "sole_transport_archive": "A6",
        "historical_kernel_keys_replayed": False,
        "accepted_admission_claimed": False,
        "decoding_contract": [
            "Each part is a complete JSON document. Do not concatenate JSON texts.",
            "Read parts in index order, verify their JSON identities and base64-decode data.",
            "Verify each compressed slice hash, byte count and offset.",
            "Concatenate only decoded compressed slices; verify the zlib stream hash and length.",
            "Inflate to the descriptor's exact raw byte count and verify SHA256 and Git blob ID.",
            "Retain prior-individual-hash versus original-container-only trace qualifications."
        ],
    }
    receipt["member_index"] = write_json(report / "RECOVERY_INDEX.json", index)
    write_json(report / "recovery_receipt.json", receipt)
    return 0 if complete else 1

def main():
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    need(len(sys.argv) == 5, "ARGUMENTS")
    operation, manifest_path, incoming_path, report_path = sys.argv[1:]
    need(operation in ("download", "recover"), "OPERATION")
    attempt = os.environ.get("GITHUB_RUN_ATTEMPT")
    need(attempt in (None, "1"), "ORIGINAL_ATTEMPT_ONLY")
    manifest, manifest_pin, source_pin = load_manifest(Path(manifest_path))
    incoming = Path(incoming_path).absolute()
    report = Path(report_path).absolute()
    need(incoming != report and incoming not in report.parents and
         report not in incoming.parents, "INPUT_OUTPUT_SEPARATION")
    safe_parents(incoming)
    safe_parents(report)
    if operation == "download":
        return download_all(manifest, incoming, report, manifest_pin, source_pin)
    return recover_all(manifest, incoming, report, manifest_pin, source_pin)

if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print(json.dumps({"status": "FAILED_DATA_ONLY",
                          "safe_error": safe_failure(error),
                          "proof_invocations": 0}), file=sys.stderr)
        sys.exit(1)
