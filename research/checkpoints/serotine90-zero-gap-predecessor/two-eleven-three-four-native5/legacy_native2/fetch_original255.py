#!/usr/bin/env python3
"""One original255 acquisition; preserve its whole ZIP and read retained251 locally.

The original251 selector and Foundation authority are immutable imported readers.
No old provider endpoint, compiler, installation or proof process is invoked here.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
ORIGINAL251_READER_BLOB = "a8cf1efee2fabad79dce4d0be3c103df2d1b275d"
CARRIER_SPEC_BLOB = "b1f1263e587dc68597ef49c48da174d1b42deed4"
_path = _PACKET / "fetch_foundation_parent.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode() + b"\0" + _raw).hexdigest() == ORIGINAL251_READER_BLOB
_loader = importlib.util.spec_from_file_location("native2_immutable_original251_reader", _path)
assert _loader is not None and _loader.loader is not None
original251 = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(original251)
a, c, t, SPEC = original251.a, original251.c, original251.t, original251.SPEC
require = c.require
write_receipt = original251.write_receipt
CARRIER_RAW = c.regular_bytes(_PACKET, "original255-carrier-spec.json")
require(c.git_blob(CARRIER_RAW) == CARRIER_SPEC_BLOB, "Exact original255 carrier specification changed")
CARRIER = c.parse_json(CARRIER_RAW, "Original255 carrier specification")
CHUNK = 1024 * 1024


def require_carrier_spec():
    old = a.require_bound_parent_spec()
    p = CARRIER["parent"]
    require(CARRIER["schema"] == "p196-native2-original255-retained251-transport-v1"
            and CARRIER["repository"] == SPEC["repository"],
            "Current carrier schema/repository differs")
    require(p["source_commit"] == "4e3cffb6b62d92540a233c72f9448bc95f1d2385"
            and p["run_id"] == 51957155062 and p["job_id"] == 160641962551
            and p["run_attempt"] == 1, "Actual255 source/run identity differs")
    artifact = p["artifact"]
    require(artifact["id"] == 17915427425 and artifact["bytes"] == 1844315770
            and artifact["sha256"] == "c754aa0af821d5c1295fbba74c82dd461fee88f052a2b90b51b59909f80ff52e"
            and artifact["api_url"] == "https://api.github.com/repos/" + SPEC["repository"]
                + "/actions/artifacts/" + str(artifact["id"])
            and artifact["archive_download_url"] == artifact["api_url"] + "/zip",
            "Current carrier archive identity or sole endpoint differs")
    a._identity_pin(p["binding"], "Actual255 complete raw binding", full=True)
    require(p["expected_payloads"] == 51 and p["expected_total_files"] == 52
            and len(p["expected_missing"]) == len(set(p["expected_missing"])) == 28
            and p["custody_errors"] == [] and p["original251_complete_zip_retained"] is True,
            "Actual255 observed inventory/custody differs")
    for name in p["expected_missing"]:
        c._relative(name)
    retained = CARRIER["original251"]
    require(retained["selection_spec_git_blob"] == c.git_blob(a.SPEC_RAW)
            and retained["selector_git_blob"] == ORIGINAL251_READER_BLOB
            and retained["authority_git_blob"] == original251.AUTHORITY_BLOB
            and retained["artifact"] == old["artifact"]
            and retained["source_commit"] == old["source_commit"]
            and retained["run_id"] == old["run_id"] and retained["job_id"] == old["job_id"]
            and retained["run_attempt"] == old["run_attempt"]
            and retained["binding"] == old["binding"]
            and retained["member"] == "original/original251.zip"
            and retained["exact_original239_prefix"] == SPEC["original239_prefix"]
            and retained["provider_request_count"] == 0,
            "The exact retained251 authority chain changed")
    runtime = CARRIER["runtime"]
    require(runtime["retained251_zip_name"] == SPEC["runtime"]["zip_name"]
            and runtime["view_name"] == SPEC["runtime"]["view_name"]
            and runtime["selection_receipt"] == SPEC["runtime"]["selection_receipt"]
            and runtime["zip_name"] == t.APPLICATION_RUNTIME + "-original255.zip"
            and runtime["binding_name"] == t.APPLICATION_RUNTIME + "-original255-binding.json"
            and runtime["download_receipt"] == t.APPLICATION_RUNTIME + "-original255-download.json",
            "Owned carrier/runtime routes differ")
    require(CARRIER["scope"] == SPEC["scope"]
            and CARRIER["limits"] == {
                "download_wall_seconds": 300, "restore_wall_seconds": 300,
                "after_wall_seconds": 300, "collector_wall_seconds": 300,
                "single_selected_raw_bytes": a.MAX_RAW, "total_selected_raw_bytes": a.MAX_TOTAL,
                "chunk_bytes": CHUNK, "compiler_timeout_seconds": 30}
            and CARRIER["current_runtime"]["ready"] is False,
            "Current carrier scope, limits or source-only qualification changed")
    return p


def require_preacquisition_compiler(root, tmp):
    stem = t.APPLICATION_RUNTIME + "-compiler-before-acquisition"
    receipt_raw = c.regular_bytes(tmp, stem + ".json")
    observation = c.parse_json(receipt_raw, "Strict compiler observation before carrier intake")
    stdout_raw = c.regular_bytes(tmp, stem + ".stdout", 32 * 1024 * 1024)
    stderr_raw = c.regular_bytes(tmp, stem + ".stderr", 32 * 1024 * 1024)
    require(observation["schema"] == "p196-native2-compiler-observation-v1"
            and observation["status"] == "EXACT_COMPILER_VERSION_PASSED"
            and observation["source_commit"] == os.environ["GITHUB_SHA"]
            and observation["phase"] == "before-acquisition"
            and observation["command"] == ["lake", "env", "lean", "--version"]
            and observation["cwd"] == str(Path(root).resolve(strict=True) / "lean")
            and observation["timeout_seconds"] == 30 and observation["returncode"] == 0
            and observation["timed_out"] is False and observation["stderr_used_for_version"] is False
            and observation["expected_version"] == t.COMPILER_VERSION
            and observation["stdout"] == {"path": stem + ".stdout", "record": c.record(stdout_raw)}
            and observation["stderr"] == {"path": stem + ".stderr", "record": c.record(stderr_raw)}
            and observation["acceptance_claimed"] is False
            and stdout_raw.decode("utf-8", errors="strict").strip() == t.COMPILER_VERSION,
            "No exact successful compiler observation precedes this sole intake")
    return {"receipt": c.record(receipt_raw), "stdout": c.record(stdout_raw),
            "stderr": c.record(stderr_raw), "returncode": 0, "timeout_seconds": 30}


def carrier_archive_identity(path, remaining=None):
    """Hash the complete owned255 archive with stable before/open/after checks."""
    path = Path(path)
    before = path.lstat()
    expected = CARRIER["parent"]["artifact"]
    require(not stat.S_ISLNK(before.st_mode) and stat.S_ISREG(before.st_mode)
            and before.st_size == expected["bytes"], "Complete original255 ZIP is absent")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    total = 0
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "Carrier changed before reading")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                if remaining is not None:
                    remaining()
                block = stream.read(CHUNK)
                if not block:
                    break
                total += len(block)
                require(total <= expected["bytes"], "Carrier exceeds its exact pinned size")
                sha.update(block)
                git.update(block)
        require(total == expected["bytes"]
                and c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before),
                "Carrier changed while hashing")
    finally:
        os.close(fd)
    require(sha.hexdigest() == expected["sha256"], "Complete original255 ZIP SHA256 differs")
    return {"bytes": total, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}


def validate_outer_binding(raw):
    p = require_carrier_spec()
    a._check_known(raw, p["binding"], "Exact original255 raw binding")
    binding = c.parse_json(raw, "Original255 complete raw member binding")
    files = a._binding_file_records(binding, "Original255", p["expected_payloads"])
    require(binding["schema"] == p["binding_schema"]
            and binding["source_commit"] == p["source_commit"]
            and str(binding["run_id"]) == str(p["run_id"])
            and str(binding["run_attempt"]) == str(p["run_attempt"])
            and binding["copied_files"] == len(files) == 51
            and binding["missing"] == p["expected_missing"] and binding["custody_errors"] == []
            and binding["unverified_diagnostic_files"] == {}
            and binding["unverified_diagnostic_count"] == 0
            and binding["original251_complete_zip_retained"] is True
            and binding["all_nested_originals_retained_inside_unchanged_zip"] is True
            and binding["original251_artifact"] == SPEC["parent"]["artifact"]
            and binding["preserved_original_zip"] == CARRIER["original251"]["member"]
            and binding["selected_original239_view"] == "selected-foundation/"
            and binding["selected_evidence_source_prefix"] == SPEC["original239_prefix"]
            and binding["old_original_provider_acquisitions"] == 0
            and binding["current_parent_acquisitions"] == 1
            and binding["current_parent_acquisition_count_known"] is True
            and binding["current_parent_acquisition_upper_bound"] == 1
            and binding["separate_capsule_acquisitions"] == 0
            and binding["native_acceptance_claimed_by_collector"] is False
            and binding["raw_json_reserialized"] is False,
            "Original255 exact source/custody/accounting differs")
    require(all(name not in files for name in p["expected_missing"]),
            "Original255 contains a reported missing file")
    nested = files[CARRIER["original251"]["member"]]
    require(nested["bytes"] == SPEC["parent"]["artifact"]["bytes"]
            and nested["sha256"] == SPEC["parent"]["artifact"]["sha256"],
            "Retained complete251 ZIP differs from its independently pinned artifact")
    return binding


def retained_transport(archive, retained251, remaining=None, materialize=False):
    """Authenticate the whole255 inventory and the exact complete nested251 ZIP."""
    def check_time():
        if remaining is not None:
            remaining()
    parent = require_carrier_spec()
    archive, retained251 = Path(archive), Path(retained251)
    identity = carrier_archive_identity(archive, check_time)
    before = archive.lstat()
    fd = os.open(archive, os.O_RDONLY | os.O_NOFOLLOW)
    partial = retained251.with_name(retained251.name + ".partial")
    binding_raw = None
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "Carrier changed before ZIP inspection")
        with os.fdopen(fd, "rb", closefd=False) as stream, zipfile.ZipFile(stream, "r") as z:
            infos = z.infolist()
            require(len(infos) <= parent["expected_total_files"] * 2,
                    "Outer ZIP entry count exceeds bounded inventory")
            seen, directories, members = set(), set(), {}
            for info in infos:
                check_time()
                require(info.orig_filename == info.filename and "\0" not in info.filename
                        and "\\" not in info.filename and not info.flag_bits & 1,
                        "Ambiguous or encrypted outer ZIP member")
                name = info.filename[:-1] if info.is_dir() else info.filename
                c._relative(name)
                require(name not in seen, "Duplicate outer ZIP member")
                seen.add(name)
                mode = (info.external_attr >> 16) & 0o170000
                require(mode in (0, stat.S_IFDIR if info.is_dir() else stat.S_IFREG),
                        "Symlink or special outer ZIP member")
                if info.is_dir():
                    require(info.file_size == 0, "Outer directory has content")
                    directories.add(name)
                else:
                    require(info.file_size >= 0 and info.compress_size >= 0,
                            "Invalid outer ZIP member lengths")
                    members[name] = info
            require(len(members) == parent["expected_total_files"] == 52
                    and not set(members) & directories
                    and all(any(name.startswith(directory + "/") for name in members)
                            for directory in directories),
                    "Outer complete file/directory inventory differs")
            for name in members:
                parts = name.split("/")
                require(all("/".join(parts[:i]) not in members for i in range(1, len(parts))),
                        "Outer ZIP file/ancestor collision")
            require("artifact-bindings.json" in members
                    and members["artifact-bindings.json"].file_size == parent["binding"]["bytes"]
                    and parent["binding"]["bytes"] <= 4 * 1024 * 1024,
                    "Outer exact binding is absent or too large")
            with z.open(members["artifact-bindings.json"], "r") as member:
                binding_raw = member.read(parent["binding"]["bytes"] + 1)
            binding = validate_outer_binding(binding_raw)
            require(set(members) == set(binding["files"]) | {"artifact-bindings.json"},
                    "Outer complete ZIP inventory differs from pinned raw binding")
            for name, pin in binding["files"].items():
                require(members[name].file_size == pin["bytes"],
                        "Outer ZIP declared size differs from binding: " + name)
            nested_name = CARRIER["original251"]["member"]
            nested_pin = binding["files"][nested_name]
            if materialize:
                for path in (retained251, partial):
                    require(not path.exists() and not path.is_symlink(),
                            "Owned retained251 extraction path already exists")
                target_fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
                sha = hashlib.sha256()
                git = hashlib.sha1(b"blob " + str(nested_pin["bytes"]).encode("ascii") + b"\0")
                total = 0
                try:
                    with z.open(members[nested_name], "r") as member, os.fdopen(target_fd, "wb", closefd=False) as target:
                        while True:
                            check_time()
                            block = member.read(CHUNK)
                            if not block:
                                break
                            total += len(block)
                            require(total <= nested_pin["bytes"], "Retained251 extraction exceeds exact bound")
                            target.write(block)
                            sha.update(block)
                            git.update(block)
                        target.flush()
                        os.fsync(target.fileno())
                finally:
                    os.close(target_fd)
                nested_identity = {"bytes": total, "sha256": sha.hexdigest(),
                                   "computed_git_blob": git.hexdigest()}
                require(a._identity_pin(nested_identity, "Extracted251")
                        == a._identity_pin(nested_pin, "Bound251"),
                        "Complete retained251 bytes differ from exact outer binding")
                partial.replace(retained251)
            else:
                nested_identity = original251.archive_identity(retained251, check_time)
                require(a._identity_pin(nested_identity, "Live retained251")
                        == a._identity_pin(nested_pin, "Bound251"),
                        "Live complete251 view differs from the authenticated255 member")
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(archive.lstat()) == c._stable(before),
                "Outer archive changed during retained251 validation")
    finally:
        os.close(fd)
    tmp = archive.parent
    binding_name = CARRIER["runtime"]["binding_name"]
    if materialize:
        original251._owned_file_write(tmp, binding_name, binding_raw)
    else:
        require(c.regular_bytes(tmp, binding_name) == binding_raw,
                "Preserved raw255 binding differs from complete archive")
    return {"archive": identity, "binding": c.record(binding_raw),
            "archive_total_files": 52, "archive_payload_files": 51,
            "retained_original251_archive": nested_identity,
            "retained_original251_member": CARRIER["original251"]["member"],
            "all_outer_file_names_and_sizes_match_binding": True,
            "unselected_outer_members_individually_inflated_or_rehashed": False,
            "complete_outer_archive_retained": True,
            "original251_provider_acquisitions": 0, "old_original_provider_acquisitions": 0}


def select_foundation(archive, retained251, view, remaining):
    transport = retained_transport(archive, retained251, remaining, materialize=True)
    # Call only the immutable DATA selector; its old download/main entry point is never invoked.
    prior = original251.select_raw_members(retained251, view, remaining)
    require(prior["schema"] == "p196-native2-original251-selected-raw-view-v1"
            and prior["status"] == "FIFTEEN_RAW_MEMBERS_AUTHENTICATED_NO_PRODUCT_ADMISSION"
            and prior["actual_carrier"] == SPEC["parent"]
            and prior["archive"] == transport["retained_original251_archive"]
            and prior["archive_total_files"] == 22994
            and prior["complete_archive_retained"] is True,
            "Immutable251 selected-data result differs")
    # Historical selector counter literals are not current network observations.
    original_fields = ("archive", "archive_total_files", "archive_declared_uncompressed_bytes",
                       "all_unselected_payloads_inflated_or_rehashed", "complete_archive_retained",
                       "original239_binding", "carrier_binding", "exact_original239_prefix",
                       "files", "source_member_map")
    return {
        "schema": "p196-native2-original255-retained251-selected-view-v1",
        "status": "COMPLETE255_AND_RETAINED251_AUTHENTICATED_FIFTEEN_RAW_MEMBERS_SELECTED",
        "source_commit": os.environ["GITHUB_SHA"],
        "actual_carrier": CARRIER["parent"], "transport": transport,
        "original251_selection": {name: prior[name] for name in original_fields},
        "files": prior["files"], "source_member_map": prior["source_member_map"],
        "original251_provider_acquisitions": 0, "old_original_provider_acquisitions": 0,
        "current_parent_acquisitions": 1, "separate_capsule_acquisitions": 0,
        "accepted_input_compilations": 0, "accepted_input_replays": 0,
        "ledger_entries_synthesized": 0, "source_overwrites": 0, "acceptance_claimed": False,
    }


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


def _archive_response(token):
    """Only the255 endpoint is contacted; no credential follows its object-store redirect."""
    request = urllib.request.Request(
        CARRIER["parent"]["artifact"]["archive_download_url"],
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-native2-original255-data-intake"})
    try:
        response = urllib.request.build_opener(_NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code != 302:
            raise RuntimeError("The single original255 archive request failed") from None
        location = error.headers.get("Location")
        error.close()
    except BaseException as error:
        raise RuntimeError("The single archive endpoint failed: " + type(error).__name__) from None
    else:
        response.close()
        raise RuntimeError("Expected the original archive endpoint's single HTTPS redirect")
    require(isinstance(location, str), "Archive endpoint omitted its download location")
    parsed = urllib.parse.urlsplit(location)
    require(parsed.scheme == "https" and parsed.hostname is not None
            and parsed.username is None and parsed.password is None
            and parsed.fragment == "" and parsed.port in (None, 443)
            and (parsed.hostname.endswith(".blob.core.windows.net")
                 or parsed.hostname.endswith(".githubusercontent.com")
                 or parsed.hostname.endswith(".amazonaws.com")),
            "Archive redirect is not an allowed HTTPS object-storage host")
    try:
        return urllib.request.build_opener(_NoRedirect()).open(
            urllib.request.Request(location, headers={"User-Agent": "p196-native2-data-intake"}),
            timeout=60)
    except BaseException as error:
        raise RuntimeError("The single archive transfer failed: " + type(error).__name__) from None


def main():
    require(len(sys.argv) == 1, "This fixed intake accepts no alternate provider arguments")
    parent = require_carrier_spec()
    root = Path.cwd().resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    compiler_observation = require_preacquisition_compiler(root, tmp)
    runtime = CARRIER["runtime"]
    archive, retained251 = tmp / runtime["zip_name"], tmp / runtime["retained251_zip_name"]
    partial = archive.with_name(archive.name + ".partial")
    view = tmp / runtime["view_name"]
    receipt_path, selection_path = tmp / runtime["download_receipt"], tmp / runtime["selection_receipt"]
    for path in (archive, partial, retained251, retained251.with_name(retained251.name + ".partial"),
                 view, receipt_path, selection_path, tmp / runtime["binding_name"]):
        require(not path.exists() and not path.is_symlink(), "Owned255 intake path already exists")
    provider_raw = c.regular_bytes(_PACKET, "original255-provider.json")
    require(c.git_blob(provider_raw) == parent["provider_metadata_git_blob"],
            "Saved actual255 provider metadata changed")
    provider = c.parse_json(provider_raw, "Saved actual255 provider metadata")
    require(provider["total_count"] == 1 and len(provider["artifacts"]) == 1,
            "Saved actual255 artifact inventory differs")
    item = provider["artifacts"][0]
    require(item["id"] == parent["artifact"]["id"] and item["name"] == parent["artifact"]["name"]
            and item["size_in_bytes"] == parent["artifact"]["bytes"]
            and item["digest"] == "sha256:" + parent["artifact"]["sha256"]
            and item["workflow_run"]["id"] == parent["run_id"]
            and item["workflow_run"]["head_sha"] == parent["source_commit"],
            "Saved actual255 provider identity differs")
    summary_raw = c.regular_bytes(_PACKET, "original255-collector-summary.json")
    require(c.git_blob(summary_raw) == parent["collector_summary_git_blob"],
            "Saved actual255 collector summary changed")
    summary = c.parse_json(summary_raw, "Saved actual255 collector summary")
    require(summary["binding"] == parent["binding"] and summary["copied_files"] == 51
            and summary["missing"] == parent["expected_missing"]
            and summary["custody_errors"] == [] and summary["unverified_diagnostic_files"] == {}
            and summary["original251_complete_zip_retained"] is True
            and summary["current_parent_acquisition_count_known"] is True
            and summary["current_parent_acquisitions"] == 1 and summary["acceptance_claimed"] is False,
            "Actual255 saved complete custody differs")
    started = time.monotonic()
    def remaining():
        require(time.monotonic() - started <= 300, "Original255 intake300-second limit exceeded")
    receipt = {
        "schema": "p196-native2-original255-download-v1", "status": "STARTED",
        "source_commit": os.environ["GITHUB_SHA"], "parent": parent,
        "saved_provider_metadata": c.record(provider_raw), "saved_collector_summary": c.record(summary_raw),
        "compiler_before_acquisition": compiler_observation,
        "fresh_provider_metadata_request_count": 0, "archive_endpoint_request_count": 0,
        "archive_transfer_count": 0, "old_provider_acquisitions": 0,
        "original251_provider_acquisitions": 0, "current_parent_acquisitions": 0,
        "accepted_input_compilations": 0, "accepted_input_replays": 0, "acceptance_claimed": False,
    }
    write_receipt(receipt_path, receipt)
    try:
        token = os.environ.get("GH_TOKEN", "")
        require(token != "", "One authorized GitHub token is required")
        receipt["archive_endpoint_request_count"] = 1
        receipt["current_parent_acquisitions"] = 1
        write_receipt(receipt_path, receipt)
        response = _archive_response(token)
        receipt["archive_transfer_count"] = 1
        write_receipt(receipt_path, receipt)
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        total = 0
        sha = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(parent["artifact"]["bytes"]).encode("ascii") + b"\0")
        try:
            with response, os.fdopen(fd, "wb", closefd=False) as target:
                while True:
                    remaining()
                    block = response.read(CHUNK)
                    if not block:
                        break
                    total += len(block)
                    require(total <= parent["artifact"]["bytes"], "Outer archive exceeds its exact size")
                    target.write(block)
                    sha.update(block)
                    git.update(block)
                target.flush()
                os.fsync(target.fileno())
        finally:
            os.close(fd)
        require(total == parent["artifact"]["bytes"] and sha.hexdigest() == parent["artifact"]["sha256"],
                "Complete original255 ZIP size/SHA differs")
        partial.replace(archive)
        receipt.update({"status": "COMPLETE_ORIGINAL255_ZIP_AUTHENTICATED",
                        "archive": {"bytes": total, "sha256": sha.hexdigest(),
                                    "computed_git_blob": git.hexdigest()}})
        write_receipt(receipt_path, receipt)
        selected = select_foundation(archive, retained251, view, remaining)
        receipt["selection"] = write_receipt(selection_path, selected)
        receipt["transport"] = selected["transport"]
        receipt["status"] = "COMPLETE255_RETAINED251_AND_FIFTEEN_RAW_MEMBERS_AUTHENTICATED"
        receipt["elapsed_seconds"] = time.monotonic() - started
        require(receipt["elapsed_seconds"] <= 300, "Original255 intake limit exceeded")
        write_receipt(receipt_path, receipt)
        print(json.dumps({"status": receipt["status"], "archive": receipt["archive"],
                          "retained_original251": selected["transport"]["retained_original251_archive"],
                          "receipt": c.record((receipt_path).read_bytes()),
                          "selection": receipt["selection"],
                          "current_parent_acquisitions": 1, "original251_provider_acquisitions": 0,
                          "acceptance_claimed": False}, sort_keys=True))
    except BaseException as error:
        receipt.update({"status": "FAILED_CLOSED", "elapsed_seconds": time.monotonic() - started,
                        "error": {"type": type(error).__name__, "message": str(error)},
                        "complete_outer_archive_present": archive.is_file() and not archive.is_symlink(),
                        "partial_outer_archive_present": partial.is_file() and not partial.is_symlink(),
                        "acceptance_claimed": False})
        write_receipt(receipt_path, receipt)
        raise


if __name__ == "__main__":
    main()
