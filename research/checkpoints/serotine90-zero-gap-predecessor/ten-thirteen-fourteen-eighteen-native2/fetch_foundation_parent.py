#!/usr/bin/env python3
"""One original251 intake; retain its complete ZIP and select15 raw members.

This DATA-only stage neither installs products nor runs any proof process.
Unselected members remain in the unchanged authenticated original archive.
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
AUTHORITY_BLOB = "488fbe8c5ed4a1831020ec8e09a28f41da65ce63"
_path = _PACKET / "foundation_authority.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode() + b"\0" + _raw).hexdigest() == AUTHORITY_BLOB
_loader = importlib.util.spec_from_file_location("native2_selected_foundation_authority", _path)
assert _loader is not None and _loader.loader is not None
a = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(a)
c, t, SPEC = a.c, a.t, a.SPEC
require = c.require
CHUNK = 1024 * 1024


def write_receipt(path, payload):
    path = Path(path)
    pending = path.with_name(path.name + ".pending")
    require(not path.is_symlink() and not pending.is_symlink(), "Redirected receipt path")
    raw = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    require(len(raw) <= 4 * 1024 * 1024, "DATA receipt exceeds4MiB")
    with pending.open("wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    pending.replace(path)
    return c.record(raw)


def archive_identity(path, remaining=None):
    """Hash the complete owned archive with stable before/open/after checks."""
    path = Path(path)
    before = path.lstat()
    expected = SPEC["parent"]["artifact"]
    require(not stat.S_ISLNK(before.st_mode) and stat.S_ISREG(before.st_mode)
            and before.st_size == expected["bytes"], "Complete original251 ZIP is absent")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    total = 0
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "Archive changed before reading")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                if remaining is not None:
                    remaining()
                block = stream.read(CHUNK)
                if not block:
                    break
                total += len(block)
                require(total <= expected["bytes"], "Archive exceeds its exact pinned size")
                sha.update(block)
                git.update(block)
        require(total == expected["bytes"]
                and c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before),
                "Archive changed while hashing")
    finally:
        os.close(fd)
    require(sha.hexdigest() == expected["sha256"], "Complete original251 ZIP SHA256 differs")
    return {"bytes": total, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}


def _owned_file_write(root, name, raw):
    path = Path(root)
    parts = c._relative(name)
    for part in parts[:-1]:
        path = path / part
        if not path.exists():
            path.mkdir()
        require(path.is_dir() and not path.is_symlink(), "Selected output ancestor is redirected")
    path = path / parts[-1]
    require(not path.exists() and not path.is_symlink(), "Selected output already exists")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    finally:
        os.close(fd)
    require(c.regular_bytes(root, name, len(raw)) == raw, "Selected output readback differs")


def select_raw_members(archive, view, remaining):
    """Authenticate complete archive bytes/inventory; inflate only selected evidence."""
    parent = a.require_bound_parent_spec()
    archive = Path(archive)
    view = Path(view)
    require(not view.exists() and not view.is_symlink(), "Selected evidence view already exists")
    identity = archive_identity(archive, remaining)
    before = archive.lstat()
    selected = {}
    resolved = {}
    total_uncompressed = 0
    fd = os.open(archive, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "Archive changed before ZIP read")
        with os.fdopen(fd, "rb", closefd=False) as stream, zipfile.ZipFile(stream, "r") as z:
            infos = z.infolist()
            require(len(infos) <= parent["expected_total_files"] * 2,
                    "ZIP entry count exceeds exact bounded inventory")
            seen = set()
            members = {}
            directories = set()
            for info in infos:
                remaining()
                require(info.orig_filename == info.filename and "\0" not in info.filename
                        and "\\" not in info.filename and not info.flag_bits & 1,
                        "Ambiguous or encrypted ZIP member")
                name = info.filename[:-1] if info.is_dir() else info.filename
                c._relative(name)
                require(name not in seen, "Duplicate ZIP member")
                seen.add(name)
                mode = (info.external_attr >> 16) & 0o170000
                require(mode in (0, stat.S_IFDIR if info.is_dir() else stat.S_IFREG),
                        "Symlink or special ZIP member")
                if info.is_dir():
                    require(info.file_size == 0, "Directory member contains data")
                    directories.add(name)
                else:
                    require(info.file_size >= 0 and info.compress_size >= 0,
                            "Invalid ZIP member length")
                    members[name] = info
                    total_uncompressed += info.file_size
            # Preserve case-sensitive historical names; no aliases are synthesized.
            require(len(members) == parent["expected_total_files"], "Wrong complete ZIP file count")
            require(all(any(name.startswith(directory + "/") for name in members)
                        for directory in directories), "Unexpected empty ZIP directory")
            require(not set(members) & directories, "A ZIP path is both file and directory")
            for name in members:
                parts = name.split("/")
                require(all("/".join(parts[:i]) not in members for i in range(1, len(parts))),
                        "ZIP file/ancestor collision")
            def read_member(name, maximum):
                remaining()
                require(name in members and 0 <= members[name].file_size <= maximum <= a.MAX_RAW,
                        "Selected member missing or exceeds raw cap: " + name)
                with z.open(members[name], "r") as member:
                    raw = member.read(maximum + 1)
                require(len(raw) == members[name].file_size, "Selected ZIP size differs")
                return raw
            outer_raw = read_member("artifact-bindings.json", parent["binding"]["bytes"])
            old_name = SPEC["original239_prefix"] + "artifact-bindings.json"
            old_raw = read_member(old_name, SPEC["original239"]["binding"]["bytes"])
            outer, old = a.validate_bindings(outer_raw, old_raw)
            require(set(members) == set(outer["files"]) | {"artifact-bindings.json"},
                    "Whole ZIP inventory differs from the complete pinned parent binding")
            for name, pin in outer["files"].items():
                require(members[name].file_size == pin["bytes"],
                        "Whole ZIP declared member size differs from binding: " + name)
            resolved = a.selected_expected_records(outer, old)
            for row in SPEC["minimum_raw_members"]:
                remaining()
                name = row["capsule_path"]
                if name == "authority/carrier-binding.json":
                    raw = outer_raw
                elif name == "authority/original239-binding.json":
                    raw = old_raw
                else:
                    raw = read_member(row["carrier_member"], resolved[name]["bytes"])
                require(a._identity_pin(c.record(raw), name)
                        == a._identity_pin(resolved[name], name),
                        "Selected raw ZIP member does not match both bindings: " + name)
                a._check_known(raw, row["expected"], name)
                selected[name] = raw
            require(len(selected) == 15 and sum(map(len, selected.values())) <= a.MAX_TOTAL,
                    "Selected view exceeds exact file/byte bounds")
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(archive.lstat()) == c._stable(before), "Archive changed during selection")
    finally:
        os.close(fd)
    view.mkdir()
    for name, raw in selected.items():
        remaining()
        _owned_file_write(view, name, raw)
    return {
        "schema": "p196-native2-original251-selected-raw-view-v1",
        "status": "FIFTEEN_RAW_MEMBERS_AUTHENTICATED_NO_PRODUCT_ADMISSION",
        "actual_carrier": SPEC["parent"],
        "archive": identity, "archive_total_files": len(members),
        "archive_declared_uncompressed_bytes": total_uncompressed,
        "all_unselected_payloads_inflated_or_rehashed": False,
        "complete_archive_retained": True,
        "original239_binding": c.record(selected["authority/original239-binding.json"]),
        "carrier_binding": c.record(selected["authority/carrier-binding.json"]),
        "exact_original239_prefix": SPEC["original239_prefix"],
        "files": {name: c.record(raw) for name, raw in selected.items()},
        "source_member_map": {row["capsule_path"]: row["carrier_member"]
                              for row in SPEC["minimum_raw_members"]},
        "old_provider_acquisitions": 0, "current_parent_acquisitions": 1,
        "separate_capsule_acquisitions": 0, "source_overwrites": 0,
        "accepted_input_compilations": 0, "accepted_input_replays": 0,
        "ledger_entries_synthesized": 0, "acceptance_claimed": False,
    }


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


def _archive_response(token):
    """Use one archive endpoint; never forward GitHub credentials to object storage."""
    request = urllib.request.Request(
        SPEC["parent"]["artifact"]["archive_download_url"],
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-native2-original251-data-intake"})
    try:
        response = urllib.request.build_opener(_NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code != 302:
            raise RuntimeError("The single original251 archive request failed") from None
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
        # This independent opener has no GitHub Authorization header.
        return urllib.request.build_opener(_NoRedirect()).open(
            urllib.request.Request(location, headers={"User-Agent": "p196-native2-data-intake"}),
            timeout=60)
    except BaseException as error:
        raise RuntimeError("The single archive transfer failed: " + type(error).__name__) from None


def main():
    require(len(sys.argv) == 1, "This fixed intake accepts no alternate URL or provider arguments")
    parent = a.require_bound_parent_spec()
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    archive = tmp / SPEC["runtime"]["zip_name"]
    partial = archive.with_name(archive.name + ".partial")
    view = tmp / SPEC["runtime"]["view_name"]
    receipt_path = tmp / SPEC["runtime"]["download_receipt"]
    selection_path = tmp / SPEC["runtime"]["selection_receipt"]
    for path in (archive, partial, view, receipt_path, selection_path):
        require(not path.exists() and not path.is_symlink(), "Original intake path already exists")
    provider_raw = c.regular_bytes(_PACKET, "original251-provider.json")
    require(c.git_blob(provider_raw) == parent["provider_metadata_git_blob"],
            "Saved original251 provider metadata changed")
    provider = c.parse_json(provider_raw, "Saved original251 provider metadata")
    require(provider["total_count"] == 1 and len(provider["artifacts"]) == 1,
            "Saved provider artifact inventory differs")
    item = provider["artifacts"][0]
    require(item["id"] == parent["artifact"]["id"] and item["name"] == parent["artifact"]["name"]
            and item["size_in_bytes"] == parent["artifact"]["bytes"]
            and item["digest"] == "sha256:" + parent["artifact"]["sha256"]
            and item["workflow_run"]["id"] == parent["run_id"]
            and item["workflow_run"]["head_sha"] == parent["source_commit"],
            "Saved original251 provider record differs from bound input")
    summary_raw = c.regular_bytes(_PACKET, "original251-collector-summary.json")
    require(c.git_blob(summary_raw) == parent["collector_summary_git_blob"],
            "Saved original251 collector summary changed")
    summary = c.parse_json(summary_raw, "Original251 complete collector summary")
    require(summary["binding"] == parent["binding"]
            and summary["copied_files"] == parent["expected_payloads"]
            and summary["missing"] == parent["expected_missing"]
            and summary["custody_errors"] == []
            and summary["original247_complete"] is summary["original239_complete"] is True,
            "Saved original251 complete custody differs")
    started = time.monotonic()
    def remaining():
        require(time.monotonic() - started <= 300, "Original251 intake300-second limit exceeded")
    receipt = {
        "schema": "p196-native2-original251-download-v1", "status": "STARTED",
        "source_commit": os.environ["GITHUB_SHA"], "parent": parent,
        "saved_provider_metadata": c.record(provider_raw),
        "saved_collector_summary": c.record(summary_raw),
        "fresh_provider_metadata_request_count": 0, "archive_endpoint_request_count": 0,
        "archive_transfer_count": 0, "old_provider_acquisitions": 0,
        "current_parent_acquisitions": 0, "accepted_input_compilations": 0,
        "accepted_input_replays": 0, "acceptance_claimed": False,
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
                    require(total <= parent["artifact"]["bytes"], "Original archive exceeded exact byte pin")
                    target.write(block)
                    sha.update(block)
                    git.update(block)
                target.flush()
                os.fsync(target.fileno())
        finally:
            os.close(fd)
        require(total == parent["artifact"]["bytes"] and sha.hexdigest() == parent["artifact"]["sha256"],
                "Original251 archive size/SHA mismatch")
        partial.replace(archive)
        receipt.update({"status": "COMPLETE_ORIGINAL251_ZIP_AUTHENTICATED",
                        "archive": {"bytes": total, "sha256": sha.hexdigest(),
                                    "computed_git_blob": git.hexdigest()}})
        write_receipt(receipt_path, receipt)
        selected = select_raw_members(archive, view, remaining)
        receipt["selection"] = write_receipt(selection_path, selected)
        receipt["status"] = "COMPLETE_ARCHIVE_RETAINED_AND_FIFTEEN_RAW_MEMBERS_SELECTED"
        receipt["elapsed_seconds"] = time.monotonic() - started
        require(receipt["elapsed_seconds"] <= 300, "Original251 intake limit exceeded")
        write_receipt(receipt_path, receipt)
        print(json.dumps({"status": receipt["status"], "archive": receipt["archive"],
                          "selected_raw_files": 15, "selection": receipt["selection"],
                          "native_acceptance_claimed": False}, sort_keys=True))
    except BaseException as error:
        receipt["failed_at"] = receipt["status"]
        receipt["status"] = "FAILED_CLOSED_NO_ADMISSION"
        receipt["error"] = {"type": type(error).__name__, "message": str(error)}
        receipt["elapsed_seconds"] = time.monotonic() - started
        write_receipt(receipt_path, receipt)
        raise


if __name__ == "__main__":
    main()
