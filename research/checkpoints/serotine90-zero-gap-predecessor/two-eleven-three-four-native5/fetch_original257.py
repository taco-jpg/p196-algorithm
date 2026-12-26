#!/usr/bin/env python3
"""One actual263 acquisition, complete raw custody and local retained257/255/251/239 views.
This DATA stage never installs products, invokes a historical main, or runs Lean.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
AUTHORITY_BLOB = "388f4fc17b15e0dd8d6a5cbf604e4f13a386039d"
_path = _PACKET / "original257_authority.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode() + b"\0" + _raw).hexdigest() == AUTHORITY_BLOB
_loader = importlib.util.spec_from_file_location("native5_current_original257_authority", _path)
assert _loader is not None and _loader.loader is not None
a = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(a)
c, t, SPEC, require = a.c, a.t, a.SPEC, a.require
CARRIER = a.CARRIER263
write_receipt = a.old_f.write_receipt
CHUNK = 1024 * 1024

def require_preacquisition_compiler(root, tmp):
    stem = t.APPLICATION_RUNTIME + "-compiler-before-acquisition"
    receipt_raw = c.regular_bytes(tmp, stem + ".json")
    observation = c.parse_json(receipt_raw, "Strict compiler observation before carrier intake")
    stdout_raw = c.regular_bytes(tmp, stem + ".stdout", 32 * 1024 * 1024)
    stderr_raw = c.regular_bytes(tmp, stem + ".stderr", 32 * 1024 * 1024)
    require(observation["schema"] == "p196-native5-compiler-observation-v1"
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


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


def _archive_response(token):
    """Only the263 endpoint is contacted; no credential follows its object-store redirect."""
    request = urllib.request.Request(
        CARRIER["parent"]["artifact"]["archive_download_url"],
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-native5-original263-data-intake"})
    try:
        response = urllib.request.build_opener(_NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code != 302:
            raise RuntimeError("The single original263 archive request failed") from None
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
            urllib.request.Request(location, headers={"User-Agent": "p196-native5-data-intake"}),
            timeout=60)
    except BaseException as error:
        raise RuntimeError("The single archive transfer failed: " + type(error).__name__) from None


def saved_provider_records():
    parent = a.require_spec()
    provider_raw = c.regular_bytes(_PACKET, "original257-provider.json")
    require(c.git_blob(provider_raw) == parent["provider_metadata_git_blob"], "Saved actual257 provider changed")
    item = c.parse_json(provider_raw, "Saved exact actual257 artifact")
    require(item["id"] == parent["artifact"]["id"] and item["name"] == parent["artifact"]["name"]
            and item["size_in_bytes"] == parent["artifact"]["bytes"]
            and item["digest"] == "sha256:" + parent["artifact"]["sha256"]
            and item["workflow_run"]["id"] == parent["run_id"]
            and item["workflow_run"]["head_sha"] == parent["source_commit"],
            "Saved actual257 provider identity differs")
    summary_raw = c.regular_bytes(_PACKET, "original257-collector-summary.json")
    require(c.git_blob(summary_raw) == parent["collector_summary_git_blob"], "Saved257 collector changed")
    summary = c.parse_json(summary_raw, "Saved actual257 collector summary")
    require(summary["binding"] == parent["binding"] and summary["copied_files"] == 97
            and summary["missing"] == summary["custody_errors"] == []
            and summary["unverified_diagnostic_files"] == {}
            and summary["original255_complete_zip_retained"] is True
            and summary["current_parent_acquisition_count_known"] is True
            and summary["current_parent_acquisitions"] == 1 and summary["acceptance_claimed"] is False,
            "Saved257 complete custody differs")
    return {"provider": c.record(provider_raw), "collector": c.record(summary_raw)}



def saved_current_provider_records():
    parent = a.require_current_carrier()
    provider_raw = c.regular_bytes(_PACKET, "original263-provider.json")
    require(c.git_blob(provider_raw) == parent["provider_metadata_git_blob"],
            "Saved actual263 provider metadata changed")
    observation = c.parse_json(provider_raw, "Saved exact actual263 provider metadata")
    run, job = observation["run"], observation["job"]
    artifacts = observation["artifacts"]
    require(observation["schema"] == "p196-native5-original263-provider-v1"
            and run["id"] == parent["run_id"] and run["head_sha"] == parent["source_commit"]
            and run["run_attempt"] == 1 and run["status"] == "completed"
            and run["conclusion"] == "failure" and job["id"] == parent["job_id"]
            and job["run_id"] == parent["run_id"] and job["head_sha"] == parent["source_commit"]
            and job["conclusion"] == "failure"
            and artifacts["total_count"] == len(artifacts["artifacts"]) == 1
            and observation["original_log"]["requests"] == 1
            and observation["original_log"]["git_blob"] == parent["original_log_git_blob"]
            and observation["artifact_requests"] == 0,
            "Saved actual263 failure/source identity differs")
    item = artifacts["artifacts"][0]
    require(item["id"] == parent["artifact"]["id"] and item["name"] == parent["artifact"]["name"]
            and item["size_in_bytes"] == parent["artifact"]["bytes"]
            and item["digest"] == "sha256:" + parent["artifact"]["sha256"]
            and item["url"] == parent["artifact"]["api_url"]
            and item["archive_download_url"] == parent["artifact"]["archive_download_url"]
            and item["workflow_run"]["id"] == parent["run_id"]
            and item["workflow_run"]["head_sha"] == parent["source_commit"],
            "Saved actual263 archive identity differs")
    summary_raw = c.regular_bytes(_PACKET, "original263-collector-summary.json")
    require(c.git_blob(summary_raw) == parent["collector_summary_git_blob"],
            "Saved263 collector summary changed")
    summary = c.parse_json(summary_raw, "Saved actual263 failure custody")
    require(summary["binding"] == parent["binding"] and summary["copied_files"] == 239
            and summary["missing"] == parent["expected_missing"] and summary["custody_errors"] == []
            and summary["unverified_diagnostic_files"] == {}
            and summary["original257_complete_zip_retained"] is True
            and summary["current_parent_acquisition_count_known"] is True
            and summary["current_parent_acquisitions"] == 1 and summary["acceptance_claimed"] is False,
            "Saved263 complete custody/failure partition differs")
    return {"current263": {"provider": c.record(provider_raw), "collector": c.record(summary_raw)},
            "retained257": saved_provider_records()}


def main():
    require(len(sys.argv) == 1, "This fixed intake accepts no alternate provider")
    parent = a.require_current_carrier()
    root = Path.cwd().resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    compiler = require_preacquisition_compiler(root, tmp)
    metadata = saved_current_provider_records()
    paths = a.current_carrier_paths()
    old_paths = a.runtime_paths()
    archive = paths["zip_name"]
    partial = archive.with_name(archive.name + ".partial")
    receipt_path, selection_path = paths["download_receipt"], old_paths["selection_receipt"]
    protected_paths = [*paths.values(), *old_paths.values(), partial,
        old_paths["zip_name"].with_name(old_paths["zip_name"].name + ".partial"),
        old_paths["retained255_zip_name"].with_name(old_paths["retained255_zip_name"].name + ".partial"),
        old_paths["retained251_zip_name"].with_name(old_paths["retained251_zip_name"].name + ".partial"),
        tmp / a.legacy.CARRIER["runtime"]["binding_name"]]
    require(len(set(protected_paths)) == len(protected_paths), "Owned intake paths collide")
    for path in protected_paths:
        require(not path.exists() and not path.is_symlink(), "Owned original263 or retained selection path already exists")
    started = time.monotonic()
    def remaining():
        require(time.monotonic() - started <= 300, "Original263 intake300-second limit exceeded")
    receipt = {
        "schema": "p196-native5-original263-download-v1", "status": "STARTED",
        "source_commit": os.environ["GITHUB_SHA"], "parent": parent,
        "saved_provider_records": metadata, "compiler_before_acquisition": compiler,
        "fresh_provider_metadata_request_count": 0, "archive_endpoint_request_count": 0,
        "archive_transfer_count": 0, "old_provider_acquisitions": 0,
        "current_parent_acquisitions": 0, "separate_capsule_acquisitions": 0,
        "accepted_input_compilations": 0, "accepted_input_replays": 0,
        "ledger_entries_synthesized": 0, "acceptance_claimed": False}
    write_receipt(receipt_path, receipt)
    try:
        token = os.environ.get("GH_TOKEN", "")
        require(token != "", "One authorized GitHub token is required")
        receipt["archive_endpoint_request_count"] = receipt["current_parent_acquisitions"] = 1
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
                    require(total <= parent["artifact"]["bytes"], "263 exceeds its exact pinned size")
                    target.write(block)
                    sha.update(block)
                    git.update(block)
                target.flush()
                os.fsync(target.fileno())
        finally:
            os.close(fd)
        require(total == parent["artifact"]["bytes"] and sha.hexdigest() == parent["artifact"]["sha256"],
                "Complete original263 size/SHA differs")
        partial.replace(archive)
        receipt.update({"status": "COMPLETE_ORIGINAL263_ZIP_AUTHENTICATED",
                        "archive": {"bytes": total, "sha256": sha.hexdigest(),
                                    "computed_git_blob": git.hexdigest()}})
        write_receipt(receipt_path, receipt)
        selection = a.prepare_current_raw_views(root, archive, remaining)
        receipt["selection"] = write_receipt(selection_path, selection)
        receipt["outer263"] = selection["outer263"]
        receipt["outer257"] = selection["outer257"]
        receipt["retained255"] = selection["retained255"]
        receipt["status"] = "COMPLETE263_AND_RETAINED257_255_251_239_RAW_VIEWS_AUTHENTICATED"
        receipt["elapsed_seconds"] = time.monotonic() - started
        remaining()
        write_receipt(receipt_path, receipt)
        print(json.dumps({"status": receipt["status"], "archive": receipt["archive"],
                          "receipt": c.record(c.regular_bytes(tmp, receipt_path.name)),
                          "selection": receipt["selection"], "current_parent_acquisitions": 1,
                          "old_provider_acquisitions": 0, "acceptance_claimed": False}, sort_keys=True))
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
