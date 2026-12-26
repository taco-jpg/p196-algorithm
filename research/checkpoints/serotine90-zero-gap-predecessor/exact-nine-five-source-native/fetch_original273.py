#!/usr/bin/env python3
"""One original273 download and complete local historical raw views; no proof execution."""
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
AUTHORITY_BLOB = "4b4c33a7deb2124b0ad4c61a956aed417a025cfe"
_path = _PACKET / "original273_authority.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode() + b"\0" + _raw).hexdigest() == AUTHORITY_BLOB
_loader = importlib.util.spec_from_file_location("exact_nine_current_original273_authority", _path)
assert _loader is not None and _loader.loader is not None
a = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(a)
c, t, SPEC, require = a.c, a.n, a.SPEC, a.require
CARRIER = a.CARRIER273
write_receipt = a.f.write_receipt
CHUNK = 1024 * 1024

def require_preacquisition_compiler(root, tmp):
    stem = t.APPLICATION_RUNTIME + "-compiler-before-acquisition"
    receipt_raw = c.regular_bytes(tmp, stem + ".json")
    observation = c.parse_json(receipt_raw, "Strict compiler observation before carrier intake")
    stdout_raw = c.regular_bytes(tmp, stem + ".stdout", 32 * 1024 * 1024)
    stderr_raw = c.regular_bytes(tmp, stem + ".stderr", 32 * 1024 * 1024)
    require(observation["schema"] == "p196-exact-nine-compiler-observation-v1"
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


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


def _archive_response(token):
    """Only the273 endpoint is contacted; no credential follows its object-store redirect."""
    request = urllib.request.Request(
        CARRIER["parent"]["artifact"]["archive_download_url"],
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-exact-nine-original273-data-intake"})
    try:
        response = urllib.request.build_opener(_NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code != 302:
            raise RuntimeError("The single original273 archive request failed") from None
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
            urllib.request.Request(location, headers={"User-Agent": "p196-exact-nine-data-intake"}),
            timeout=60)
    except BaseException as error:
        raise RuntimeError("The single archive transfer failed: " + type(error).__name__) from None



def saved_provider_records():
    parent = a.require_current_carrier()
    provider_raw = c.regular_bytes(_PACKET, "original273-provider.json")
    require(c.git_blob(provider_raw) == parent["provider_metadata_git_blob"],
            "Saved actual273 provider changed")
    artifact = c.parse_json(provider_raw, "Exact original273 artifact metadata")
    require(artifact["id"] == parent["artifact"]["id"] and artifact["name"] == parent["artifact"]["name"]
            and artifact["size_in_bytes"] == parent["artifact"]["bytes"]
            and artifact["digest"] == "sha256:" + parent["artifact"]["sha256"]
            and artifact["url"] == parent["artifact"]["api_url"]
            and artifact["archive_download_url"] == parent["artifact"]["archive_download_url"]
            and artifact["workflow_run"]["id"] == parent["run_id"]
            and artifact["workflow_run"]["head_sha"] == parent["source_commit"],
            "Saved273 sole archive identity differs")
    summary_raw = c.regular_bytes(_PACKET, "original273-collector-summary.json")
    require(c.git_blob(summary_raw) == parent["collector_summary_git_blob"], "Saved273 collector changed")
    summary = c.parse_json(summary_raw, "Original273 complete custody")
    require(summary == CARRIER["historical_observations"]["collector"]
            and summary["binding"] == parent["binding"] and summary["copied_files"] == 122
            and summary["missing"] == parent["expected_missing"] and summary["custody_errors"] == []
            and summary["unverified_diagnostic_files"] == {}
            and summary["original267_complete_zip_retained"] is True
            and summary["current_parent_acquisition_count_known"] is True
            and summary["current_parent_acquisitions"] == 1 and summary["acceptance_claimed"] is False,
            "Original273 exact failed-run custody summary differs")
    failure_raw = c.regular_bytes(_PACKET, "original273-failure.json")
    require(c.git_blob(failure_raw) == parent["failure_receipt_git_blob"], "Saved273 failure changed")
    failure = c.parse_json(failure_raw, "Original273 immutable failure observation")
    require(failure["schema"] == "P196.Root179.Native273Failure.v1"
            and failure["source_commit"] == parent["source_commit"]
            and failure["base_commit"] == parent["base_commit"]
            and failure["run_id"] == parent["run_id"] and failure["job_id"] == parent["job_id"]
            and failure["run_attempt"] == 1 and failure["conclusion"] == "failure"
            and failure["artifact_id"] == parent["artifact"]["id"] and failure["artifact_acquired"] is False
            and failure["provider"] == artifact
            and failure["original267_acquisitions"] == failure["job_log_intakes"] == 1
            and failure["original273_artifact_acquisitions"] == failure["old_provider_acquisitions"] == 0
            and failure["failed_stage"] == 8
            and failure["failed_function"] == "original267_authority.authenticate_five_two"
            and failure["failed_line"] == 743
            and failure["error"] == "Original239 full preservation or genuine ledger identity differs"
            and failure["new_builds"] == failure["new_first_replays"] == failure["new_full_audits"] == 0
            and failure["new_acceptance"] is None and len(failure["jobs"]) == 1,
            "Saved273 pre-native failure or historic acquisition accounting differs")
    job = failure["jobs"][0]
    require(job["id"] == parent["job_id"] and job["run_id"] == parent["run_id"]
            and job["status"] == "completed" and job["conclusion"] == "failure",
            "Saved original273 job differs")
    steps = {step["number"]: step["conclusion"] for step in job["steps"]}
    require(all(steps[number] == "success" for number in range(3, 8))
            and steps[8] == "failure" and all(steps[number] == "skipped" for number in (9, 10, 11))
            and steps[12] == steps[13] == "success",
            "Saved273 exact pre-native boundary differs")
    return {"provider": c.record(provider_raw), "collector": c.record(summary_raw),
            "failure": c.record(failure_raw)}


def main():
    require(len(sys.argv) == 1, "This fixed intake accepts no alternate provider")
    parent = a.require_current_carrier()
    root = Path.cwd().resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    compiler = require_preacquisition_compiler(root, tmp)
    metadata = saved_provider_records()
    paths, retained = a.current_carrier_paths(), a.runtime_paths()
    older, inner = a.a.runtime_paths(), a.a.current_carrier_paths()
    archive = paths["zip_name"]
    partial = archive.with_name(archive.name + ".partial")
    receipt_path, selection_path = paths["download_receipt"], retained["selection_receipt"]
    protected = [*paths.values(), *retained.values(), *older.values(), *inner.values(), partial,
        retained["zip_name"].with_name(retained["zip_name"].name + ".partial"),
        inner["zip_name"].with_name(inner["zip_name"].name + ".partial"),
        older["zip_name"].with_name(older["zip_name"].name + ".partial"),
        older["retained255_zip_name"].with_name(older["retained255_zip_name"].name + ".partial"),
        older["retained251_zip_name"].with_name(older["retained251_zip_name"].name + ".partial"),
        tmp / a.a.legacy.CARRIER["runtime"]["binding_name"]]
    require(len(set(protected)) == len(protected), "Current/nested raw view paths collide")
    for path in protected:
        require(not path.exists() and not path.is_symlink(), "An owned original view already exists")
    started = time.monotonic()
    def remaining():
        require(time.monotonic() - started <= 300, "Sole273 intake300-second limit exceeded")
    receipt = {
        "schema": "p196-exact-nine-original273-download-v1", "status": "STARTED",
        "source_commit": os.environ["GITHUB_SHA"], "parent": parent,
        "saved_provider_records": metadata, "compiler_before_acquisition": compiler,
        "fresh_provider_metadata_request_count": 0, "archive_endpoint_request_count": 0,
        "archive_transfer_count": 0, "old_provider_acquisitions": 0,
        "current_parent_acquisitions": 0, "original273_acquisitions": 0,
        "original267_provider_acquisitions": 0, "separate_capsule_acquisitions": 0,
        "accepted_input_compilations": 0, "accepted_input_replays": 0,
        "ledger_entries_synthesized": 0, "acceptance_claimed": False}
    write_receipt(receipt_path, receipt)
    try:
        token = os.environ.get("GH_TOKEN", "")
        require(token != "", "One authorized GitHub token is required")
        receipt["archive_endpoint_request_count"] = receipt["current_parent_acquisitions"] = 1
        receipt["original273_acquisitions"] = 1
        write_receipt(receipt_path, receipt)
        response = _archive_response(token)
        receipt["archive_transfer_count"] = 1
        write_receipt(receipt_path, receipt)
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        total, sha = 0, hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(parent["artifact"]["bytes"]).encode("ascii") + b"\0")
        try:
            with response, os.fdopen(fd, "wb", closefd=False) as target:
                while True:
                    remaining()
                    block = response.read(CHUNK)
                    if not block:
                        break
                    total += len(block)
                    require(total <= parent["artifact"]["bytes"], "273 exceeds its exact pinned length")
                    target.write(block)
                    sha.update(block)
                    git.update(block)
                target.flush()
                os.fsync(target.fileno())
        finally:
            os.close(fd)
        require(total == parent["artifact"]["bytes"] and sha.hexdigest() == parent["artifact"]["sha256"],
                "Complete original273 size/SHA differs")
        partial.replace(archive)
        receipt.update({"status": "COMPLETE_ORIGINAL273_ZIP_AUTHENTICATED",
                        "archive": {"bytes": total, "sha256": sha.hexdigest(),
                                    "computed_git_blob": git.hexdigest()}})
        write_receipt(receipt_path, receipt)
        selection = a.prepare_raw_views(root, archive, remaining)
        receipt["selection"] = write_receipt(selection_path, selection)
        receipt["outer273"] = selection["outer273"]
        receipt["outer267"] = selection["outer267"]
        receipt["outer263"] = selection["outer263"]
        receipt["outer257"] = selection["outer257"]
        receipt["retained255"] = selection["retained255"]
        receipt["status"] = "COMPLETE273_AND_RETAINED267_263_257_255_251_239_VIEWS_AUTHENTICATED"
        receipt["elapsed_seconds"] = time.monotonic() - started
        remaining()
        write_receipt(receipt_path, receipt)
        print(json.dumps({"status": receipt["status"], "archive": receipt["archive"],
                          "receipt": c.record(c.regular_bytes(tmp, receipt_path.name)),
                          "selection": receipt["selection"], "current_parent_acquisitions": 1,
                          "original273_acquisitions": 1, "original267_provider_acquisitions": 0,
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
