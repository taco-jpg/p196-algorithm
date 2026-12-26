#!/usr/bin/env python3
"""One complete original285 intake, retained whole279 recovery, and no proof execution."""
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
AUTHORITY_BLOB = "a2af43a8b2a9ab49d2fd90ece2de0a97fad2d4c6"
PROVIDER_BLOB = "1d1641c9cb59fa906e9e9c22e1374397e38908df"
_path = _PACKET / "original285_authority.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode() + b"\0" + _raw).hexdigest() == AUTHORITY_BLOB
_loader = importlib.util.spec_from_file_location("corridor22_original285_authority", _path)
assert _loader is not None and _loader.loader is not None
a = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(a)
c, t, SPEC, require = a.c, a.t, a.SPEC, a.require
write_receipt = a.write_receipt
CHUNK = 1024 * 1024

def require_preacquisition_compiler(root, tmp):
    stem = t.APPLICATION_RUNTIME + "-compiler-before-acquisition"
    receipt_raw = c.regular_bytes(tmp, stem + ".json")
    observation = c.parse_json(receipt_raw, "Strict compiler observation before carrier intake")
    stdout_raw = c.regular_bytes(tmp, stem + ".stdout", 32 * 1024 * 1024)
    stderr_raw = c.regular_bytes(tmp, stem + ".stderr", 32 * 1024 * 1024)
    require(observation["schema"] == "p196-corridor22-compiler-observation-v1"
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
    """Only the285 endpoint is contacted; no credential follows its object-store redirect."""
    request = urllib.request.Request(
        SPEC["parent"]["artifact"]["archive_download_url"],
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28",
                 "User-Agent": "p196-corridor22-original285-data-intake"})
    try:
        response = urllib.request.build_opener(_NoRedirect()).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code != 302:
            raise RuntimeError("The single original285 archive request failed") from None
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
            urllib.request.Request(location, headers={"User-Agent": "p196-corridor22-data-intake"}),
            timeout=60)
    except BaseException as error:
        raise RuntimeError("The single archive transfer failed: " + type(error).__name__) from None


def saved_provider_records():
    parent = a.require_spec()
    raw = c.regular_bytes(_PACKET, "original285-provider.json")
    require(c.git_blob(raw) == PROVIDER_BLOB, "Saved actual285 provider metadata changed")
    data = c.parse_json(raw, "Exact original285 artifact metadata")
    require(set(data) == {"artifacts"} and isinstance(data["artifacts"], list)
            and len(data["artifacts"]) == 1, "Original285 saved provider scope differs")
    artifact = data["artifacts"][0]
    require(artifact["id"] == parent["artifact"]["id"]
            and artifact["name"] == parent["artifact"]["name"]
            and artifact["size_in_bytes"] == parent["artifact"]["bytes"]
            and artifact["digest"] == "sha256:" + parent["artifact"]["sha256"]
            and artifact["url"] == parent["artifact"]["api_url"]
            and artifact["archive_download_url"] == parent["artifact"]["archive_download_url"]
            and artifact["expired"] is False
            and artifact["workflow_run"]["id"] == parent["run_id"]
            and artifact["workflow_run"]["head_sha"] == parent["source_commit"],
            "Saved285 sole archive identity differs")
    return {"provider": c.record(raw)}


def main():
    require(len(sys.argv) == 1, "This fixed intake accepts no alternate provider")
    parent = a.require_spec()
    root = Path.cwd().resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    compiler = require_preacquisition_compiler(root, tmp)
    metadata = saved_provider_records()
    paths = a.runtime_paths()
    archive = paths["zip_name"]
    partial = archive.with_name(archive.name + ".partial")
    receipt_path, selection_path = paths["download_receipt"], paths["selection_receipt"]
    old_paths = a.p.runtime_paths()
    inner_partial = old_paths["zip_name"].with_name(old_paths["zip_name"].name + ".partial")
    protected = [*paths.values(), partial,
                 *(old_paths[k] for k in ("zip_name", "view_name", "binding_name")), inner_partial]
    require(len(set(protected)) == len(protected), "Current raw view paths collide")
    for path in protected:
        require(not path.exists() and not path.is_symlink(), "An owned original285 view already exists")
    started = time.monotonic()
    def remaining():
        require(time.monotonic() - started <= 300, "Sole285 intake300-second limit exceeded")
    receipt = {
        "schema": "p196-corridor22-original285-download-v1", "status": "STARTED",
        "source_commit": os.environ["GITHUB_SHA"], "parent": parent,
        "saved_provider_records": metadata, "compiler_before_acquisition": compiler,
        "fresh_provider_metadata_request_count": 0, "archive_endpoint_request_count": 0,
        "archive_transfer_count": 0, "old_provider_acquisitions": 0,
        "current_parent_acquisitions": 0, "original285_acquisitions": 0,
        "original279_acquisitions": 0,
        "separate_capsule_acquisitions": 0,
        "accepted_input_compilations": 0, "accepted_input_replays": 0,
        "historical_semantic_controller_calls": 0,
        "ledger_entries_synthesized": 0, "acceptance_claimed": False}
    write_receipt(receipt_path, receipt)
    try:
        token = os.environ.get("GH_TOKEN", "")
        require(token != "", "One authorized GitHub token is required")
        receipt["archive_endpoint_request_count"] = receipt["current_parent_acquisitions"] = 1
        receipt["original285_acquisitions"] = 1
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
                    require(total <= parent["artifact"]["bytes"], "285 exceeds its exact pinned length")
                    target.write(block)
                    sha.update(block)
                    git.update(block)
                target.flush()
                os.fsync(target.fileno())
        finally:
            os.close(fd)
        require(total == parent["artifact"]["bytes"] and sha.hexdigest() == parent["artifact"]["sha256"],
                "Complete original285 size/SHA differs")
        partial.replace(archive)
        receipt.update({"status": "COMPLETE_ORIGINAL285_ZIP_AUTHENTICATED",
                        "archive": {"bytes": total, "sha256": sha.hexdigest(),
                                    "computed_git_blob": git.hexdigest()}})
        write_receipt(receipt_path, receipt)
        selected = a.prepare_raw_views(root, remaining)
        selection = {
            "schema": "p196-corridor22-original285-raw-selection-v1",
            "status": "COMPLETE_ORIGINAL285_MEMBER_VIEW_AUTHENTICATED",
            "source_commit": os.environ["GITHUB_SHA"],
            "raw_view": paths["view_name"].name, "outer285": selected["transport"],
            "retained279_transport": selected["retained279_transport"],
            "current_parent_acquisitions": 1, "old_provider_acquisitions": 0,
            "historical_semantic_controller_calls": 0, "acceptance_claimed": False}
        receipt["selection"] = write_receipt(selection_path, selection)
        receipt["outer285"] = selected["transport"]
        receipt["retained279_transport"] = selected["retained279_transport"]
        receipt["status"] = "COMPLETE285_AND_RETAINED279_BYTES_AUTHENTICATED"
        receipt["elapsed_seconds"] = time.monotonic() - started
        remaining()
        write_receipt(receipt_path, receipt)
        print(json.dumps({"status": receipt["status"], "archive": receipt["archive"],
                          "receipt": c.record(c.regular_bytes(tmp, receipt_path.name)),
                          "selection": receipt["selection"], "current_parent_acquisitions": 1,
                          "original285_acquisitions": 1, "old_provider_acquisitions": 0,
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
