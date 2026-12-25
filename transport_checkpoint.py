#!/usr/bin/env python3
"""Deliver one exact retained checkpoint as bounded, byte-identical pieces.

This program never opens the checkpoint as an archive, restores a workspace,
executes a preparer, verifies Lean, changes a repository, or publishes a ref.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "maintenance/subject-migration-checkpoint-transport-20261225"
ORIGINAL = {
    "artifact_id": 17853518703,
    "artifact_name": "p196-source-preparation-51798180801-1",
    "bytes": 1770831885,
    "sha256": "8bac8bb0b47e7ee2f86de471127b7d353f731f76068a36ad53b1295100bfb81f",
    "run_id": 51798180801,
    "attempt": 1,
    "job_id": 160134957270,
    "controller": "4c4f91cff447b0bb23ac58c45977cb6468dbfad2",
    "run_conclusion": "failure",
}
PART_BYTES = 32 * 1024 * 1024
PART_COUNT = 53
CHUNK = 1024 * 1024
API_LIMIT = 2 * 1024 * 1024
WORK_SECONDS = 1200
EXPECTED_STEPS = {
    "Initialize the external restoration namespace": "success",
    "Check out the exact reviewed source controls": "success",
    "Verify and materialize the complete pinned controls": "success",
    "Bind the retained diagnostic wrapper to this controller": "success",
    "Acquire the retained successful diagnostic wrapper": "success",
    "Bind the original failed-parent workspace export": "success",
    "Restore the actual Git index and prepared source components": "success",
    "Expose the actual prepared files for independent review": "failure",
    "Bind the two additional historical contexts": "skipped",
    "Hydrate the exact ad086 and d22 historical contexts": "skipped",
    "Bind the c7 research context": "skipped",
    "Hydrate the exact c7 research context": "skipped",
    "Retain the actual workspace and every completed preparation": "success",
    "Preserve all observed external continuation evidence": "success",
    "Retain the downloaded diagnostic wrapper or partial download": "success",
    "Preserve the actual restoration workflow outcomes": "success",
    "Upload the complete source restoration checkpoint": "success",
}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode()


def create(path, raw, mode=0o600):
    need(path.parent.resolve(strict=True) == path.parent and not path.is_symlink(),
         "Output parent is redirected")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, mode)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    return identity(raw)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None


class Interrupted(BaseException):
    pass


def interrupted(signum, _frame):
    raise Interrupted("Bounded transport interrupted: signal " + str(signum))


def git_read(checkout, *arguments):
    environment = {key: value for key, value in os.environ.items()
                   if not key.startswith("GIT_") and "TOKEN" not in key}
    environment.update(GIT_OPTIONAL_LOCKS="0", GIT_NO_LAZY_FETCH="1",
                       GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1",
                       GIT_CONFIG_GLOBAL="/dev/null", LC_ALL="C")
    result = subprocess.run([shutil.which("git"), "-c", "core.fsmonitor=false", *arguments],
                            cwd=checkout, env=environment, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=30, check=False)
    need(result.returncode == 0 and len(result.stdout) <= API_LIMIT,
         "Read-only controller Git observation failed")
    return result.stdout


def check_context():
    need(sys.platform == "linux" and sys.flags.isolated == 1 and sys.flags.optimize == 0
         and sys.dont_write_bytecode and os.environ.get("PYTHONOPTIMIZE") == "0",
         "Explicit isolated Linux Python context is required")
    fixed = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_EVENT_NAME": "push",
             "GITHUB_REF": "refs/heads/" + BRANCH, "GITHUB_JOB": "transport",
             "RUNNER_ENVIRONMENT": "github-hosted", "RUNNER_OS": "Linux"}
    need(all(os.environ.get(key) == value for key, value in fixed.items()),
         "Actual transport provider context differs")
    commit = os.environ.get("GITHUB_SHA", "")
    need(re.fullmatch(r"[0-9a-f]{40}", commit), "Actual controller commit is missing")
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        need(os.environ.get(key, "").isdigit() and int(os.environ[key]) > 0,
             "Actual transport run identity is missing")
    checkout = Path(os.environ["GITHUB_WORKSPACE"])
    need(checkout.resolve(strict=True) == checkout and not checkout.is_symlink(),
         "Controller checkout is redirected")
    need(git_read(checkout, "rev-parse", "HEAD").decode().strip() == commit
         and not git_read(checkout, "status", "--porcelain", "--untracked-files=all"),
         "Controller checkout is not the exact clean source")
    source = Path(__file__).resolve(strict=True)
    need(source == checkout / "transport_checkpoint.py", "Executing source path differs")
    raw = source.read_bytes()
    need(raw == git_read(checkout, "show", commit + ":transport_checkpoint.py"),
         "Executing source differs from the genuine controller blob")
    manifest_path = checkout / "manifest.json"
    manifest_raw = manifest_path.read_bytes()
    need(manifest_raw == git_read(checkout, "show", commit + ":manifest.json"),
         "Source manifest differs from the genuine controller blob")
    manifest = json.loads(manifest_raw)
    need(manifest["schema"] == "p196.original-checkpoint-bounded-transport.source.v1"
         and manifest["source"] == identity(raw) and manifest["original"] == ORIGINAL
         and manifest["part_bytes"] == PART_BYTES and manifest["part_count"] == PART_COUNT
         and manifest["expected_original_step_outcomes"] == EXPECTED_STEPS,
         "Complete transport source contract differs")
    return checkout, {"controller_commit": commit, "run_id": int(os.environ["GITHUB_RUN_ID"]),
                      "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
                      "job": "transport", "source": identity(raw),
                      "source_manifest": identity(manifest_raw)}


def main():
    output = None
    evidence = None
    receipt = {"schema": "p196.original-checkpoint-bounded-transport.result.v1",
               "original": ORIGINAL, "original_archive_requests": 0,
               "original_connector_attempts_recorded_before_this_worker": 1,
               "workspace_restoration": False, "canonical_mutations": 0,
               "source_preparers_executed": 0, "native_verification": "not-run",
               "main_updated": False, "P196": "UNRESOLVED"}
    handlers = {}
    try:
        for signum in (signal.SIGALRM, signal.SIGTERM, signal.SIGINT):
            handlers[signum] = signal.signal(signum, interrupted)
        signal.setitimer(signal.ITIMER_REAL, WORK_SECONDS)
        checkout, context = check_context()
        receipt["execution"] = context
        temporary = Path(os.environ["RUNNER_TEMP"])
        need(temporary.resolve(strict=True) == temporary and not temporary.is_symlink(),
             "Runner temporary parent is redirected")
        output = temporary / "p196-original-checkpoint-transport"
        need(not output.exists() and not output.is_symlink()
             and not output.is_relative_to(checkout) and not checkout.is_relative_to(output),
             "Transport output must be absent and outside its controller checkout")
        need(shutil.disk_usage(temporary).free >= 6 * 1024**3, "Insufficient transport storage")
        output.mkdir(mode=0o700)
        evidence = output / "evidence"
        evidence.mkdir(mode=0o700)
        parts = output / "parts"
        parts.mkdir(mode=0o700)
        receipt["started_unix_seconds"] = time.time()
        receipt["storage_before"] = dict(zip(("total", "used", "free"), shutil.disk_usage(output)))
        create(evidence / "source-manifest.json", (checkout / "manifest.json").read_bytes())
        token = os.environ.get("GH_TOKEN")
        need(isinstance(token, str) and bool(token), "Authenticated artifact read token is missing")
        opener = urllib.request.build_opener(NoRedirect())
        headers = {"Authorization": "Bearer " + token,
                   "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
                   "User-Agent": "p196-exact-checkpoint-transport"}
        base = "https://api.github.com/repos/" + REPOSITORY

        def provider(suffix, filename):
            request = urllib.request.Request(base + suffix, headers=headers)
            with opener.open(request, timeout=30) as response:
                need(response.status == 200, "Original provider metadata request did not succeed")
                body = response.read(API_LIMIT + 1)
            need(len(body) <= API_LIMIT, "Original provider metadata exceeds its bound")
            pin = create(evidence / filename, body)
            receipt.setdefault("original_provider_records", {})[filename] = pin
            return json.loads(body)

        artifact = provider("/actions/artifacts/" + str(ORIGINAL["artifact_id"]), "original-artifact.json")
        run = provider("/actions/runs/" + str(ORIGINAL["run_id"]), "original-run.json")
        job = provider("/actions/jobs/" + str(ORIGINAL["job_id"]), "original-job.json")
        need(artifact["id"] == ORIGINAL["artifact_id"] and artifact["name"] == ORIGINAL["artifact_name"]
             and artifact["size_in_bytes"] == ORIGINAL["bytes"] and artifact["expired"] is False
             and artifact["digest"] == "sha256:" + ORIGINAL["sha256"]
             and artifact["workflow_run"]["id"] == ORIGINAL["run_id"]
             and artifact["workflow_run"]["head_sha"] == ORIGINAL["controller"],
             "Genuine original artifact identity differs")
        need(run["id"] == ORIGINAL["run_id"] and run["run_attempt"] == ORIGINAL["attempt"]
             and run["head_sha"] == ORIGINAL["controller"] and run["status"] == "completed"
             and run["conclusion"] == ORIGINAL["run_conclusion"],
             "Original failed producer outcome or identity differs")
        need(job["id"] == ORIGINAL["job_id"] and job["run_id"] == ORIGINAL["run_id"]
             and job["head_sha"] == ORIGINAL["controller"] and job["name"] == "final_prepare"
             and job["status"] == "completed" and job["conclusion"] == "failure",
             "Original producer job differs")
        for name, conclusion in EXPECTED_STEPS.items():
            matches = [row for row in job["steps"] if row["name"] == name]
            need(len(matches) == 1 and matches[0]["status"] == "completed"
                 and matches[0]["conclusion"] == conclusion, "Original step outcome differs: " + name)
        receipt["original_provider_context_verified"] = True
        receipt["original_failed_carrier_and_skipped_hydrations_preserved"] = True
        archive_url = base + "/actions/artifacts/" + str(ORIGINAL["artifact_id"]) + "/zip"
        receipt["original_archive_requests"] += 1
        try:
            response = opener.open(urllib.request.Request(archive_url, headers=headers), timeout=60)
        except urllib.error.HTTPError as error:
            need(error.code in (301, 302, 303, 307, 308), "Original archive redirect request failed")
            location = error.headers.get("Location")
            error.close()
        else:
            response.close()
            raise RuntimeError("Expected explicit original archive redirect")
        receipt["redirect_hosts"] = []
        response = None
        for _ in range(5):
            parsed = urllib.parse.urlsplit(location)
            host = parsed.hostname or ""
            need(parsed.scheme == "https" and parsed.username is None and parsed.password is None
                 and parsed.port in (None, 443)
                 and any(host == suffix or host.endswith("." + suffix)
                         for suffix in ("blob.core.windows.net", "githubusercontent.com", "amazonaws.com")),
                 "Archive delivery redirected outside supported HTTPS storage")
            receipt["redirect_hosts"].append(host)
            try:
                response = opener.open(urllib.request.Request(location,
                    headers={"User-Agent": "p196-exact-checkpoint-transport"}), timeout=60)
                break
            except urllib.error.HTTPError as error:
                need(error.code in (301, 302, 303, 307, 308), "Unsigned archive delivery failed")
                location = error.headers.get("Location")
                error.close()
        need(response is not None and response.status == 200, "Archive redirect chain did not complete")
        archive = output / "original.zip.partial"
        digest = hashlib.sha256()
        total = 0
        with response:
            if response.headers.get("Content-Length") is not None:
                need(int(response.headers["Content-Length"]) == ORIGINAL["bytes"],
                     "Delivered original archive Content-Length differs")
            fd = os.open(archive, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            with os.fdopen(fd, "wb") as stream:
                while True:
                    raw = response.read(min(CHUNK, ORIGINAL["bytes"] + 1 - total))
                    if not raw:
                        break
                    total += len(raw)
                    need(total <= ORIGINAL["bytes"], "Original archive exceeds exact size")
                    digest.update(raw)
                    stream.write(raw)
                stream.flush()
                os.fsync(stream.fileno())
        receipt["original_archive_observed"] = {"bytes": total, "sha256": digest.hexdigest()}
        need(total == ORIGINAL["bytes"] and digest.hexdigest() == ORIGINAL["sha256"],
             "Complete original archive hash or size differs")
        final_archive = output / "original.zip"
        os.link(archive, final_archive)
        archive.unlink()
        before = final_archive.stat()
        records = []
        joined = hashlib.sha256()
        offset = 0
        with final_archive.open("rb") as stream:
            for index in range(PART_COUNT):
                raw = stream.read(PART_BYTES)
                expected = min(PART_BYTES, ORIGINAL["bytes"] - offset)
                need(len(raw) == expected and expected > 0, "Exact part length differs")
                name = "part-" + str(index).zfill(4) + ".bin"
                pin = create(parts / name, raw)
                joined.update(raw)
                records.append({"index": index, "path": name, "offset": offset, **pin})
                offset += len(raw)
            need(stream.read(1) == b"", "Unaccounted original archive tail")
        after = final_archive.stat()
        need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns)
             == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
             "Original archive changed during piece construction")
        need(offset == ORIGINAL["bytes"] and joined.hexdigest() == ORIGINAL["sha256"],
             "Full piece sequence does not reconstruct the original archive")
        piece_manifest = {"schema": "p196.exact-original-checkpoint-pieces.v1",
                          "execution": context, "original": ORIGINAL,
                          "part_bytes": PART_BYTES, "part_count": PART_COUNT,
                          "parts": records, "concatenation_sha256": joined.hexdigest(),
                          "archive_opened_or_extracted": False,
                          "original_producer_conclusion": "failure"}
        receipt["piece_manifest"] = create(evidence / "pieces.json", json_bytes(piece_manifest))
        receipt.update(status="ORIGINAL_ZIP_HASH_VERIFIED_AND_SPLIT", part_count=PART_COUNT,
                       archive_opened_or_extracted=False, complete_concatenation_verified=True,
                       upload_acceptance=None, original_secret_url_retained=False,
                       finished_unix_seconds=time.time())
        create(evidence / "transport-receipt.json", json_bytes(receipt))
        print(json.dumps({"status": receipt["status"], "original_bytes": total,
                          "original_sha256": digest.hexdigest(), "parts": PART_COUNT}))
        return 0
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        receipt.update(status="TRANSPORT_FAILED_NOT_ACCEPTED", error_type=type(error).__name__,
                       error_message=re.sub(r"https?://\S+", "<redacted-url>", str(error))[:1000],
                       finished_unix_seconds=time.time())
        if output is not None and output.exists():
            partial = output / "original.zip.partial"
            receipt["partial_archive_bytes"] = partial.stat().st_size if partial.is_file() else None
        if evidence is not None and evidence.is_dir():
            create(evidence / "transport-failure.json", json_bytes(receipt))
        print(json.dumps({"status": receipt["status"], "error_type": receipt["error_type"],
                          "error_message": receipt["error_message"]}))
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        for signum, handler in handlers.items():
            signal.signal(signum, handler)


if __name__ == "__main__":
    raise SystemExit(main())
