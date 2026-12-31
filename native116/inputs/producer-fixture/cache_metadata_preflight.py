#!/usr/bin/env python3
"""Read one exact public-repository cache listing before the unchanged strict restore."""
from __future__ import annotations

import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import sys
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
REF = "refs/heads/maintenance/subject-migration-final-full301-f23-f25-r1"
KEY = "p196-final-j1-progress-3ad700f62bf18fb59012544f819422d0fd376d67c5d2542f801d0c21e110f99c-52508374659-1"
API_VERSION = "2022-11-28"
URL = "https://api.github.com/repos/" + REPOSITORY + "/actions/caches?" + urllib.parse.urlencode(
    {"key": KEY, "ref": REF, "per_page": 100, "page": 1})
MAX_RESPONSE = 1024 * 1024
MAX_CACHE_BYTES = 32 * 1024**3
WORK_SECONDS = 40
HTTP_SECONDS = 15
CHUNK = 65536


class Stop(Exception):
    pass


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


def need(value, code):
    if not value:
        raise Stop(code)


def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8")


def write_new(root, name, raw):
    path = root / name
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_CLOEXEC | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(fd)
    finally:
        os.close(fd)
    return {"path": name, **identity(raw)}


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "DUPLICATE_RESPONSE_KEY")
            result[key] = value
        return result
    def bad_constant(_value):
        raise Stop("NONFINITE_RESPONSE_VALUE")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs, parse_constant=bad_constant)


def interrupted(signum, _frame):
    raise Stop("DEADLINE_OR_INTERRUPTION_" + str(signum))



def selected_target(mode):
    need(mode in ("same-policy-build-progress", "same-strong-policy-build-progress"),
         "EXACT_CACHE_METADATA_MODE")
    if mode == "same-strong-policy-build-progress":
        ref = "refs/heads/main"
        key = "p196-final-strong-fresh-810cb3bbcf5e648d385198ff349718b314ae88f20e577bfcb6f385da3c0cf07d-52808440909-1"
        url = "https://api.github.com/repos/" + REPOSITORY + "/actions/caches?" + urllib.parse.urlencode(
            {"key": key, "ref": ref, "per_page": 100, "page": 1})
        return {"ref": ref, "key": key, "url": url}
    return {"ref": REF, "key": KEY, "url": URL}

def main():
    selected = selected_target(os.environ.get("P196_COMPILER_EXECUTION_MODE", "same-policy-build-progress"))
    ref, key, url = selected["ref"], selected["key"], selected["url"]
    token = os.environ.pop("P196_CACHE_READ_TOKEN", "")
    secret_forms = []
    if token:
        secret_forms = [token.encode("utf-8"), urllib.parse.quote(token, safe="").encode("ascii"),
                        base64.b64encode(token.encode("utf-8"))]
    result = {
        "schema": "p196.same-policy-full-progress.cache-metadata-preflight.v1",
        "status": "FAILED", "started_at": stamp(), "finished_at": None,
        "repository": REPOSITORY, "ref": ref, "key": key, "endpoint": url,
        "api_version": API_VERSION, "method": "GET", "maximum_requests": 1,
        "request_initiations": 0, "http_status": None, "response_complete": False,
        "response": None, "response_retained": False, "matching_caches": None,
        "total_count": None, "error": None, "cache_restore_performed": False,
        "cache_version_compatibility_proved": False, "marker_validated": False,
        "compiler_invocations": 0, "cache_writes": 0, "native_acceptance": False,
        "limits": {"response_bytes": MAX_RESPONSE, "entries": 100,
                   "work_seconds": WORK_SECONDS, "http_timeout_seconds": HTTP_SECONDS},
        "provider": {key: os.environ.get(key) for key in
                     ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_REF")}
    }
    root = None
    response = None
    old_handlers = {}
    try:
        for signum in (signal.SIGALRM, signal.SIGTERM, signal.SIGINT):
            old_handlers[signum] = signal.signal(signum, interrupted)
        signal.setitimer(signal.ITIMER_REAL, WORK_SECONDS)
        need(os.environ.get("GITHUB_ACTIONS") == "true"
             and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
             and os.environ.get("GITHUB_REF") == ref
             and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "EXACT_PROVIDER_CONTEXT")
        need(token and 16 <= len(token) <= 16384 and not any(c in token for c in "\r\n\0"),
             "STEP_LOCAL_TOKEN_REQUIRED")
        selected = Path(os.environ["P196_EVIDENCE"])
        actual = selected.resolve(strict=True)
        runner = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
        workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
        need(selected.is_absolute() and selected == actual
             and stat.S_ISDIR(selected.lstat().st_mode) and not selected.is_symlink()
             and selected.is_relative_to(runner) and not selected.is_relative_to(workspace),
             "EXTERNAL_REGULAR_EVIDENCE_DIRECTORY")
        root = selected
        for name in ("cache-metadata-request.json", "cache-metadata-response.body",
                     "cache-metadata-response.prefix", "cache-metadata-preflight.json"):
            need(not (root / name).exists() and not (root / name).is_symlink(),
                 "FRESH_FIXED_EVIDENCE_PATHS")
        write_new(root, "cache-metadata-request.json", encode({
            "schema": "p196.same-policy-full-progress.cache-metadata-request.v1",
            "status": "ONE_READ_ONLY_REQUEST_INTENT", "method": "GET", "endpoint": url,
            "repository": REPOSITORY, "ref": ref, "key": key, "api_version": API_VERSION,
            "automatic_retry": False, "redirects_allowed": False, "headers_retained": False,
            "token_retained": False, "native_acceptance": False, "recorded_at": stamp()}))
        request = urllib.request.Request(url, method="GET", headers={
            "Accept": "application/vnd.github+json", "Authorization": "Bearer " + token,
            "X-GitHub-Api-Version": API_VERSION, "Accept-Encoding": "identity",
            "User-Agent": "p196-exact-cache-metadata-preflight"})
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        result["request_initiations"] = 1
        try:
            response = opener.open(request, timeout=HTTP_SECONDS)
        except urllib.error.HTTPError as error:
            response = error
        result["http_status"] = response.code
        chunks = []
        count = 0
        while True:
            chunk = response.read(min(CHUNK, MAX_RESPONSE - count + 1))
            if not chunk:
                result["response_complete"] = True
                break
            chunks.append(chunk)
            count += len(chunk)
            if count > MAX_RESPONSE:
                break
        raw = b"".join(chunks)
        result["response_observed_identity"] = identity(raw)
        need(not any(secret in raw for secret in secret_forms), "CREDENTIAL_IN_RESPONSE_WITHHELD")
        name = "cache-metadata-response.body" if result["response_complete"] else "cache-metadata-response.prefix"
        result["response"] = write_new(root, name, raw)
        result["response_retained"] = True
        need(result["response_complete"] and len(raw) <= MAX_RESPONSE, "INCOMPLETE_OR_OVERSIZE_RESPONSE")
        need(response.code == 200, "HTTP_STATUS_" + str(response.code))
        need(response.headers.get("Content-Encoding", "identity").lower() == "identity",
             "UNEXPECTED_RESPONSE_ENCODING")
        value = strict_json(raw)
        need(type(value) is dict and type(value.get("total_count")) is int
             and type(value.get("actions_caches")) is list, "CACHE_LIST_SCHEMA")
        entries = value["actions_caches"]
        result["total_count"] = value["total_count"]
        need(0 <= value["total_count"] <= 100 and len(entries) == value["total_count"],
             "COMPLETE_BOUNDED_FIRST_PAGE_REQUIRED")
        ids = []
        matches = []
        for entry in entries:
            need(type(entry) is dict and type(entry.get("id")) is int and entry["id"] > 0,
                 "CACHE_ENTRY_ID")
            ids.append(entry["id"])
            if entry.get("key") == key and entry.get("ref") == ref:
                need(type(entry.get("size_in_bytes")) is int
                     and 0 < entry["size_in_bytes"] <= MAX_CACHE_BYTES
                     and isinstance(entry.get("version"), str)
                     and 0 < len(entry["version"]) <= 256, "MATCHING_CACHE_IDENTITY")
                matches.append(entry)
        need(len(ids) == len(set(ids)), "DUPLICATE_CACHE_ID")
        result["matching_caches"] = matches
        need(matches, "EXACT_KEY_REF_CACHE_NOT_PRESENT")
        result["status"] = "EXACT_KEY_REF_PRESENT_METADATA_ONLY"
    except Stop as error:
        result["status"] = "FAILED"
        result["error"] = error.args[0] if error.args else "CONTROL_REJECTION"
    except BaseException as error:
        result["status"] = "FAILED"
        result["error"] = "EXCEPTION_" + type(error).__name__
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        token = None
        secret_forms.clear()
        if response is not None:
            try:
                response.close()
            except BaseException:
                result["status"] = "FAILED"
                result["error"] = result["error"] or "RESPONSE_CLOSE_FAILED"
        result["finished_at"] = stamp()
        if root is not None:
            try:
                write_new(root, "cache-metadata-preflight.json", encode(result))
            except BaseException:
                result["status"] = "FAILED"
                result["error"] = "RECEIPT_RETENTION_FAILED"
        else:
            result["status"] = "FAILED"
        for signum, handler in old_handlers.items():
            signal.signal(signum, handler)
    print(json.dumps({"schema": result["schema"], "status": result["status"],
                      "http_status": result["http_status"],
                      "request_initiations": result["request_initiations"],
                      "response_complete": result["response_complete"],
                      "error": result["error"], "native_acceptance": False}, sort_keys=True))
    return 0 if result["status"] == "EXACT_KEY_REF_PRESENT_METADATA_ONLY" else 1


if __name__ == "__main__":
    sys.exit(main())
