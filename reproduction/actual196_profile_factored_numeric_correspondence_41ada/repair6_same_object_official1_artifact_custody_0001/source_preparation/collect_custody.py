#!/usr/bin/env python3
"""One reviewed artifact acquisition; immutable byte custody only, never proof execution."""
import argparse
import base64
import datetime
import hashlib
import ipaddress
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import stat
import struct
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
PACKAGE = "reproduction/actual196_profile_factored_numeric_correspondence_41ada/repair6_same_object_official1_artifact_custody_0001/source_preparation"
API = "https://api.github.com"
API_REPO = "/repos/" + REPOSITORY
ARTIFACT_ID = 17966187332
ORIGINAL_SHA = "b785be849ee926b5fc4f4d6d779afb0b1fb59d9e5474ce993fee49f2496a82b2"
ORIGINAL_BYTES = 947476171
ORIGINAL_SOURCE = "041034545a2a7d805cb6456abff3d050a8fb9bd1"
ORIGINAL_RUN = 52085328039
ORIGINAL_JOB = 161051363865
SCHEMA = "p196.factored6.same_object_official1_artifact_custody.execution.v1"
MANIFEST_KIND = "FACTORED6_SAME_OBJECT_OFFICIAL1_ARTIFACT_CUSTODY_MANIFEST"
HEX40 = re.compile(r"^[0-9a-f]{40}$")
HEX64 = re.compile(r"^[0-9a-f]{64}$")
ROLE = re.compile(r"^[a-z][a-z0-9_]{0,80}$")

class CustodyError(Exception):
    pass

def need(condition, code):
    if not condition:
        raise CustodyError(code)

def number(value, minimum=0):
    return type(value) is int and value >= minimum

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        need(type(key) is str and key not in result, "JSON_DUPLICATE_KEY")
        result[key] = value
    return result

def forbidden_number(_value):
    raise CustodyError("JSON_NONINTEGER_NUMBER")

def decode_json(raw):
    return json.loads(raw.decode("utf-8", "strict"), object_pairs_hook=unique_object,
                      parse_float=forbidden_number, parse_constant=forbidden_number)

def json_bytes(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n").encode("ascii")

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def exact_pin(actual, expected):
    return all(actual.get(key) == expected.get(key) for key in ("bytes", "sha256", "git_blob"))

def read_regular(path, maximum):
    st = path.lstat()
    need(stat.S_ISREG(st.st_mode) and not path.is_symlink() and st.st_size <= maximum, "LOCAL_FILE_BOUND")
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as handle:
        raw = handle.read(maximum + 1)
    need(len(raw) == st.st_size and len(raw) <= maximum, "LOCAL_FILE_READ_SIZE")
    return raw

def create_bytes(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0), 0o600)
    with os.fdopen(fd, "wb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())

def replace_json(path, value):
    raw = json_bytes(value)
    temporary = path.with_name(path.name + ".new")
    create_bytes(temporary, raw)
    os.replace(temporary, path)
    return pin(raw)

def relative_name(name, allow_directory=False):
    need(type(name) is str and 0 < len(name.encode("utf-8")) <= 1024, "ZIP_NAME_SIZE")
    need("\\" not in name and "\0" not in name and not name.startswith("/"), "ZIP_NAME_ABSOLUTE")
    need(all(ord(c) >= 32 and ord(c) != 127 for c in name), "ZIP_NAME_CONTROL")
    trimmed = name[:-1] if allow_directory and name.endswith("/") else name
    parts = trimmed.split("/")
    need(all(part not in ("", ".", "..") for part in parts), "ZIP_NAME_COMPONENT")
    need(not re.match(r"^[A-Za-z]:", trimmed), "ZIP_NAME_DRIVE")
    need(PurePosixPath(trimmed).as_posix() == trimmed, "ZIP_NAME_NORMALIZATION")
    return name

def redacted_error(error):
    result = {"class": type(error).__name__}
    if isinstance(error, CustodyError):
        result["code"] = str(error)
    elif isinstance(error, urllib.error.HTTPError):
        result["http_status"] = error.code
    return result

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Custody:
    def __init__(self, package, phase):
        self.phase = phase
        self.workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
        self.package = package.resolve()
        need(self.package == self.workspace / PACKAGE, "EXACT_PACKAGE")
        self.contract_raw = read_regular(self.package / "contract.json", 1048576)
        self.contract = decode_json(self.contract_raw)
        self.bounds = self.contract["bounds"]
        resource.setrlimit(resource.RLIMIT_AS, (self.bounds["process_address_space_bytes"],
                                               self.bounds["process_address_space_bytes"]))
        run = os.environ["GITHUB_RUN_ID"]
        attempt = os.environ["GITHUB_RUN_ATTEMPT"]
        need(run.isdigit() and attempt == "1", "FIRST_RUN_ATTEMPT_ONLY")
        self.run_id = int(run)
        self.commit = os.environ["GITHUB_SHA"]
        need(bool(HEX40.fullmatch(self.commit)), "CURRENT_SOURCE_HEX")
        self.root = Path(os.environ["CUSTODY_DIR"])
        expected_root = Path(os.environ["RUNNER_TEMP"]).resolve() / ("factored6-same-object-official1-first-artifact-" + run + "-1")
        need(self.root == expected_root and self.root.is_absolute(), "EXACT_CUSTODY_DIRECTORY")
        if phase == "acquire":
            need(not self.root.exists() and not self.root.is_symlink(), "NEVER_REENTER_ACQUISITION")
            self.root.mkdir(mode=0o700)
            (self.root / "held").mkdir(mode=0o700)
            (self.root / "evidence").mkdir(mode=0o700)
            self.state = {"schema": SCHEMA, "phase": phase, "started_at": utc(),
                "recovery_source_commit": self.commit, "recovery_run_id": self.run_id,
                "recovery_job_id": None, "recovery_attempt": 1,
                "metadata_requests": 0, "archive_endpoint_requests": 0, "archive_body_requests": 0,
                "archive_directory_inspections": 0, "selected_member_open_calls": 0,
                "blob_posts": 0, "blob_readbacks": 0, "api_records": [],
                "original_job_log_requests": 0, "old_stdout_decoder_invocations": 0,
                "subject_calls": 0, "compiler_calls": 0, "kernel_calls": 0, "solver_calls": 0,
                "ref_writes": 0, "tree_writes": 0, "commit_writes": 0,
                "acquisition_complete": False, "held_copy_verified": False,
                "selection_complete": False, "publication_complete": False}
            self.save()
        else:
            need(self.root.is_dir() and not self.root.is_symlink(), "EXISTING_CUSTODY_DIRECTORY")
            self.state = decode_json(read_regular(self.root / "state.json", 1048576))
            need(self.state["recovery_source_commit"] == self.commit and
                 self.state["recovery_run_id"] == self.run_id and self.state["recovery_attempt"] == 1,
                 "SAME_RECOVERY_EXECUTION")
            lock = self.root / ("phase_" + phase + ".intent.json")
            create_bytes(lock, json_bytes({"phase": phase, "at": utc(), "source": self.commit}))
            if self.state.get("contract_sha256") is not None:
                need(pin(self.contract_raw)["sha256"] == self.state["contract_sha256"],
                     "UNCHANGED_CONTRACT_BETWEEN_PHASES")
            self.state["phase"] = phase
            self.save()
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())

    def save(self):
        replace_json(self.root / "state.json", self.state)

    def evidence(self, name, value):
        need(bool(ROLE.fullmatch(name)), "EVIDENCE_NAME")
        raw = json_bytes(value)
        create_bytes(self.root / "evidence" / (name + ".json"), raw)
        return pin(raw)

    def http(self, url, method="GET", data=None, api=True, allow_redirect=False):
        if api:
            parsed = urllib.parse.urlsplit(url)
            need(parsed.scheme == "https" and parsed.netloc == "api.github.com" and
                 parsed.path.startswith(API_REPO + "/"), "API_ORIGIN")
            allowed = (
                re.fullmatch(re.escape(API_REPO) + r"/git/(commits|blobs)/[0-9a-f]{40}", parsed.path) or
                re.fullmatch(re.escape(API_REPO) + r"/actions/artifacts/[0-9]+", parsed.path) or
                re.fullmatch(re.escape(API_REPO) + r"/actions/runs/[0-9]+", parsed.path) or
                re.fullmatch(re.escape(API_REPO) + r"/actions/runs/[0-9]+/attempts/1/jobs", parsed.path) or
                parsed.path == API_REPO + "/actions/runs" or
                parsed.path == API_REPO + "/git/blobs" or
                parsed.path == API_REPO + "/actions/artifacts/" + str(ARTIFACT_ID) + "/zip")
            need(bool(allowed), "API_READ_ALLOWLIST")
            need(method == "GET" or (method == "POST" and parsed.path == API_REPO + "/git/blobs"),
                 "IMMUTABLE_BLOB_POST_ONLY")
            headers = {"Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
                       "User-Agent": "p196-factored6-custody", "Accept-Encoding": "identity",
                       "Authorization": "Bearer " + os.environ["GH_TOKEN"]}
            if data is not None:
                headers["Content-Type"] = "application/json"
        else:
            need(method == "GET" and data is None, "REDIRECT_GET_ONLY")
            headers = {"Accept": "application/octet-stream", "Accept-Encoding": "identity",
                       "User-Agent": "p196-factored6-custody"}
        request = urllib.request.Request(url, data=data, headers=headers, method=method)
        try:
            response = self.opener.open(request, timeout=self.bounds["socket_timeout_seconds"])
        except urllib.error.HTTPError as error:
            if allow_redirect and error.code == 302:
                response = error
            else:
                self.state["last_http_error"] = {"status": error.code}
                for header in ("Retry-After", "X-RateLimit-Remaining", "X-RateLimit-Reset"):
                    value = error.headers.get(header)
                    if value is not None and re.fullmatch(r"[0-9]{1,20}", value):
                        self.state["last_http_error"][header.lower()] = value
                self.save()
                error.close()
                raise CustodyError("HTTP_FAILURE_NO_RETRY") from None
        header_bytes = sum(len(str(k).encode("utf-8")) + len(str(v).encode("utf-8")) + 4
                           for k, v in response.headers.items())
        need(header_bytes <= self.bounds["http_header_bytes"], "HTTP_HEADERS_BOUND")
        need(response.headers.get("Content-Encoding", "identity").lower() == "identity",
             "HTTP_IDENTITY_ENCODING")
        return response

    def api_json(self, path, maximum=None, body=None, blob_readback=False):
        need(path.startswith(API_REPO + "/") and "\n" not in path, "API_PATH")
        self.state["metadata_requests"] += 1
        need(self.state["metadata_requests"] <= self.bounds["metadata_request_limit"], "API_COUNT_BOUND")
        method = "GET" if body is None else "POST"
        record = {"method": method, "path": path, "request_at": utc(), "status": None}
        self.state["api_records"].append(record)
        if body is not None:
            self.state["blob_posts"] += 1
            need(self.state["blob_posts"] <= self.bounds["blob_create_limit"], "BLOB_POST_BOUND")
        if blob_readback:
            self.state["blob_readbacks"] += 1
            need(self.state["blob_readbacks"] <= self.bounds["blob_readback_limit"], "BLOB_GET_BOUND")
        self.save()
        cap = maximum if maximum is not None else self.bounds["metadata_response_bytes"]
        response = self.http(API + path, method, None if body is None else json_bytes(body))
        try:
            record["status"] = response.status
            need(response.status == (201 if body is not None else 200), "EXACT_API_STATUS")
            raw = response.read(cap + 1)
            need(len(raw) <= cap, "API_RESPONSE_BOUND")
            record["response"] = pin(raw)
            self.save()
            return decode_json(raw)
        finally:
            response.close()

    def git_blob(self, descriptor, publication_readback=False):
        need(type(descriptor) is dict and bool(HEX40.fullmatch(descriptor["git_blob"])) and
             bool(HEX64.fullmatch(descriptor["sha256"])) and number(descriptor["bytes"]) and
             descriptor["bytes"] <= self.bounds["selected_member_bytes"], "BLOB_DESCRIPTOR")
        cap = 4096 + 2 * descriptor["bytes"]
        result = self.api_json(API_REPO + "/git/blobs/" + descriptor["git_blob"], maximum=cap,
                               blob_readback=publication_readback)
        need(result.get("sha") == descriptor["git_blob"] and result.get("size") == descriptor["bytes"] and
             result.get("encoding") == "base64" and type(result.get("content")) is str, "GIT_BLOB_RESPONSE")
        encoded = result["content"].replace("\n", "")
        raw = base64.b64decode(encoded, validate=True)
        need(exact_pin(pin(raw), descriptor), "GIT_BLOB_RAW_IDENTITY")
        return raw

    def preflight(self):
        c = self.contract
        need(c["repository"] == REPOSITORY and c["package"] == PACKAGE and
             c["artifact"]["id"] == ARTIFACT_ID and c["artifact"]["size_in_bytes"] == ORIGINAL_BYTES and
             c["artifact"]["digest"] == "sha256:" + ORIGINAL_SHA and
             c["original"]["source_commit"] == ORIGINAL_SOURCE and c["original"]["run_id"] == ORIGINAL_RUN and
             c["original"]["job_id"] == ORIGINAL_JOB, "FIXED_ORIGINAL_SCOPE")
        need(os.environ["GITHUB_REPOSITORY"] == REPOSITORY and os.environ["GITHUB_EVENT_NAME"] == "push" and
             os.environ["GITHUB_REF"] == "refs/heads/" + c["branch"], "RECOVERY_PROVIDER_ENVIRONMENT")
        dispatch = decode_json(read_regular(self.package / "activation_dispatch.json", 1048576))
        need(dispatch["schema"] == "p196.factored6.same_object_official1.artifact.root_activation_dispatch.v1" and
             bool(HEX40.fullmatch(dispatch["reviewed_source_commit"])) and
             bool(HEX64.fullmatch(dispatch["source_manifest_sha256"])), "ROOT_DISPATCH_SCHEMA")
        manifest_raw = read_regular(self.package / "source_manifest.json", 2097152)
        need(pin(manifest_raw)["sha256"] == dispatch["source_manifest_sha256"], "MANIFEST_DISPATCH_PIN")
        manifest = decode_json(manifest_raw)
        names = set()
        pins = {}
        for row in manifest["files"]:
            name = relative_name(row["path"])
            need(name not in names, "SOURCE_MANIFEST_DUPLICATE")
            names.add(name)
            raw = read_regular(self.package / name, 2097152)
            need(exact_pin(pin(raw), row), "REVIEWED_SOURCE_FILE_PIN")
            pins[name] = pin(raw)
        required_names = {"collect_custody.py", "contract.json", "selection.json", "workflow.yml",
                          "parse_compact_manifest.js"}
        need(required_names.issubset(names), "CRITICAL_SOURCE_MANIFEST")
        need(exact_pin(pin(read_regular(Path(__file__).resolve(), 2097152)), pins["collect_custody.py"]),
             "CURRENT_PROGRAM_IDENTITY")
        workflow = read_regular(self.workspace / c["workflow_path"], 1048576)
        need(exact_pin(pin(workflow), pins["workflow.yml"]), "ACTUAL_WORKFLOW_IDENTITY")
        selection_raw = read_regular(self.package / "selection.json", 1048576)
        need(exact_pin(pin(selection_raw), c["selection"]), "SELECTION_CONTRACT_PIN")
        selection = decode_json(selection_raw)
        need(selection["member_count"] == len(selection["rows"]) == 43 and
             [r["role"] for r in selection["rows"]] == c["selection_roles"], "EXACT_CURRENT_SELECTION")
        need(len({r["member"] for r in selection["rows"]}) == 43, "SELECTION_MEMBER_UNIQUENESS")
        for row in selection["rows"]:
            need(bool(ROLE.fullmatch(row["role"])), "SELECTION_ROLE")
            relative_name(row["member"])
        need(number(dispatch["independent_review"]["bytes"]) and
             dispatch["independent_review"]["bytes"] <= self.bounds["metadata_response_bytes"],
             "INDEPENDENT_REVIEW_SIZE_BOUND")
        review_raw = self.git_blob(dispatch["independent_review"])
        review = decode_json(review_raw)
        expected_review = {
            "status": c["required_review_status"], "reviewed_commit": dispatch["reviewed_source_commit"],
            "source_manifest_sha256": dispatch["source_manifest_sha256"],
            "collector_sha256": pins["collect_custody.py"]["sha256"],
            "contract_sha256": pins["contract.json"]["sha256"],
            "selection_sha256": pins["selection.json"]["sha256"],
            "workflow_sha256": pins["workflow.yml"]["sha256"],
            "manifest_parser_sha256": pins["parse_compact_manifest.js"]["sha256"],
            "original_source_commit": ORIGINAL_SOURCE, "original_run_id": ORIGINAL_RUN,
            "original_job_id": ORIGINAL_JOB, "original_attempt": 1, "artifact_id": ARTIFACT_ID,
            "artifact_bytes": ORIGINAL_BYTES, "artifact_sha256": ORIGINAL_SHA,
            "old_log_scope_closed": True, "old_log_requests": 1, "old_raw_log_bodies": 0,
            "old_log_decoder_invocations": 0, "archive_requests_before_activation": 0,
            "archive_request_limit": 1, "selected_member_count": 43, "held_copy_before_zip": True,
            "blob_only_writes": True, "ref_writes": 0, "subject_calls": 0,
            "full_kernel_acceptance": False, "source_only": True}
        need(all(key in review and type(review[key]) is type(value) and review[key] == value
                 for key, value in expected_review.items()), "INDEPENDENT_CURRENT_REVIEW_FIELDS")
        reservation_raw = read_regular(self.package / "root_acquisition_reservation.json", 1048576)
        need(exact_pin(pin(reservation_raw), dispatch["root_reservation"]), "ROOT_RESERVATION_PIN")
        reservation = decode_json(reservation_raw)
        expected_reservation = {
            "schema": "p196.factored6.same_object_official1.artifact.root_once_reservation.v1",
            "status": "RESERVED_ONCE_FOR_FIRST_PUSH_RUN", "reviewed_source_commit": dispatch["reviewed_source_commit"],
            "artifact_id": ARTIFACT_ID, "artifact_sha256": ORIGINAL_SHA, "artifact_bytes": ORIGINAL_BYTES,
            "branch": c["branch"], "workflow_path": c["workflow_path"], "maximum_original_archive_requests": 1,
            "old_log_scope_closed": True, "old_log_requests": 1, "old_log_decoder_invocations": 0,
            "old_log_retries_allowed": 0, "compiler_calls": 0, "ref_writes_by_collector": 0}
        need(all(key in reservation and type(reservation[key]) is type(value) and reservation[key] == value
                 for key, value in expected_reservation.items()), "ROOT_ONCE_RESERVATION_FIELDS")
        commit = self.api_json(API_REPO + "/git/commits/" + self.commit)
        need(commit["sha"] == self.commit and [p["sha"] for p in commit["parents"]] ==
             [dispatch["reviewed_source_commit"]], "ACTUAL_CANDIDATE_SOLE_PARENT")
        current_run = self.api_json(API_REPO + "/actions/runs/" + str(self.run_id))
        need(current_run["id"] == self.run_id and current_run["head_sha"] == self.commit and
             current_run["run_attempt"] == 1 and current_run["event"] == "push" and
             current_run["head_branch"] == c["branch"] and current_run["path"] == c["workflow_path"] and
             current_run["repository"]["id"] == c["repository_id"], "EXACT_RECOVERY_RUN")
        jobs = self.api_json(API_REPO + "/actions/runs/" + str(self.run_id) + "/attempts/1/jobs?per_page=100")
        need(jobs["total_count"] == len(jobs["jobs"]) == 1, "ONE_RECOVERY_JOB")
        job = jobs["jobs"][0]
        need(job["name"] == "artifact-custody" and job["run_id"] == self.run_id and
             job["head_sha"] == self.commit and job["run_attempt"] == 1 and number(job["id"], 1),
             "EXACT_RECOVERY_JOB")
        listing = self.api_json(API_REPO + "/actions/runs?head_sha=" + self.commit + "&event=push&per_page=100")
        need(listing["total_count"] == len(listing["workflow_runs"]) == 1 and
             listing["workflow_runs"][0]["id"] == self.run_id, "ONE_SOURCE_RUN_NO_RETRY")
        original_run = self.api_json(API_REPO + "/actions/runs/" + str(ORIGINAL_RUN))
        o = c["original"]
        need(original_run["head_sha"] == ORIGINAL_SOURCE and original_run["run_attempt"] == 1 and
             original_run["id"] == ORIGINAL_RUN and original_run["event"] == o["event"] and
             original_run["path"] == o["workflow_path"] and original_run["head_branch"] == o["branch"] and
             original_run["status"] == "completed" and original_run["conclusion"] == o["conclusion"] and
             original_run["repository"]["id"] == c["repository_id"], "ORIGINAL_RUN_METADATA")
        original_jobs = self.api_json(API_REPO + "/actions/runs/" + str(ORIGINAL_RUN) + "/attempts/1/jobs?per_page=100")
        need(original_jobs["total_count"] == len(original_jobs["jobs"]) == 1, "ORIGINAL_SINGLE_JOB")
        original_job = original_jobs["jobs"][0]
        need(original_job["id"] == ORIGINAL_JOB and original_job["run_id"] == ORIGINAL_RUN and
             original_job["head_sha"] == ORIGINAL_SOURCE and original_job["run_attempt"] == 1 and
             original_job["status"] == "completed" and original_job["conclusion"] == o["conclusion"],
             "ORIGINAL_JOB_METADATA")
        artifact = self.api_json(API_REPO + "/actions/artifacts/" + str(ARTIFACT_ID))
        for key in ("id", "name", "size_in_bytes", "digest", "expired", "created_at", "expires_at"):
            need(type(artifact[key]) is type(c["artifact"][key]) and artifact[key] == c["artifact"][key],
                 "EXACT_ARTIFACT_METADATA")
        for key in ("id", "repository_id", "head_repository_id", "head_branch", "head_sha"):
            need(artifact["workflow_run"][key] == c["artifact"]["workflow_run"][key], "ARTIFACT_PROVIDER_ORIGIN")
        need(artifact["expired"] is False, "UNEXPIRED_ORIGINAL")
        self.state["recovery_job_id"] = job["id"]
        self.state["reviewed_source_commit"] = dispatch["reviewed_source_commit"]
        self.state["source_manifest_sha256"] = dispatch["source_manifest_sha256"]
        self.state["independent_review"] = dispatch["independent_review"]
        self.state["root_reservation"] = pin(reservation_raw)
        self.state["selection_sha256"] = pin(selection_raw)["sha256"]
        self.state["contract_sha256"] = pin(self.contract_raw)["sha256"]
        self.save()
        self.evidence("preflight", {"current_run": current_run, "current_jobs": jobs,
            "source_runs": listing, "candidate": commit, "original_run": original_run,
            "original_jobs": original_jobs, "artifact": artifact, "dispatch": dispatch,
            "reservation": reservation, "review": review, "semantic_status": "NOT_ASSESSED"})
        return selection

    def acquire(self):
        self.preflight()
        need(shutil.disk_usage(self.root).free >= self.bounds["free_disk_before_acquisition_bytes"],
             "DISK_BEFORE_ORIGINAL_REQUEST")
        need(self.state["archive_endpoint_requests"] == self.state["archive_body_requests"] == 0,
             "ORIGINAL_REQUEST_UNUSED")
        intent = {"schema": SCHEMA, "at": utc(), "artifact_id": ARTIFACT_ID,
            "source_commit": ORIGINAL_SOURCE, "run_id": ORIGINAL_RUN, "job_id": ORIGINAL_JOB,
            "expected_bytes": ORIGINAL_BYTES, "expected_sha256": ORIGINAL_SHA,
            "archive_endpoint_request_permanently_reserved": True, "retries_allowed": 0,
            "raw_before_zip": True, "original_log_scope_remains_closed": True}
        create_bytes(self.root / "held" / "acquisition_intent.json", json_bytes(intent))
        self.state["archive_endpoint_requests"] = 1
        self.state["original_archive_intake_permanently_closed"] = True
        self.save()
        response = self.http(API + API_REPO + "/actions/artifacts/" + str(ARTIFACT_ID) + "/zip",
                             allow_redirect=True)
        try:
            need(response.status == 302, "EXACT_ORIGINAL_REDIRECT")
            location = response.headers.get("Location")
            need(type(location) is str and len(location.encode("utf-8")) <= 16384, "REDIRECT_URL_BOUND")
        finally:
            response.close()
        redirect = urllib.parse.urlsplit(location)
        host = redirect.hostname or ""
        need(redirect.scheme == "https" and redirect.username is None and redirect.password is None and
             redirect.port in (None, 443) and not redirect.fragment, "REDIRECT_HTTPS")
        try:
            ipaddress.ip_address(host)
            raise CustodyError("REDIRECT_IP_LITERAL")
        except ValueError:
            pass
        azure = host.endswith(".blob.core.windows.net") and len(host) > len(".blob.core.windows.net")
        s3 = host.endswith(".s3.amazonaws.com") or (".s3." in host and host.endswith(".amazonaws.com"))
        need(azure or s3, "REDIRECT_STORAGE_HOST")
        self.state["archive_body_requests"] = 1
        self.state["redirect_storage_host"] = host
        self.save()
        partial = self.root / "held" / "original_artifact.zip.partial"
        count = 0
        digest = hashlib.sha256()
        start = time.monotonic()
        response = self.http(location, api=False)
        try:
            need(response.status == 200, "ARCHIVE_BODY_STATUS")
            length = response.headers.get("Content-Length")
            need(length is None or (length.isdigit() and int(length) == ORIGINAL_BYTES), "ARCHIVE_LENGTH_HEADER")
            fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0), 0o600)
            with os.fdopen(fd, "wb") as handle:
                while True:
                    need(time.monotonic() - start <= self.bounds["download_deadline_seconds"],
                         "ARCHIVE_DOWNLOAD_DEADLINE")
                    chunk = response.read(min(self.bounds["download_chunk_bytes"], ORIGINAL_BYTES - count + 1))
                    need(time.monotonic() - start <= self.bounds["download_deadline_seconds"],
                         "ARCHIVE_DOWNLOAD_DEADLINE_AFTER_READ")
                    if not chunk:
                        break
                    next_count = count + len(chunk)
                    need(next_count <= ORIGINAL_BYTES and next_count <= self.bounds["maximum_archive_bytes"],
                         "ARCHIVE_SIZE_CAP")
                    handle.write(chunk)
                    digest.update(chunk)
                    count = next_count
                handle.flush()
                os.fsync(handle.fileno())
        finally:
            response.close()
            self.state["archive_bytes_staged"] = count
            self.state["archive_staged_sha256"] = digest.hexdigest()
            self.state["download_milliseconds"] = int((time.monotonic() - start) * 1000)
            self.save()
        need(count == ORIGINAL_BYTES and digest.hexdigest() == ORIGINAL_SHA, "WHOLE_ARCHIVE_IDENTITY")
        final = self.root / "held" / "original_artifact.zip"
        os.rename(partial, final)
        os.chmod(final, 0o400)
        receipt = {"schema": SCHEMA, "status": "WHOLE_ORIGINAL_ARCHIVE_STAGED_NO_ZIP_INSPECTION",
            "original_artifact_id": ARTIFACT_ID, "bytes": count, "sha256": digest.hexdigest(),
            "original_source_commit": ORIGINAL_SOURCE, "original_run_id": ORIGINAL_RUN,
            "original_job_id": ORIGINAL_JOB, "original_attempt": 1,
            "original_archive_is_Git_resident": False, "archive_endpoint_requests": 1,
            "archive_body_requests": 1, "archive_directory_inspections": 0,
            "selected_member_open_calls": 0, "held_copy_verified": False, "at": utc()}
        create_bytes(self.root / "held" / "acquisition_receipt.json", json_bytes(receipt))
        self.state["acquisition_complete"] = True
        self.state["acquisition_receipt"] = pin(json_bytes(receipt))
        self.save()

    def seal(self):
        need(self.state["acquisition_complete"] is True and self.state["archive_directory_inspections"] == 0,
             "COMPLETE_UNINSPECTED_ORIGINAL")
        receipt_raw = read_regular(self.root / "held" / "acquisition_receipt.json", 1048576)
        need(exact_pin(pin(receipt_raw), self.state["acquisition_receipt"]), "LOCAL_ACQUISITION_RECEIPT")
        held_id = os.environ.get("HELD_ARTIFACT_ID", "")
        held_digest = os.environ.get("HELD_ARTIFACT_DIGEST", "")
        need(held_id.isdigit() and int(held_id) != ARTIFACT_ID and bool(HEX64.fullmatch(held_digest)),
             "UPLOAD_ACTION_OUTPUTS")
        artifact = self.api_json(API_REPO + "/actions/artifacts/" + held_id)
        expected_name = self.contract["held_copy"]["name_prefix"] + "-" + str(self.run_id) + "-1"
        need(artifact["id"] == int(held_id) and artifact["name"] == expected_name and
             artifact["digest"] == "sha256:" + held_digest and artifact["expired"] is False and
             ORIGINAL_BYTES <= artifact["size_in_bytes"] <=
             ORIGINAL_BYTES + self.bounds["held_container_overhead_bytes"], "HELD_ARTIFACT_METADATA")
        run = artifact["workflow_run"]
        need(run["id"] == self.run_id and run["head_sha"] == self.commit and
             run["repository_id"] == self.contract["repository_id"] and
             run["head_repository_id"] == self.contract["repository_id"] and
             run["head_branch"] == self.contract["branch"], "HELD_ARTIFACT_ORIGIN")
        created = datetime.datetime.fromisoformat(artifact["created_at"].replace("Z", "+00:00"))
        expires = datetime.datetime.fromisoformat(artifact["expires_at"].replace("Z", "+00:00"))
        need(expires > created and expires - created >= datetime.timedelta(days=self.contract["held_copy"]["minimum_verified_retention_days"]), "HELD_RETENTION_MINIMUM")
        seal = {"schema": SCHEMA, "status": "DURABLE_HELD_CONTAINER_VERIFIED_BEFORE_ZIP",
            "held_artifact": artifact, "original_archive_member": "original_artifact.zip",
            "original_archive_bytes": ORIGINAL_BYTES, "original_archive_sha256": ORIGINAL_SHA,
            "acquisition_receipt": self.state["acquisition_receipt"],
            "container_digest_is_not_original_archive_digest": True,
            "whole_archive_in_Git": False, "at": utc()}
        self.evidence("held_copy_seal", seal)
        self.state["held_artifact"] = artifact
        self.state["held_copy_verified"] = True
        self.save()

    def open_archive(self):
        need(self.state["held_copy_verified"] is True and self.state["acquisition_complete"] is True and
             self.state["archive_directory_inspections"] == 0, "HOLD_BEFORE_SINGLE_DIRECTORY_READ")
        path = self.root / "held" / "original_artifact.zip"
        st = path.lstat()
        need(stat.S_ISREG(st.st_mode) and not path.is_symlink() and st.st_size == ORIGINAL_BYTES,
             "HELD_ORIGINAL_FILE")
        fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
        handle = os.fdopen(fd, "rb")
        digest = hashlib.sha256()
        while True:
            chunk = handle.read(self.bounds["download_chunk_bytes"])
            if not chunk:
                break
            digest.update(chunk)
        need(digest.hexdigest() == ORIGINAL_SHA, "HELD_RAW_UNCHANGED_BEFORE_ZIP")
        self.state["archive_directory_inspections"] = 1
        self.save()
        end_size = min(ORIGINAL_BYTES, 65557)
        handle.seek(ORIGINAL_BYTES - end_size)
        tail = handle.read(end_size)
        marker = tail.rfind(b"PK\x05\x06")
        need(marker >= 0 and marker + 22 <= len(tail), "ZIP_EOCD_PRESENT")
        fields = struct.unpack("<4s4H2LH", tail[marker:marker + 22])
        _, disk, cd_disk, disk_entries, entries, cd_size, cd_offset, comment = fields
        eocd_offset = ORIGINAL_BYTES - end_size + marker
        need(marker + 22 + comment == len(tail) and disk == cd_disk == 0, "ZIP_EOCD_CANONICAL")
        metadata_start = eocd_offset
        if entries == 65535 or cd_size == 0xffffffff or cd_offset == 0xffffffff:
            need(eocd_offset >= 20, "ZIP64_LOCATOR_OFFSET")
            handle.seek(eocd_offset - 20)
            locator = handle.read(20)
            signature, zip_disk, zip_offset, disks = struct.unpack("<4sLQL", locator)
            need(signature == b"PK\x06\x07" and zip_disk == 0 and disks == 1, "ZIP64_SINGLE_DISK")
            handle.seek(zip_offset)
            fixed = handle.read(56)
            need(len(fixed) == 56, "ZIP64_FIXED_SIZE")
            z = struct.unpack("<4sQ2H2L4Q", fixed)
            need(z[0] == b"PK\x06\x06" and 44 <= z[1] <= 1024 and z[4] == z[5] == 0 and
                 z[6] == z[7] and zip_offset + 12 + z[1] == eocd_offset - 20, "ZIP64_CANONICAL")
            entries, cd_size, cd_offset = z[7], z[8], z[9]
            metadata_start = zip_offset
        else:
            need(disk_entries == entries, "ZIP_SINGLE_DISK")
        need(0 <= entries <= self.bounds["central_directory_entries"] and
             0 <= cd_size <= self.bounds["central_directory_bytes"] and
             0 <= cd_offset and cd_offset + cd_size == metadata_start, "ZIP_DIRECTORY_BOUND")
        archive = zipfile.ZipFile(handle, mode="r", allowZip64=True)
        infos = archive.infolist()
        need(len(infos) == entries, "ZIP_DIRECTORY_ENTRY_COUNT")
        by_name = {}
        case_names = set()
        total = 0
        for info in infos:
            need(info.orig_filename == info.filename, "ZIP_NO_NUL_TRUNCATION")
            name = relative_name(info.filename, allow_directory=info.is_dir())
            need(name not in by_name and name.casefold() not in case_names, "ZIP_DUPLICATE_OR_CASE_ALIAS")
            by_name[name] = info
            case_names.add(name.casefold())
            mode = info.external_attr >> 16
            kind = stat.S_IFMT(mode)
            need(kind not in (stat.S_IFLNK, stat.S_IFCHR, stat.S_IFBLK, stat.S_IFIFO, stat.S_IFSOCK),
                 "ZIP_NONREGULAR_METADATA")
            need(not info.flag_bits & 1 and 0 <= info.header_offset < cd_offset, "ZIP_ENCRYPTION_OR_OFFSET")
            need(number(info.file_size) and number(info.compress_size) and
                 info.compress_size <= ORIGINAL_BYTES, "ZIP_DIRECTORY_SIZES")
            total += info.file_size
            need(total <= self.bounds["maximum_directory_uncompressed_total_bytes"], "ZIP_DIRECTORY_TOTAL_BOUND")
        self.evidence("archive_directory", {"schema": SCHEMA, "entries": entries, "central_directory_bytes": cd_size,
            "central_directory_offset": cd_offset, "declared_total_uncompressed_bytes": total,
            "all_names_safe_and_unique": True, "historical_payloads_opened": 0,
            "selected_payloads_opened": 0, "note": "Directory metadata only; no historic payload inspection."})
        return handle, archive, by_name

    def publish_member(self, raw, expected, published):
        identity = pin(raw)
        if expected is not None:
            need(exact_pin(identity, expected), "KNOWN_CURRENT_MEMBER_PIN")
        if identity["git_blob"] in published:
            need(published[identity["git_blob"]] == identity, "SAME_GIT_BLOB_IDENTITY")
            return identity, "REUSED_EXACT_BLOB_FROM_THIS_EXECUTION"
        response = self.api_json(API_REPO + "/git/blobs",
                                 body={"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")})
        need(response.get("sha") == identity["git_blob"], "CREATED_GIT_BLOB_IDENTITY")
        checked = self.git_blob(identity, publication_readback=True)
        need(checked == raw, "CREATED_BLOB_RAW_READBACK")
        published[identity["git_blob"]] = identity
        return identity, "IMMUTABLE_BLOB_CREATED_AND_EXACT_READBACK"

    def select_publish(self):
        selection_raw = read_regular(self.package / "selection.json", 1048576)
        need(pin(selection_raw)["sha256"] == self.state["selection_sha256"], "SAME_FROZEN_SELECTION")
        selection = decode_json(selection_raw)
        handle, archive, names = self.open_archive()
        rows = []
        total = 0
        declared = 0
        published = {}
        self.state["member_records"] = rows
        (self.root / "selected").mkdir(mode=0o700)
        try:
            for row in selection["rows"]:
                info = names.get(row["member"])
                if info is None:
                    need(row["required"] is False, "MISSING_REQUIRED_CURRENT_SOURCE_MEMBER")
                    continue
                need(not info.is_dir() and stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG) and
                     info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                     "SELECTED_MEMBER_REGULAR_SUPPORTED")
                need(info.file_size <= self.bounds["selected_member_bytes"] and
                     info.file_size <= max(1, info.compress_size) * self.bounds["maximum_compression_ratio"],
                     "SELECTED_MEMBER_SIZE_RATIO")
                declared += info.file_size
                need(declared <= self.bounds["selected_total_bytes"], "SELECTED_DECLARED_TOTAL")
            for row in selection["rows"]:
                record = {"role": row["role"], "member": row["member"], "required": row["required"],
                          "status": "NOT_READ", "identity": None, "publication": None}
                rows.append(record)
                self.save()
                info = names.get(row["member"])
                if info is None:
                    record["status"] = "ABSENT_EXACT_MEMBER"
                    self.save()
                    continue
                self.state["selected_member_open_calls"] += 1
                record["status"] = "MEMBER_READ_RESERVED"
                self.save()
                with archive.open(info, "r") as member:
                    raw = member.read(self.bounds["selected_member_bytes"] + 1)
                need(len(raw) == info.file_size and len(raw) <= self.bounds["selected_member_bytes"],
                     "SELECTED_ACTUAL_SIZE_AND_CRC")
                total += len(raw)
                need(total <= self.bounds["selected_total_bytes"], "SELECTED_ACTUAL_TOTAL")
                identity = pin(raw)
                if row["expected"] is not None:
                    need(exact_pin(identity, row["expected"]), "CURRENT_SOURCE_BYTES_FROM_ARCHIVE")
                create_bytes(self.root / "selected" / (row["role"] + ".raw"), raw)
                record["status"] = "RAW_SELECTED_STAGED"
                record["identity"] = identity
                self.state["selected_raw_total_bytes"] = total
                self.save()
                identity, publication = self.publish_member(raw, row["expected"], published)
                record["publication"] = publication
                record["status"] = "PRESENT_RAW_BLOB_EXACT"
                self.save()
            self.state["selected_raw_total_bytes"] = total
            self.state["selection_complete"] = len(rows) == len(selection["rows"])
            self.state["publication_complete"] = all(r["status"] in ("PRESENT_RAW_BLOB_EXACT", "ABSENT_EXACT_MEMBER")
                                                       for r in rows)
            need(self.state["selection_complete"] and self.state["publication_complete"], "ALL_CURRENT_MEMBERS_ACCOUNTED")
            self.save()
        finally:
            archive.close()
            handle.close()

    def report(self):
        counters = {key: self.state.get(key, 0) for key in (
            "archive_endpoint_requests", "archive_body_requests", "archive_directory_inspections",
            "selected_member_open_calls", "metadata_requests", "blob_posts", "blob_readbacks",
            "original_job_log_requests", "old_stdout_decoder_invocations", "subject_calls",
            "compiler_calls", "kernel_calls", "solver_calls", "ref_writes", "tree_writes", "commit_writes")}
        success = (self.state.get("publication_complete") is True and
                   self.state.get("held_copy_verified") is True and not self.state.get("failure"))
        result = {"schema": SCHEMA, "kind": MANIFEST_KIND,
            "status": "CUSTODY_ONLY_SELECTED_RAW_BLOBS_PUBLISHED" if success else "INCOMPLETE_CUSTODY_REQUIRES_REVIEW",
            "original": self.contract["original"], "artifact": self.contract["artifact"],
            "old_log_scope": self.contract["closed_log_scope"],
            "recovery_actual": {"source_commit": self.commit, "run_id": self.run_id,
                               "job_id": self.state.get("recovery_job_id"), "attempt": 1},
            "reviewed_source_commit": self.state.get("reviewed_source_commit"),
            "source_manifest_sha256": self.state.get("source_manifest_sha256"),
            "contract": pin(self.contract_raw), "selection": self.contract["selection"],
            "held_artifact": self.state.get("held_artifact"),
            "held_original_member": "original_artifact.zip" if self.state.get("held_copy_verified") else None,
            "whole_original_archive_in_Git": False,
            "counters": counters, "member_records": self.state.get("member_records", []),
            "selected_raw_total_bytes": self.state.get("selected_raw_total_bytes"),
            "acquisition_complete": self.state.get("acquisition_complete") is True,
            "held_copy_verified": self.state.get("held_copy_verified") is True,
            "selection_complete": self.state.get("selection_complete") is True,
            "publication_complete": self.state.get("publication_complete") is True,
            "failure": self.state.get("failure"), "semantic_review": "NOT_PERFORMED",
            "actual_compiler_status": None, "actual_target_object_acceptance": None,
            "full_kernel_acceptance": False, "P196": "UNRESOLVED"}
        raw = json_bytes(result)
        need(len(raw) <= self.bounds["compact_manifest_bytes"], "COMPACT_MANIFEST_BOUND")
        create_bytes(self.root / "compact_manifest.json", raw)
        self.evidence("terminal_manifest_identity", pin(raw))
        sys.stdout.write(raw.decode("ascii"))
        return 0 if success else 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("phase", choices=("acquire", "seal", "select-publish", "report"))
    parser.add_argument("--package", type=Path, required=True)
    args = parser.parse_args()
    custody = None
    try:
        custody = Custody(args.package, args.phase)
        if args.phase == "acquire":
            custody.acquire()
        elif args.phase == "seal":
            custody.seal()
        elif args.phase == "select-publish":
            custody.select_publish()
        else:
            return custody.report()
        return 0
    except BaseException as error:
        if custody is not None:
            custody.state["failure"] = {"phase": args.phase, "at": utc(), **redacted_error(error),
                "automatic_retries": 0, "original_acquisition_must_not_repeat": True}
            custody.save()
            path = custody.root / "evidence" / ("failure_" + args.phase.replace("-", "_") + ".json")
            if not path.exists():
                create_bytes(path, json_bytes(custody.state["failure"]))
        sys.stderr.write("Custody phase incomplete; retained journals contain redacted metadata. No retry is authorized.\n")
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
