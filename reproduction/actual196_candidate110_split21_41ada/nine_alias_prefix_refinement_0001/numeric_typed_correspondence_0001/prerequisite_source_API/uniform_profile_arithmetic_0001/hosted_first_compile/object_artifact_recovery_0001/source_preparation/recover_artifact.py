#!/usr/bin/env python3
"""Inert reviewed-source archive custody; never evaluates recovered role data."""
import argparse
import base64
import hashlib
import json
import os
import re
import shutil
import stat
import struct
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path

CONTRACT_SHA256 = "a524c16bdd5d03175c377390ce06ad1d147e988ca464a6dc1b60260cca8ffe21"
REPOSITORY = "taco-jpg/p196-algorithm"
API_ROOT = "https://api.github.com/repos/" + REPOSITORY
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")

class RecoveryError(Exception):
    pass

def require(condition, code):
    if not condition:
        raise RecoveryError(code)

def no_number(_):
    raise RecoveryError("NON_INTEGER_JSON_NUMBER")

def pairs_unique(pairs):
    out = {}
    for key, value in pairs:
        require(key not in out, "DUPLICATE_JSON_KEY")
        out[key] = value
    return out

def own_json(raw):
    return json.loads(raw.decode("utf-8", "strict"), object_pairs_hook=pairs_unique,
                      parse_float=no_number, parse_constant=no_number)

def json_bytes(data):
    return (json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False,
                       allow_nan=False) + "\n").encode("utf-8")

def pin_bytes(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii")
                                     + b"\0" + raw).hexdigest()}

def same_pin(raw, expected):
    actual = pin_bytes(raw)
    require(all(actual[k] == expected[k] for k in ("bytes", "sha256", "git_blob")),
            "WHOLE_RAW_IDENTITY_MISMATCH")
    return actual

def integer(value, minimum=0):
    return type(value) is int and value >= minimum

def relative_path(name):
    require(isinstance(name, str) and name and not name.startswith("/")
            and "\\" not in name and ":" not in name
            and all(ord(c) >= 32 and ord(c) != 127 for c in name),
            "UNSAFE_RELATIVE_PATH")
    require(unicodedata.normalize("NFC", name) == name, "NONCANONICAL_PATH")
    require(all(p not in ("", ".", "..") for p in name.split("/")),
            "TRAVERSAL_OR_EMPTY_COMPONENT")
    return name

def atomic_raw(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".next")
    with temporary.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class Recovery:
    def __init__(self, package, custody):
        self.package = Path(package).resolve(strict=True)
        self.custody = Path(custody)
        require(not self.custody.exists(), "CUSTODY_DIRECTORY_ALREADY_EXISTS")
        self.custody.mkdir(parents=True, exist_ok=False)
        self.started = time.monotonic()
        self.contract = None
        self.support = {}
        self.parts = {}
        self.role_rows = []
        self.publication_authorized = False
        self.publication_started = False
        self.result = None
        self.failure = None
        self.state = {
            "schema": "p196.uniform_profile_arithmetic_data0001.object_artifact_recovery.journal.v1",
            "phase": "LOCAL_PREFLIGHT", "archive_api_requests": 0,
            "signed_archive_requests": 0, "archive_verified": False,
            "ZIP_member_content_opens": 0, "role_JSON_parses": 0,
            "subject_calls": 0, "original_requests": 0, "decoder_calls": 0,
            "ref_calls": 0, "tree_create_calls": 0, "commit_create_calls": 0,
            "api_calls": [], "attempt_retry_limit": 0,
            "unknown_outcomes_closed": True
        }
        self.save_state()

    def budget(self):
        limit = 1800 if self.contract is None else self.contract["limits"]["wall_seconds"]
        require(time.monotonic() - self.started <= limit, "RECOVERY_WALL_LIMIT")

    def save_state(self):
        self.state["elapsed_milliseconds"] = int((time.monotonic() - self.started) * 1000)
        atomic_raw(self.custody / "state.json", json_bytes(self.state))

    def save(self, name, raw, support=True):
        relative_path(name)
        maximum = 16777216 if self.contract is None else self.contract["limits"]["metadata_file_bytes"]
        require(len(raw) <= maximum, "LOCAL_METADATA_LIMIT")
        target = self.custody / name
        require(not target.exists(), "CUSTODY_FILE_ALREADY_EXISTS")
        atomic_raw(target, raw)
        if support:
            self.support[name] = target
        return pin_bytes(raw)

    def save_json(self, name, data, support=True):
        return self.save(name, json_bytes(data), support)

    def local_file(self, name, expected=None):
        relative_path(name)
        path = self.package / name
        require(path.is_file() and not path.is_symlink(), "SOURCE_FILE_MISSING_OR_LINK")
        require(path.resolve().is_relative_to(self.package), "SOURCE_PATH_ESCAPES_PACKAGE")
        raw = path.read_bytes()
        require(len(raw) <= 16777216, "SOURCE_FILE_LIMIT")
        if expected is not None:
            same_pin(raw, expected)
        return raw

    def api(self, method, suffix, label, payload=None, absent_ok=False, support=True):
        self.budget()
        relative_path(label)
        require(method in ("GET", "POST"), "HTTP_METHOD_FORBIDDEN")
        if method == "GET":
            require(suffix in self.get_paths or re.fullmatch(r"/git/blobs/[0-9a-f]{40}", suffix)
                    and suffix[11:] in self.created_blobs, "GET_ENDPOINT_NOT_ALLOWED")
        else:
            require(self.publication_authorized, "PUBLICATION_NOT_AUTHORIZED")
            require(suffix in ("/git/blobs", "/git/trees", "/git/commits"),
                    "POST_ENDPOINT_NOT_ALLOWED")
        require(len(self.state["api_calls"]) < self.contract["limits"]["api_requests"],
                "API_REQUEST_LIMIT")
        call = {"number": len(self.state["api_calls"]) + 1, "method": method,
                "suffix": suffix, "label": label, "outcome": "INTENT_SAVED_NO_RETRY"}
        self.state["api_calls"].append(call)
        self.save_state()
        headers = {"Authorization": "Bearer " + self.token,
                   "Accept": "application/vnd.github+json",
                   "X-GitHub-Api-Version": self.contract["publication"]["api_version"],
                   "User-Agent": "p196-exact-artifact-custody"}
        body = None if payload is None else json_bytes(payload)
        request = urllib.request.Request(API_ROOT + suffix, data=body, headers=headers, method=method)
        try:
            response = self.opener.open(request, timeout=self.contract["limits"]["request_timeout_seconds"])
        except urllib.error.HTTPError as error:
            code = error.code
            error.close()
            call["outcome"] = "HTTP_" + str(code)
            self.save_state()
            if absent_ok and code == 404:
                self.save_json("api/" + label + ".json", {"http_status": 404, "suffix": suffix}, support)
                return None
            raise RecoveryError("API_HTTP_" + str(code))
        except Exception:
            call["outcome"] = "UNKNOWN_TRANSPORT_CLOSED"
            self.save_state()
            raise RecoveryError("API_TRANSPORT_UNKNOWN_CLOSED")
        with response:
            require(response.status == (201 if method == "POST" else 200), "API_STATUS_MISMATCH")
            maximum = self.contract["limits"]["metadata_response_bytes"]
            raw = response.read(maximum + 1)
            require(len(raw) <= maximum, "API_RESPONSE_LIMIT")
        self.save("api/" + label + ".json", raw, support)
        call["outcome"] = "COMPLETE_RAW_RESPONSE_SAVED"
        call["response"] = pin_bytes(raw)
        self.save_state()
        return own_json(raw)

    def local_preflight(self):
        raw = self.local_file("recovery_contract.json")
        require(hashlib.sha256(raw).hexdigest() == CONTRACT_SHA256, "CONTRACT_SHA256_MISMATCH")
        self.contract = own_json(raw)
        c = self.contract
        require(c["schema"] == "p196.uniform_profile_arithmetic_data0001.object_artifact_recovery.contract.v1"
                and c["repository"] == REPOSITORY, "CONTRACT_SCHEMA_OR_REPOSITORY")
        self.save("source/recovery_contract.json", raw)
        self.mapping = own_json(self.local_file("role_mapping.json", c["role_mapping"]))
        inherited = own_json(self.local_file(c["integration_contract"]["path"], c["integration_contract"]))
        require(inherited["role_count"] == 1 and len(inherited["roles"]) == 1
                and self.mapping["role_count"] == 1 and len(self.mapping["rows"]) == 1,
                "ROLE_CARDINALITY")
        require(self.mapping["documented_archive_root"] == "/", "ARCHIVE_ROOT_NOT_DOCUMENTED")
        for index, (row, original) in enumerate(zip(self.mapping["rows"], inherited["roles"]), 1):
            require(row["index"] == index and row["role"] == original["role"]
                    and row["source_absolute_path"] == original["path"]
                    and row["archive_member"] == original["path"][1:]
                    and original["path"].startswith("/")
                    and row["original_stdout_cap"] == original["cap"], "EXACT_ROLE_MAPPING")
            relative_path(row["archive_member"])
            require(re.fullmatch(r"[A-Za-z0-9_]+", row["role"]) is not None, "ROLE_NAME")
        require(len({x["role"] for x in self.mapping["rows"]}) == 1
                and len({x["archive_member"] for x in self.mapping["rows"]}) == 1,
                "DUPLICATE_ROLE_MAPPING")
        expected = c["object"]
        require(inherited["expected_object"] == expected
                and expected["role"] == self.mapping["rows"][0]["role"]
                and expected["path"] == self.mapping["rows"][0]["source_absolute_path"]
                and expected["bytes"] == self.mapping["rows"][0]["expected_bytes"]
                and expected["sha256"] == self.mapping["rows"][0]["expected_sha256"]
                and 0 < expected["bytes"] <= c["limits"]["role_bytes"] == 16777216
                and c["limits"]["role_count"] == 1, "EXACT_SINGLE_OBJECT_CONTRACT")
        for key in ("role_mapping", "integration_contract", "origin_workflow", "disposition",
                    "compiler_receipt", "object_binding_receipt", "kernel_receipt",
                    "axiom_receipt", "origin_manifest"):
            pin = c[key]
            self.save("source/" + key + ".raw", self.local_file(pin["path"], pin))
        activation_raw = self.local_file("activation.json")
        a = own_json(activation_raw)
        require(a["schema"] == c["activation"]["schema"] and a["authorized"] is True,
                "ACTIVATION_NOT_AUTHORIZED")
        require(HEX40.fullmatch(a["reviewed_source_commit"]) is not None
                and HEX40.fullmatch(a["reviewed_source_tree"]) is not None, "SOURCE_GIT_IDENTITY")
        same_pin(raw, a["contract"])
        self.activation = a
        self.save("source/activation.json", activation_raw)
        manifest_raw = self.local_file("source_manifest.json", a["source_manifest"])
        manifest = own_json(manifest_raw)
        require(manifest["schema"] == "p196.uniform_profile_arithmetic_data0001.object_artifact_recovery.source_manifest.v1",
                "SOURCE_MANIFEST_SCHEMA")
        paths = [row["path"] for row in manifest["files"]]
        require(len(paths) == len(set(paths)) and "recover_artifact.py" in paths
                and "workflow.yml.draft" in paths and "recovery_contract.json" in paths
                and "role_mapping.json" in paths, "SOURCE_MANIFEST_PATHS")
        for row in manifest["files"]:
            self.local_file(row["path"], row)
        same_pin(self.local_file("recover_artifact.py"), a["script"])
        require(Path(__file__).resolve() == self.package / "recover_artifact.py",
                "EXECUTING_SCRIPT_PATH")
        self.save("source/source_manifest.json", manifest_raw)
        names = [
            ("independent_source_review.json", "independent_review", "independent_status"),
            ("Root_recovery_adoption.json", "root_adoption", "root_status"),
            ("Root_recovery_reservation.json", "reservation", "reservation_status")
        ]
        approvals = {}
        for filename, key, status_key in names:
            review_raw = self.local_file(filename, a[key])
            record = own_json(review_raw)
            require(record["status"] == c["activation"][status_key]
                    and record["subject_source_commit"] == a["reviewed_source_commit"]
                    and record["contract"] == a["contract"]
                    and record["artifact_id"] == c["artifact"]["id"]
                    and record["origin_source_commit"] == c["origin"]["source_commit"]
                    and record["origin_run_id"] == c["origin"]["run_id"]
                    and record["role_count"] == 1, "CURRENT_APPROVAL_BINDING")
            approvals[key] = record
            self.save("source/" + filename, review_raw)
        independent = approvals["independent_review"]
        require(independent["source_only"] is True and independent["execution_authorized"] is False,
                "INDEPENDENT_REVIEW_SCOPE")
        root = approvals["root_adoption"]
        require(root["independent_review"] == a["independent_review"]
                and root["source_review_accepted"] is True, "ROOT_REVIEW_ADOPTION")
        reservation = approvals["reservation"]
        require(reservation["root_adoption"] == a["root_adoption"]
                and reservation["execution_authorized"] is True
                and reservation["archive_api_requests"] == 1
                and reservation["signed_archive_requests"] == 1
                and reservation["retries"] == 0 and reservation["commit_create_limit"] == 1
                and reservation["subject_calls"] == 0 and reservation["ref_calls"] == 0
                and reservation["old_original_permanently_closed"] is True,
                "RESERVATION_LIMITS")
        require(reservation["branch"] == c["branch"]
                and reservation["workflow_path"] == c["workflow_path"]
                and reservation["run_attempt"] == 1, "RESERVATION_SCOPE")
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
                and os.environ.get("GITHUB_EVENT_NAME") == "push"
                and os.environ.get("GITHUB_REF") == "refs/heads/" + c["branch"]
                and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "RECOVERY_ENVIRONMENT")
        workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
        require(str(workspace) == c["expected_workspace"]
                and self.package == workspace / c["package"], "RECOVERY_WORKSPACE")
        workflow = workspace / c["workflow_path"]
        require(workflow.is_file() and not workflow.is_symlink(), "ACTUAL_WORKFLOW_MISSING")
        workflow_raw = workflow.read_bytes()
        same_pin(workflow_raw, a["workflow"])
        require(workflow_raw == self.local_file("workflow.yml.draft"), "WORKFLOW_DRAFT_NOT_EXACT")
        self.save("source/actual_workflow.yml", workflow_raw)
        self.candidate = os.environ["GITHUB_SHA"]
        require(HEX40.fullmatch(self.candidate) is not None, "CANDIDATE_SHA")
        run_text = os.environ["GITHUB_RUN_ID"]
        require(re.fullmatch(r"[1-9][0-9]*", run_text) is not None, "RECOVERY_RUN_ID")
        self.run_id = int(run_text)
        require(self.run_id != c["origin"]["run_id"], "RECOVERY_IS_DISTINCT_RUN")
        self.token = os.environ.get("GITHUB_TOKEN", "")
        require(20 <= len(self.token) <= 4096 and "\n" not in self.token
                and "\r" not in self.token, "TOKEN_UNAVAILABLE")
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        self.created_blobs = set()
        origin = c["origin"]
        self.results_absence_suffix = "/contents/" + c["results_prefix"] + "?ref=" + self.candidate
        self.head_runs_suffix = "/actions/runs?head_sha=" + self.candidate + "&event=push&per_page=100"
        self.get_paths = {
            "/git/commits/" + self.candidate, "/git/commits/" + a["reviewed_source_commit"],
            "/actions/runs/" + str(self.run_id),
            "/actions/runs/" + str(self.run_id) + "/attempts/1/jobs?per_page=100",
            "/actions/runs/" + str(origin["run_id"]),
            "/actions/jobs/" + str(origin["job_id"]),
            "/actions/artifacts/" + str(c["artifact"]["id"]),
            self.results_absence_suffix, self.head_runs_suffix
        }
        require(shutil.disk_usage(self.custody).free >= c["limits"]["minimum_free_disk_bytes"],
                "INSUFFICIENT_LOCAL_CUSTODY_SPACE")
        self.state["phase"] = "LOCAL_PREFLIGHT_BOUND"
        self.save_state()

    def provider_preflight(self):
        c, a = self.contract, self.activation
        origin = c["origin"]
        source = self.api("GET", "/git/commits/" + a["reviewed_source_commit"], "reviewed_source_commit")
        require(source["sha"] == a["reviewed_source_commit"]
                and source["tree"]["sha"] == a["reviewed_source_tree"], "REVIEWED_SOURCE_TREE")
        candidate = self.api("GET", "/git/commits/" + self.candidate, "recovery_candidate")
        require(candidate["sha"] == self.candidate
                and [p["sha"] for p in candidate["parents"]] == [a["reviewed_source_commit"]],
                "RECOVERY_CANDIDATE_SOLE_PARENT")
        self.candidate_tree = candidate["tree"]["sha"]
        require(HEX40.fullmatch(self.candidate_tree) is not None, "RECOVERY_TREE")
        run = self.api("GET", "/actions/runs/" + str(self.run_id), "recovery_run")
        require(run["id"] == self.run_id and run["head_sha"] == self.candidate
                and run["head_branch"] == c["branch"] and run["event"] == "push"
                and run["run_attempt"] == 1 and run["path"] == c["workflow_path"]
                and run["repository"]["full_name"] == REPOSITORY
                and run["repository"]["id"] == c["repository_id"]
                and run["head_repository"]["id"] == c["repository_id"], "RECOVERY_RUN_BINDING")
        listing = self.api("GET", self.head_runs_suffix, "unique_head_push_run")
        require(listing["total_count"] == 1 and len(listing["workflow_runs"]) == 1
                and listing["workflow_runs"][0]["id"] == self.run_id
                and listing["workflow_runs"][0]["head_sha"] == self.candidate,
                "RECOVERY_HEAD_RUN_NOT_UNIQUE")
        jobs = self.api("GET", "/actions/runs/" + str(self.run_id) + "/attempts/1/jobs?per_page=100",
                        "recovery_attempt_jobs")
        require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "RECOVERY_SINGLE_JOB")
        job = jobs["jobs"][0]
        require(integer(job["id"], 1) and job["run_id"] == self.run_id
                and job["run_attempt"] == 1 and job["head_sha"] == self.candidate
                and job["name"] == c["workflow_job"]
                and job["status"] == "in_progress", "RECOVERY_JOB_BINDING")
        self.actual = {"source_commit": self.candidate, "source_tree": self.candidate_tree,
                       "source_parent": a["reviewed_source_commit"], "run_id": self.run_id,
                       "job_id": job["id"], "run_attempt": 1, "event": "push",
                       "branch": c["branch"], "workflow_path": c["workflow_path"]}
        self.save_json("metadata/actual_recovery_tuple.json", self.actual)
        old_run = self.api("GET", "/actions/runs/" + str(origin["run_id"]), "origin_run")
        require(old_run["id"] == origin["run_id"]
                and old_run["head_sha"] == origin["source_commit"]
                and old_run["head_branch"] == origin["branch"]
                and old_run["path"] == origin["workflow_path"]
                and old_run["run_attempt"] == 1 and old_run["event"] == "push"
                and old_run["status"] == "completed"
                and old_run["conclusion"] == origin["provider_conclusion"]
                and old_run["repository"]["id"] == c["repository_id"]
                and old_run["head_repository"]["id"] == c["repository_id"], "ORIGIN_RUN_BINDING")
        old_job = self.api("GET", "/actions/jobs/" + str(origin["job_id"]), "origin_job")
        require(old_job["id"] == origin["job_id"] and old_job["run_id"] == origin["run_id"]
                and old_job["run_attempt"] == 1 and old_job["head_sha"] == origin["source_commit"]
                and old_job["status"] == "completed"
                and old_job["conclusion"] == origin["provider_job_conclusion"], "ORIGIN_JOB_BINDING")
        artifact = self.api("GET", "/actions/artifacts/" + str(c["artifact"]["id"]), "origin_artifact")
        frozen = c["artifact"]
        require(all(artifact[key] == frozen[key] for key in
                    ("id", "name", "size_in_bytes", "digest", "archive_download_url"))
                and artifact["expired"] is False, "EXACT_ARTIFACT_BINDING")
        arun = artifact["workflow_run"]
        require(arun["id"] == origin["run_id"]
                and arun["head_sha"] == origin["source_commit"]
                and arun["head_branch"] == origin["branch"]
                and arun["repository_id"] == c["repository_id"]
                and arun["head_repository_id"] == c["repository_id"], "ARTIFACT_ORIGIN_BINDING")
        require(self.api("GET", self.results_absence_suffix, "owned_results_prefix_absence",
                         absent_ok=True) is None, "RESULTS_PREFIX_ALREADY_EXISTS")
        self.publication_authorized = True
        self.state["phase"] = "EXACT_ORIGIN_AND_RECOVERY_BOUND"
        self.state["actual"] = self.actual
        self.save_state()

    def acquire_archive(self):
        c, limits = self.contract, self.contract["limits"]
        require(self.state["archive_api_requests"] == 0, "ARCHIVE_API_ALREADY_CLOSED")
        self.state["archive_api_requests"] = 1
        self.state["phase"] = "ARCHIVE_REQUEST_INTENT_CLOSED_NO_RETRY"
        self.save_state()
        self.save_json("metadata/archive_request_intent.json", {
            "origin": c["origin"], "artifact": c["artifact"],
            "request_limit": 1, "signed_download_limit": 1, "retries": 0,
            "whole_SHA256_required_before_ZIP": True, "actual_recovery": self.actual
        })
        endpoint = API_ROOT + "/actions/artifacts/" + str(c["artifact"]["id"]) + "/zip"
        require(endpoint == c["artifact"]["archive_download_url"], "ARCHIVE_ENDPOINT")
        request = urllib.request.Request(endpoint, headers={
            "Authorization": "Bearer " + self.token,
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": c["publication"]["api_version"],
            "User-Agent": "p196-exact-artifact-custody"
        }, method="GET")
        location = None
        try:
            unexpected = self.opener.open(request, timeout=limits["request_timeout_seconds"])
            unexpected.close()
            raise RecoveryError("ARCHIVE_API_DID_NOT_RETURN_302")
        except urllib.error.HTTPError as error:
            code = error.code
            if code == 302:
                location = error.headers.get("Location")
            error.close()
            require(code == 302 and isinstance(location, str), "ARCHIVE_REDIRECT_FAILED")
        except RecoveryError:
            raise
        except Exception:
            raise RecoveryError("ARCHIVE_API_TRANSPORT_UNKNOWN_CLOSED")
        parsed = urllib.parse.urlsplit(location)
        host = (parsed.hostname or "").lower()
        require(parsed.scheme == "https" and parsed.username is None and parsed.password is None
                and parsed.port in (None, 443) and not parsed.fragment
                and any(host == suffix or host.endswith("." + suffix)
                        for suffix in c["signed_archive_policy"]["host_suffixes"]),
                "SIGNED_ARCHIVE_HOST_REJECTED")
        require(self.state["signed_archive_requests"] == 0, "SIGNED_ARCHIVE_ALREADY_CLOSED")
        self.state["signed_archive_requests"] = 1
        self.state["phase"] = "SIGNED_ARCHIVE_REQUEST_INTENT_CLOSED_NO_RETRY"
        self.save_state()
        self.save_json("metadata/signed_request_intent.json", {
            "https": True, "approved_host_suffix": True, "Authorization_header": False,
            "cookies": False, "URL_saved": False, "redirects": 0, "retries": 0
        })
        # This fresh opener has no auth handler, cookies, environment proxy, or redirect handler.
        signed_opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())
        signed_request = urllib.request.Request(location, headers={
            "Accept": "application/zip", "Accept-Encoding": "identity",
            "User-Agent": "p196-exact-artifact-custody"
        }, method="GET")
        partial = self.custody / "archive.zip.partial"
        size, digest, finished = 0, hashlib.sha256(), False
        response = None
        try:
            response = signed_opener.open(signed_request, timeout=limits["archive_timeout_seconds"])
            require(response.status == 200, "SIGNED_ARCHIVE_HTTP_STATUS")
            require(response.headers.get("Content-Encoding", "identity") == "identity",
                    "ARCHIVE_CONTENT_ENCODING")
            declared = response.headers.get("Content-Length")
            if declared is not None:
                require(declared.isdigit() and int(declared) == limits["archive_bytes"],
                        "ARCHIVE_CONTENT_LENGTH")
            with partial.open("xb") as stream:
                while True:
                    self.budget()
                    block = response.read(1048576)
                    if not block:
                        finished = True
                        break
                    require(size + len(block) <= limits["archive_bytes"], "ARCHIVE_SIZE_OVERFLOW")
                    stream.write(block)
                    size += len(block)
                    digest.update(block)
                stream.flush()
                os.fsync(stream.fileno())
        except RecoveryError:
            raise
        except Exception:
            raise RecoveryError("SIGNED_ARCHIVE_TRANSPORT_OR_IO_UNKNOWN_CLOSED")
        finally:
            if response is not None:
                response.close()
            receipt = {
                "schema": "p196.uniform_profile_arithmetic_data0001.object_artifact_recovery.archive_custody.v1",
                "expected_bytes": limits["archive_bytes"], "expected_sha256": limits["archive_sha256"],
                "saved_bytes": size, "saved_sha256": digest.hexdigest(),
                "complete_response": finished,
                "whole_verified": finished and size == limits["archive_bytes"]
                                  and digest.hexdigest() == limits["archive_sha256"],
                "original_log_identity": None, "original_log_recovered": False,
                "archive_api_requests": 1, "signed_archive_requests": 1
            }
            self.save_json("metadata/archive_custody.json", receipt)
        require(receipt["whole_verified"], "ARCHIVE_WHOLE_IDENTITY_MISMATCH")
        self.archive = self.custody / "archive.zip"
        os.replace(partial, self.archive)
        self.state["archive_verified"] = True
        self.state["phase"] = "WHOLE_ARCHIVE_VERIFIED_BEFORE_ZIP"
        self.save_state()

    def central_directory_bound(self):
        require(self.state["archive_verified"] is True, "ZIP_BEFORE_WHOLE_ARCHIVE")
        limits = self.contract["limits"]
        size = self.archive.stat().st_size
        with self.archive.open("rb") as stream:
            tail_size = min(size, 65557)
            stream.seek(size - tail_size)
            tail = stream.read(tail_size)
            candidates = []
            offset = tail.find(b"PK\x05\x06")
            while offset >= 0:
                if offset + 22 <= len(tail):
                    comment = struct.unpack_from("<H", tail, offset + 20)[0]
                    if offset + 22 + comment == len(tail):
                        candidates.append(offset)
                offset = tail.find(b"PK\x05\x06", offset + 1)
            require(len(candidates) == 1, "ZIP_EOCD_AMBIGUOUS_OR_ABSENT")
            local = candidates[0]
            eocd_offset = size - tail_size + local
            eocd = struct.unpack_from("<4s4H2IH", tail, local)
            _, disk, cd_disk, disk_count, count, cd_size, cd_offset, _ = eocd
            require(disk == 0 and cd_disk == 0 and disk_count == count, "ZIP_MULTIDISK")
            zip64 = count == 65535 or cd_size == 4294967295 or cd_offset == 4294967295
            end_of_central = eocd_offset
            if zip64:
                require(eocd_offset >= 20, "ZIP64_LOCATOR_ABSENT")
                stream.seek(eocd_offset - 20)
                locator = stream.read(20)
                require(len(locator) == 20, "ZIP64_LOCATOR_LENGTH")
                sig, z_disk, z_offset, disks = struct.unpack("<4sIQI", locator)
                require(sig == b"PK\x06\x07" and z_disk == 0 and disks == 1
                        and z_offset + 56 <= eocd_offset - 20, "ZIP64_LOCATOR")
                stream.seek(z_offset)
                record = stream.read(56)
                require(len(record) == 56, "ZIP64_RECORD_LENGTH")
                z = struct.unpack("<4sQ2H2I4Q", record)
                require(z[0] == b"PK\x06\x06" and 44 <= z[1] <= 4096
                        and z_offset + 12 + z[1] == eocd_offset - 20
                        and z[4] == 0 and z[5] == 0 and z[6] == z[7], "ZIP64_RECORD")
                count, cd_size, cd_offset = z[7], z[8], z[9]
                end_of_central = z_offset
            require(0 < count <= limits["zip_members"]
                    and 0 < cd_size <= limits["zip_central_directory_bytes"]
                    and cd_offset >= 0 and cd_offset + cd_size == end_of_central
                    and end_of_central < size, "ZIP_CENTRAL_DIRECTORY_BOUND")
        self.save_json("metadata/central_directory_bound.json", {
            "entries": count, "central_bytes": cd_size, "central_offset": cd_offset,
            "zip64": zip64, "archive_whole_verified_first": True
        })
        return count, cd_offset

    def inventory_and_copy(self):
        count, central_offset = self.central_directory_bound()
        limits = self.contract["limits"]
        inventory, errors, names, normalized, intervals = [], [], {}, set(), []
        total = 0
        with zipfile.ZipFile(self.archive, "r", allowZip64=True) as archive:
            infos = archive.infolist()
            require(len(infos) == count, "ZIP_ENTRY_COUNT_MISMATCH")
            with self.archive.open("rb") as raw_archive:
                for index, info in enumerate(infos):
                    self.budget()
                    name = info.orig_filename
                    row = {
                        "index": index, "name": name, "directory": info.is_dir(),
                        "uncompressed_bytes": info.file_size, "compressed_bytes": info.compress_size,
                        "CRC32": format(info.CRC, "08x"), "compression_method": info.compress_type,
                        "flags": info.flag_bits, "external_attributes": info.external_attr,
                        "creator_system": info.create_system, "local_header_offset": info.header_offset,
                        "timestamp_fields": list(info.date_time), "extra_bytes": len(info.extra),
                        "extra_sha256": hashlib.sha256(info.extra).hexdigest(),
                        "comment_bytes": len(info.comment),
                        "comment_sha256": hashlib.sha256(info.comment).hexdigest(),
                        "content_read": False
                    }
                    inventory.append(row)
                    total += info.file_size
                    try:
                        require(isinstance(name, str) and name == info.filename
                                and "\0" not in name, "ZIP_NUL_OR_TRUNCATED_NAME")
                        plain = name[:-1] if info.is_dir() else name
                        relative_path(plain)
                        require(len(name.encode("utf-8")) <= limits["zip_name_utf8_bytes"],
                                "ZIP_NAME_LIMIT")
                        require(name not in names and plain not in normalized, "ZIP_DUPLICATE_NAME")
                        names[name] = info
                        normalized.add(plain)
                        mode = (info.external_attr >> 16) & 65535
                        kind = stat.S_IFMT(mode)
                        require(kind in (0, stat.S_IFREG, stat.S_IFDIR)
                                and not stat.S_ISLNK(mode)
                                and (kind != stat.S_IFDIR or info.is_dir())
                                and (kind != stat.S_IFREG or not info.is_dir()), "ZIP_LINK_OR_SPECIAL_FILE")
                        require(not info.flag_bits & 1
                                and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                                "ZIP_ENCRYPTION_OR_COMPRESSION")
                        require(0 <= info.file_size <= limits["zip_member_bytes"]
                                and 0 <= info.compress_size <= limits["archive_bytes"]
                                and 0 <= info.header_offset < central_offset, "ZIP_MEMBER_BOUND")
                        require(total <= limits["zip_total_uncompressed_bytes"], "ZIP_TOTAL_EXPANSION_BOUND")
                        raw_archive.seek(info.header_offset)
                        local = raw_archive.read(30)
                        require(len(local) == 30, "ZIP_LOCAL_HEADER_SHORT")
                        fields = struct.unpack("<4s5H3I2H", local)
                        require(fields[0] == b"PK\x03\x04" and fields[2] == info.flag_bits
                                and fields[3] == info.compress_type, "ZIP_LOCAL_HEADER_DISAGREES")
                        filename_size, extra_size = fields[-2], fields[-1]
                        require(filename_size <= limits["zip_name_utf8_bytes"], "ZIP_LOCAL_NAME_LIMIT")
                        local_name = raw_archive.read(filename_size)
                        encoding = "utf-8" if info.flag_bits & 2048 else "cp437"
                        require(local_name.decode(encoding, "strict") == name, "ZIP_LOCAL_NAME_DISAGREES")
                        end = info.header_offset + 30 + filename_size + extra_size + info.compress_size
                        require(end <= central_offset, "ZIP_MEMBER_OUTSIDE_DATA_REGION")
                        intervals.append((info.header_offset, end))
                    except RecoveryError as error:
                        row["rejection"] = str(error)
                        errors.append({"index": index, "code": str(error)})
                    except Exception:
                        row["rejection"] = "ZIP_MEMBER_METADATA_INVALID"
                        errors.append({"index": index, "code": "ZIP_MEMBER_METADATA_INVALID"})
                for name, info in names.items():
                    plain = name[:-1] if info.is_dir() else name
                    components = plain.split("/")
                    for length in range(1, len(components)):
                        ancestor = "/".join(components[:length])
                        if ancestor in names and not names[ancestor].is_dir():
                            errors.append({"name": name, "code": "ZIP_FILE_AS_DIRECTORY"})
            intervals.sort()
            for left, right in zip(intervals, intervals[1:]):
                if left[1] > right[0]:
                    errors.append({"code": "ZIP_OVERLAPPING_LOCAL_ENTRIES"})
            inventory_record = {
                "schema": "p196.uniform_profile_arithmetic_data0001.object_artifact_recovery.member_inventory.v1",
                "archive_sha256": limits["archive_sha256"], "archive_bytes": limits["archive_bytes"],
                "member_count": len(inventory), "uncompressed_bytes_sum": total,
                "all_members": inventory, "errors": errors,
                "member_content_reads_at_inventory_freeze": 0,
                "mapping": "exact documented LCA-root member names only",
                "subject_JSON_parses": 0
            }
            self.save_json("metadata/member_inventory.json", inventory_record)
            self.role_rows = [
                {"index": row["index"], "role": row["role"],
                 "archive_member": row["archive_member"],
                 "original_stdout_cap": row["original_stdout_cap"],
                 "status": "NOT_COPIED_INVENTORY_REJECTED" if errors else
                           ("PRESENT_UNREAD" if row["archive_member"] in names else "ABSENT_IN_ARCHIVE"),
                 "whole_raw": None, "parts": []}
                for row in self.mapping["rows"]
            ]
            require(not errors, "ZIP_INVENTORY_REJECTED_NO_MEMBER_CONTENT_READ")
            present = [row for row in self.role_rows if row["status"] == "PRESENT_UNREAD"]
            require(present, "NO_EXACT_DOCUMENTED_ROLE_MEMBER")
            self.state["phase"] = "COMPLETE_BOUNDED_INVENTORY_SAVED"
            self.save_state()
            copied_total = 0
            for row in self.role_rows:
                self.budget()
                if row["status"] != "PRESENT_UNREAD":
                    continue
                info = names[row["archive_member"]]
                require(not info.is_dir(), "ROLE_RESOLVES_TO_DIRECTORY")
                row["declared_member_bytes"] = info.file_size
                row["over_original_stdout_cap"] = info.file_size > row["original_stdout_cap"]
                if info.file_size > limits["role_bytes"]:
                    row["status"] = "OVERSIZE_RECOVERY_ROLE_BOUND_ARCHIVE_RETAINED"
                    continue
                if copied_total + info.file_size > limits["total_role_bytes"]:
                    row["status"] = "OVERSIZE_RECOVERY_TOTAL_BOUND_ARCHIVE_RETAINED"
                    continue
                row["expected_object"] = self.contract["object"]
                if info.file_size != self.contract["object"]["bytes"]:
                    row["status"] = "DECLARED_OBJECT_SIZE_MISMATCH_ARCHIVE_RETAINED"
                    self.save_json("role_receipts/" + row["role"] + ".json", row)
                    raise RecoveryError("DECLARED_OBJECT_SIZE_MISMATCH")
                target = self.custody / "roles" / (row["role"] + ".raw")
                target.parent.mkdir(parents=True, exist_ok=True)
                size, sha = 0, hashlib.sha256()
                git = hashlib.sha1(b"blob " + str(info.file_size).encode("ascii") + b"\0")
                self.state["ZIP_member_content_opens"] += 1
                self.save_state()
                row["status"] = "COPY_STARTED_UNKNOWN_UNTIL_COMPLETE"
                try:
                    with archive.open(info, "r") as member, target.open("xb") as output:
                        while True:
                            self.budget()
                            block = member.read(limits["part_bytes"])
                            if not block:
                                break
                            require(size + len(block) <= info.file_size, "ROLE_MEMBER_SIZE_OVERFLOW")
                            output.write(block)
                            sha.update(block)
                            git.update(block)
                            size += len(block)
                        output.flush()
                        os.fsync(output.fileno())
                    require(size == info.file_size, "ROLE_MEMBER_SIZE_MISMATCH")
                except Exception:
                    row["saved_partial_bytes"] = size
                    row["saved_partial_sha256"] = sha.hexdigest()
                    raise RecoveryError("ROLE_MEMBER_COPY_OR_CRC_FAILURE")
                whole = {"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
                row["whole_raw"] = whole
                if (whole["bytes"] != self.contract["object"]["bytes"]
                        or whole["sha256"] != self.contract["object"]["sha256"]):
                    row["status"] = "OBJECT_IDENTITY_MISMATCH_ARCHIVE_RETAINED"
                    self.save_json("role_receipts/" + row["role"] + ".json", row)
                    raise RecoveryError("RECOVERED_OBJECT_IDENTITY_MISMATCH")
                row["expected_object_identity_matched"] = True
                row["parts"] = self.partition(target, "role_parts/" + row["role"], whole)
                row["status"] = "RECOVERED_COMPLETE_RAW_BYTES"
                copied_total += size
                self.save_json("role_receipts/" + row["role"] + ".json", row)
            self.state["phase"] = "EXISTING_ROLE_RAW_CUSTODY_COMPLETE"
            self.state["copied_role_bytes"] = copied_total
            self.save_state()

    def partition(self, path, prefix, whole=None):
        relative_path(prefix)
        limit = self.contract["limits"]["part_bytes"]
        size = path.stat().st_size
        require(size <= self.contract["limits"]["total_role_bytes"], "PARTITION_INPUT_BOUND")
        complete_sha = hashlib.sha256()
        complete_git = hashlib.sha1(b"blob " + str(size).encode("ascii") + b"\0")
        rows, offset, number = [], 0, 1
        with path.open("rb") as stream:
            while True:
                block = stream.read(limit)
                if not block and number > 1:
                    break
                part_name = prefix + "/part_" + format(number, "06d") + ".bin"
                target = self.custody / "publication_files" / part_name
                target.parent.mkdir(parents=True, exist_ok=True)
                with target.open("xb") as output:
                    output.write(block)
                    output.flush()
                    os.fsync(output.fileno())
                pin = pin_bytes(block)
                rows.append({"index": number, "offset": offset, "path": part_name, **pin})
                self.parts[part_name] = {"local": target, "pin": pin}
                complete_sha.update(block)
                complete_git.update(block)
                offset += len(block)
                number += 1
                if not block:
                    break
        actual = {"bytes": offset, "sha256": complete_sha.hexdigest(),
                  "git_blob": complete_git.hexdigest()}
        require(offset == size and (whole is None or actual == whole),
                "CONTIGUOUS_PARTS_WHOLE_IDENTITY")
        require(all(row["bytes"] <= limit for row in rows)
                and rows[0]["offset"] == 0
                and all(b["offset"] == a["offset"] + a["bytes"] for a, b in zip(rows, rows[1:])),
                "CONTIGUOUS_PART_BOUNDS")
        return rows

    def seal_local_custody(self):
        require(self.contract is not None, "CONTRACT_NOT_AVAILABLE")
        if not self.role_rows:
            self.role_rows = [
                {"index": row["index"], "role": row["role"], "archive_member": row["archive_member"],
                 "original_stdout_cap": row["original_stdout_cap"],
                 "status": "NOT_INSPECTED_RECOVERY_STAGE_FAILED", "whole_raw": None, "parts": []}
                for row in getattr(self, "mapping", {}).get("rows", [])
            ]
        self.save_json("metadata/role_custody_manifest.json", {
            "schema": "p196.uniform_profile_arithmetic_data0001.object_artifact_recovery.role_custody.v1",
            "roles": self.role_rows, "role_JSON_parses": 0, "subject_calls": 0,
            "failure_code": self.failure, "whole_archive_verified": self.state["archive_verified"],
            "absent_is_not_empty": True, "part_bytes_maximum": self.contract["limits"]["part_bytes"],
            "all_whole_and_part_Git_identities_are_raw_byte_custody_not_proof": True
        })
        self.save("metadata/prepublication_journal.json", json_bytes(self.state))
        supports = []
        total = 0
        for number, (name, path) in enumerate(sorted(self.support.items()), 1):
            self.budget()
            total += path.stat().st_size
            require(total <= self.contract["limits"]["support_total_bytes"], "SUPPORT_CUSTODY_BOUND")
            raw = path.read_bytes()
            whole = pin_bytes(raw)
            parts = self.partition(path, "support_parts/" + format(number, "03d"), whole)
            supports.append({"label": name, "whole_raw": whole, "parts": parts})
        recovered = [r for r in self.role_rows if r["status"] == "RECOVERED_COMPLETE_RAW_BYTES"]
        unresolved = [r for r in self.role_rows if r["status"] not in
                      ("RECOVERED_COMPLETE_RAW_BYTES", "ABSENT_IN_ARCHIVE")]
        complete = self.failure is None and self.state["archive_verified"] is True \
            and len(self.role_rows) == 1 and len(recovered) > 0 and not unresolved
        manifest = {
            "schema": "p196.uniform_profile_arithmetic_data0001.object_artifact_recovery.result_manifest.v1",
            "status": "COMPLETE_EXISTING_ROLE_RAW_CUSTODY" if complete else "INCOMPLETE_CUSTODY_RETAINED",
            "repository": REPOSITORY, "origin": self.contract["origin"],
            "artifact": self.contract["artifact"], "actual_recovery": getattr(self, "actual", None),
            "reviewed_source_commit": self.activation["reviewed_source_commit"],
            "recovery_contract": pin_bytes(self.local_file("recovery_contract.json")),
            "results_prefix": self.contract["results_prefix"],
            "result_commit_parent": self.candidate,
            "whole_archive_verified": self.state["archive_verified"],
            "whole_archive_local": "archive.zip" if self.state["archive_verified"] else "archive.zip.partial",
            "roles": self.role_rows, "support": supports, "failure_code": self.failure,
            "recovered_role_count": len(recovered),
            "absent_role_count": sum(r["status"] == "ABSENT_IN_ARCHIVE" for r in self.role_rows),
            "unresolved_role_count": len(unresolved),
            "archive_api_requests": self.state["archive_api_requests"],
            "signed_archive_requests": self.state["signed_archive_requests"],
            "original_log_requests": 0, "original_log_raw": None,
            "subject_JSON_parses": 0, "subject_calls": 0, "decoder_calls": 0,
            "producer_calls": 0, "constructor_calls": 0, "proof_calls": 0,
            "old_scope_reopened": False, "search_acceptance": False,
            "full_kernel_acceptance": False, "P196": "UNRESOLVED",
            "local_archive_and_all_outputs": "held by always-run recovery artifact upload",
            "publication_commit_sha_is_out_of_band_to_avoid_self_reference": True
        }
        raw = json_bytes(manifest)
        require(len(raw) <= self.contract["limits"]["published_manifest_bytes"], "RESULT_MANIFEST_LIMIT")
        target = self.custody / "publication_files/recovery_manifest.json"
        atomic_raw(target, raw)
        self.parts["recovery_manifest.json"] = {"local": target, "pin": pin_bytes(raw)}
        self.manifest_pin = pin_bytes(raw)
        self.manifest_status = manifest["status"]
        self.save_json("metadata/local_custody_sealed.json", {
            "manifest": self.manifest_pin, "publication_file_count": len(self.parts),
            "complete_existing_role_custody": complete, "subject_semantics_reviewed": False
        }, support=False)

    def scoped_tree_sha(self, files):
        root = {}
        for path, pin in files.items():
            relative_path(path)
            bits, node = path.split("/"), root
            for bit in bits[:-1]:
                value = node.setdefault(bit, {})
                require(isinstance(value, dict), "PUBLICATION_FILE_DIRECTORY_CONFLICT")
                node = value
            require(bits[-1] not in node, "PUBLICATION_DUPLICATE_PATH")
            node[bits[-1]] = pin["git_blob"]
        def visit(node):
            entries = []
            for name, value in node.items():
                directory = isinstance(value, dict)
                sha = visit(value) if directory else value
                entries.append((name, directory, sha))
            entries.sort(key=lambda x: (x[0] + ("/" if x[1] else "")).encode("utf-8"))
            body = b"".join((("40000" if directory else "100644") + " " + name).encode("utf-8")
                            + b"\0" + bytes.fromhex(sha) for name, directory, sha in entries)
            return hashlib.sha1(b"tree " + str(len(body)).encode("ascii") + b"\0" + body).hexdigest()
        return visit(root)

    def publish_once(self):
        require(self.publication_authorized and not self.publication_started,
                "PUBLICATION_ALREADY_CLOSED_OR_UNAUTHORIZED")
        self.publication_started = True
        self.state["phase"] = "IMMUTABLE_PUBLICATION_INTENT_NO_RETRY"
        self.save_state()
        files = {path: value["pin"] for path, value in self.parts.items()}
        require(all(pin["bytes"] <= self.contract["limits"]["part_bytes"] for pin in files.values()),
                "PUBLICATION_RAW_FILE_LIMIT")
        by_blob = {}
        for path, item in self.parts.items():
            by_blob.setdefault(item["pin"]["git_blob"], item)
        require(len(by_blob) <= self.contract["limits"]["published_unique_blobs"]
                and sum(v["pin"]["bytes"] for v in by_blob.values())
                <= self.contract["limits"]["published_total_bytes"], "PUBLICATION_TOTAL_BOUND")
        expected_owned_tree = self.scoped_tree_sha(files)
        self.save_json("metadata/publication_intent.json", {
            "repository": REPOSITORY, "prefix": self.contract["results_prefix"],
            "parent": self.candidate, "base_tree": self.candidate_tree,
            "expected_owned_tree": expected_owned_tree, "files": files,
            "unique_blobs": len(by_blob), "tree_calls": 1, "commit_calls": 1,
            "ref_calls": 0, "retry_limit": 0
        }, support=False)
        for number, (sha, item) in enumerate(sorted(by_blob.items()), 1):
            self.budget()
            raw = item["local"].read_bytes()
            same_pin(raw, item["pin"])
            result = self.api("POST", "/git/blobs", "blob_create_" + format(number, "04d"),
                              {"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")},
                              support=False)
            require(result["sha"] == sha, "CREATED_BLOB_IDENTITY")
            self.created_blobs.add(sha)
            returned = self.api("GET", "/git/blobs/" + sha,
                                "blob_readback_" + format(number, "04d"), support=False)
            require(returned["sha"] == sha and returned["encoding"] == "base64"
                    and returned["size"] == len(raw), "BLOB_READBACK_DESCRIPTOR")
            encoded = returned["content"].replace("\n", "")
            decoded = base64.b64decode(encoded, validate=True)
            require(decoded == raw, "BLOB_RAW_READBACK_MISMATCH")
        prefix = self.contract["results_prefix"]
        tree_rows = [
            {"path": prefix + "/" + path, "mode": "100644", "type": "blob", "sha": pin["git_blob"]}
            for path, pin in sorted(files.items())
        ]
        require(self.state["tree_create_calls"] == 0, "TREE_CREATE_ALREADY_CLOSED")
        self.state["tree_create_calls"] = 1
        self.save_state()
        created_tree = self.api("POST", "/git/trees", "tree_create", {
            "base_tree": self.candidate_tree, "tree": tree_rows
        }, support=False)
        tree_sha = created_tree["sha"]
        require(HEX40.fullmatch(tree_sha) is not None, "CREATED_TREE_SHA")
        current = tree_sha
        for index, component in enumerate(prefix.split("/")):
            suffix = "/git/trees/" + current
            self.get_paths.add(suffix)
            tree = self.api("GET", suffix, "tree_path_" + format(index, "02d"), support=False)
            require(tree["sha"] == current and tree.get("truncated") is False, "TREE_READBACK")
            hits = [r for r in tree["tree"] if r["path"] == component and r["type"] == "tree"]
            require(len(hits) == 1, "OWNED_PREFIX_TREE_NOT_UNIQUE")
            current = hits[0]["sha"]
        require(current == expected_owned_tree, "OWNED_TREE_EXACT_IDENTITY")
        require(self.state["commit_create_calls"] == 0, "COMMIT_CREATE_ALREADY_CLOSED")
        self.state["commit_create_calls"] = 1
        self.save_state()
        created_commit = self.api("POST", "/git/commits", "commit_create", {
            "message": "P196 UniformProfileArithmeticData0001 object artifact custody 18015649512; no subject execution",
            "tree": tree_sha, "parents": [self.candidate]
        }, support=False)
        commit_sha = created_commit["sha"]
        require(HEX40.fullmatch(commit_sha) is not None, "CREATED_COMMIT_SHA")
        self.result = {"commit": commit_sha, "tree": tree_sha, "owned_tree": expected_owned_tree,
                       "prefix": prefix, "manifest_path": prefix + "/recovery_manifest.json",
                       "manifest": self.manifest_pin, "exact_readback": False}
        self.save_json("metadata/created_result_commit.json", self.result, support=False)
        suffix = "/git/commits/" + commit_sha
        self.get_paths.add(suffix)
        readback = self.api("GET", suffix, "commit_readback", support=False)
        require(readback["sha"] == commit_sha and readback["tree"]["sha"] == tree_sha
                and [p["sha"] for p in readback["parents"]] == [self.candidate],
                "RESULT_COMMIT_READBACK")
        self.result["exact_readback"] = True
        self.state["phase"] = "IMMUTABLE_CUSTODY_PUBLISHED_NO_REFS"
        self.save_state()
        self.save_json("metadata/publication_receipt.json", {
            **self.result, "status": self.manifest_status,
            "raw_blobs_exact": len(by_blob), "paths": len(files), "ref_calls": 0,
            "archive_api_requests": self.state["archive_api_requests"],
            "signed_archive_requests": self.state["signed_archive_requests"],
            "commit_create_calls": 1, "subject_semantics_reviewed": False
        }, support=False)

    def run(self):
        try:
            self.local_preflight()
            self.provider_preflight()
            self.acquire_archive()
            self.inventory_and_copy()
        except RecoveryError as error:
            self.failure = str(error)
        except Exception:
            self.failure = "UNEXPECTED_LOCAL_OR_METADATA_FAILURE_NO_RETRY"
        if self.failure is not None:
            self.state["phase"] = "FAILED_CLOSED_LOCAL_CUSTODY_RETAINED"
            self.state["failure_code"] = self.failure
            self.save_state()
            self.save_json("metadata/failure.json", {
                "code": self.failure, "retry_authorized": False, "subject_calls": 0,
                "archive_api_requests": self.state["archive_api_requests"],
                "signed_archive_requests": self.state["signed_archive_requests"]
            })
        if self.publication_authorized:
            try:
                self.seal_local_custody()
                self.publish_once()
            except RecoveryError as error:
                self.state["publication_failure_code"] = str(error)
                self.state["phase"] = "PUBLICATION_FAILED_OR_UNKNOWN_NO_RETRY"
                self.save_state()
            except Exception:
                self.state["publication_failure_code"] = "UNEXPECTED_PUBLICATION_FAILURE_NO_RETRY"
                self.state["phase"] = "PUBLICATION_FAILED_OR_UNKNOWN_NO_RETRY"
                self.save_state()
        summary = {
            "schema": "p196.uniform_profile_arithmetic_data0001.object_artifact_recovery.compact_result.v1",
            "status": getattr(self, "manifest_status", "NO_PUBLISHED_CUSTODY"),
            "result": self.result, "failure_code": self.failure,
            "publication_failure_code": self.state.get("publication_failure_code"),
            "archive_api_requests": self.state["archive_api_requests"],
            "signed_archive_requests": self.state["signed_archive_requests"],
            "tree_create_calls": self.state["tree_create_calls"],
            "commit_create_calls": self.state["commit_create_calls"],
            "original_requests": 0, "decoder_calls": 0, "subject_calls": 0,
            "ref_calls": 0, "semantic_acceptance": False, "P196": "UNRESOLVED",
            "local_archive_and_outputs": "always-uploaded recovery custody artifact"
        }
        raw = json_bytes(summary)
        maximum = 8192 if self.contract is None else self.contract["limits"]["compact_stdout_bytes"]
        require(len(raw) <= maximum, "COMPACT_STDOUT_LIMIT")
        self.save("compact_result.json", raw, support=False)
        sys.stdout.write(raw.decode("utf-8"))
        success = self.result is not None and self.result["exact_readback"] \
            and summary["status"] == "COMPLETE_EXISTING_ROLE_RAW_CUSTODY"
        return 0 if success else 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--package", required=True)
    parser.add_argument("--custody", required=True)
    args = parser.parse_args()
    try:
        recovery = Recovery(args.package, args.custody)
        return recovery.run()
    except Exception:
        # No exception string, URL, token, recovered role bytes, or traceback is printed.
        sys.stdout.write('{"status":"RECOVERY_LOCAL_INITIALIZATION_FAILED_CLOSED","retry":false}\n')
        return 1

if __name__ == "__main__":
    sys.exit(main())
