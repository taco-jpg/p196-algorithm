#!/usr/bin/env python3
"""Request at most one force-cancel for one exactly guarded stalled retry."""
from __future__ import annotations

import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import sys
import time
import urllib.error
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
REPOSITORY_ID = 1417407400
RUN = 51707347346
ORIGINAL_JOB = 159842882098
CONTROL = "c77d7a56b92eaf1f47e05308f72dcb49aff22016"
CONTROL_TREE = "cdc15f9d15fe1eae2fdadc3d8f5b0e348af7f20d"
BRANCH = "maintenance/subject-migration-runtime-20261224"
CLEANUP_BRANCH = "maintenance/subject-migration-native-force-cleanup-20261225"
WORKFLOW_ID = 467499073
WORKFLOW_PATH = ".github/workflows/subject-migration.yml"
WORKFLOW_NAME = "Verify physical migration native inputs"
QUEUED_AT = "2026-12-25T08:03:38Z"
MINIMUM_AGE_SECONDS = 1800
EVIDENCE_NAME = "native-force-cleanup-51707347346"
API = "https://api.github.com/repos/" + REPOSITORY
PRIOR_CUSTODY = {
    "inspection": {
        "git_blob": "769c8784025533d370b7f2b20c6227c889a9a7fe",
        "bytes": 296723,
        "sha256": "36ff2b85e0c2c77ff2c7eb2435af2367684592edbea5713baa3bce4e99c68511",
    },
    "conflict": {
        "git_blob": "85b27a15a608a17c9e4cbc100d0e85915352b214",
        "bytes": 180,
        "sha256": "a7bb32251bde8b4e8eb2f7a267a5df8b16e1b474fcad82212029b81b3e77d2bb",
    },
}
ROUTES = {
    "controller": "/git/commits/" + CONTROL,
    "branch": "/git/ref/heads/" + BRANCH,
    "original_jobs": "/actions/runs/51707347346/attempts/1/jobs?per_page=100",
    "latest_jobs": "/actions/runs/51707347346/jobs?filter=latest&per_page=100",
    "latest_run": "/actions/runs/51707347346",
    "force_cancel": "/actions/runs/51707347346/force-cancel",
    "prior_inspection": "/git/blobs/" + PRIOR_CUSTODY["inspection"]["git_blob"],
    "prior_conflict": "/git/blobs/" + PRIOR_CUSTODY["conflict"]["git_blob"],
}
TOTAL_SECONDS = 360
WORK_SECONDS = 330
HTTP_SECONDS = 15
POLL_SECONDS = 120
POLL_INTERVAL_SECONDS = 10
MAX_POLLS = 8
MAX_REQUESTS = 28
MAX_RESPONSE_BYTES = 256 * 1024
MAX_WIRE_BYTES = 8 * 1024 * 1024
MAX_PRIOR_API_BYTES = 1024 * 1024
MAX_FRAME_FILE_BYTES = 512 * 1024
MAX_STDOUT_BYTES = 2 * 1024 * 1024
FRAME_BYTES = 12 * 1024
SECRET_TEXT = re.compile(
    rb"(?:\bgh[pousr]_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}"
    rb"|\b(?:authorization|proxy-authorization)\s*:\s*(?:bearer|token)\s+\S+"
    rb"|https?://[^\s\"<>]*[?&](?:sig|signature|x-amz-signature|x-goog-signature|access_token|token)=)",
    re.I,
)
FAILURE_REFERENCES = {
    "original_failure_packet": {
        "git_blob": "17723eafaca1370c348c2ef45be48b11076ad9e9",
        "bytes": 92168,
        "sha256": "7e658c054cb62bba7ee3444fe5e3a7fc3a632ebcb92812b6531113313239add8",
    },
    "original_inspection_packet": {
        "git_blob": "0ca2488b07bc6be6bc5fb7db6cf9b2559b02b2cd",
        "bytes": 1082005,
        "sha256": "09c40c876330ff0baf68e5c1f8b3f259358251e0d22efdae9de37607763c467f",
    },
    "scope": "Retained historical references supplied by root; not reacquired or rewritten by this helper.",
}
RACE_SCOPE = (
    "Two reads followed by POST are not a compare-and-swap. "
    "A job may start after either read or before the server handles POST. "
    "No observation here proves that no job existed after the preflight read. "
    "Post-request run/jobs reads are separate observations, not an atomic snapshot. "
    "A later cancelled observation does not establish that this POST caused it."
)


class GuardMismatch(Exception):
    pass


class OperationalFailure(Exception):
    pass


class Interrupted(OperationalFailure):
    pass


def need(condition, code):
    if not condition:
        raise OperationalFailure(code)


def same(value, expected, code):
    if type(value) is not type(expected) or value != expected:
        raise GuardMismatch(code)


def now():
    return dt.datetime.now(dt.timezone.utc)


def stamp():
    return now().isoformat()


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def encoded(value):
    return (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "duplicate-json-key")
        result[key] = value
    return result


def invalid_constant(_):
    raise OperationalFailure("nonfinite-json")


def object_json(raw):
    value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_constant=invalid_constant)
    need(type(value) is dict, "provider-json-object-required")
    return value


def error_record(error):
    result = {"type": type(error).__name__}
    if isinstance(error, (GuardMismatch, OperationalFailure)):
        result["code"] = str(error)
    return result


def queue_age():
    start = dt.datetime.fromisoformat(QUEUED_AT.replace("Z", "+00:00"))
    checked = now()
    age = (checked - start).total_seconds()
    if age < MINIMUM_AGE_SECONDS:
        raise GuardMismatch("queue-age-under-1800-seconds")
    return {"checked_at": checked.isoformat(), "age_seconds": age,
            "queue_timestamp": QUEUED_AT, "minimum_age_seconds": MINIMUM_AGE_SECONDS}


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Cleanup:
    def __init__(self, root, token):
        self.root, self.token = root, token
        self.start = time.monotonic()
        self.deadline = self.start + WORK_SECONDS
        self.network, self.preflights, self.polls = [], [], []
        self.wire_bytes = 0
        self.eligible_rounds = 0
        self.intent = None
        self.prior_custody = None
        self.stdout_bytes = 0
        self.post_attempts = 0
        self.post_status = None
        self.post_error = None
        self.custody_errors = []
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}), NoRedirect())

    def remaining(self):
        remaining = self.deadline - time.monotonic()
        need(remaining > 0, "work-deadline")
        return remaining

    def save(self, name, raw):
        need(re.fullmatch(r"[a-z0-9][a-z0-9._/-]*", name) is not None
             and all(part not in ("", ".", "..") for part in name.split("/")), "evidence-name")
        path = self.root / name
        path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        current = path.parent
        while current != self.root.parent:
            need(current.is_dir() and not current.is_symlink(), "evidence-parent-type")
            current = current.parent
        fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        need(path.read_bytes() == raw, "evidence-readback")
        return {"path": name, **identity(raw)}

    def api(self, route, label, method="GET"):
        self.remaining()
        need(route in ROUTES and re.fullmatch(r"[a-z0-9-]+", label) is not None, "fixed-api-route")
        need((method == "GET" and route != "force_cancel")
             or (method == "POST" and route == "force_cancel"), "fixed-api-method")
        need(len(self.network) < MAX_REQUESTS, "request-count-bound")
        if method == "POST":
            need(self.post_attempts == 0 and self.eligible_rounds == 2 and self.intent is not None
                 and self.prior_custody is not None, "single-force-cancel-intent-and-custody-required")
        number = len(self.network) + 1
        record = {"sequence": number, "route": route, "method": method,
                  "started_at": stamp(), "status": "started", "response_complete": False}
        self.network.append(record)
        request = urllib.request.Request(
            API + ROUTES[route], data=b"" if method == "POST" else None, method=method,
            headers={"Authorization": "Bearer " + self.token,
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "User-Agent": "p196-owned-stalled-force-cleanup",
                     "Accept-Encoding": "identity", "Cache-Control": "no-cache"},
        )
        response, chunks, total, error = None, [], 0, None
        response_limit = MAX_PRIOR_API_BYTES if route in ("prior_inspection", "prior_conflict") else MAX_RESPONSE_BYTES
        try:
            if method == "POST":
                self.post_attempts = 1
                record["dispatch_started_at"] = stamp()
            try:
                response = self.opener.open(request, timeout=min(HTTP_SECONDS, self.remaining()))
            except urllib.error.HTTPError as caught:
                response = caught
            record["http_status"] = response.code
            record["pagination_link_present"] = response.headers.get("Link") is not None
            if method == "POST":
                self.post_status = response.code
            length = response.headers.get("Content-Length")
            if length is not None:
                need(re.fullmatch(r"[0-9]+", length) is not None
                     and int(length) <= response_limit, "response-content-length")
            while True:
                self.remaining()
                chunk = response.read(min(65536, response_limit + 1 - total))
                if not chunk:
                    break
                chunks.append(chunk)
                total += len(chunk)
                self.wire_bytes += len(chunk)
                need(total <= response_limit and self.wire_bytes <= MAX_WIRE_BYTES,
                     "response-wire-bound")
            if length is not None:
                need(total == int(length), "response-short-body")
            record.update(status="response-retained", response_complete=True)
        except BaseException as caught:
            error = caught
            record.update(status="request-or-read-failed", error=error_record(caught))
        finally:
            if response is not None:
                try:
                    response.close()
                except BaseException as close_error:
                    record["close_error"] = error_record(close_error)
                    if error is None:
                        error = close_error
            record["finished_at"] = stamp()
        raw = b"".join(chunks)
        try:
            record["raw_response"] = self.save("provider/%02d-%s.body" % (number, label), raw)
            self.save("provider/%02d-%s.response.json" % (number, label), encoded(record))
        except BaseException as custody_error:
            record["custody_error"] = error_record(custody_error)
            self.custody_errors.append(record["custody_error"])
            if error is None:
                error = custody_error
        if error is not None:
            raise error
        return record, raw

    def get(self, route, label):
        response, raw = self.api(route, label)
        need(response["http_status"] == 200, "preflight-or-poll-http-status")
        return object_json(raw), response

    def prior_blob(self, name):
        pin = PRIOR_CUSTODY[name]
        document, _ = self.get("prior_" + name, "prior-" + name)
        same(document["sha"], pin["git_blob"], "prior-git-blob")
        same(document["size"], pin["bytes"], "prior-git-size")
        same(document["encoding"], "base64", "prior-git-encoding")
        need(type(document["content"]) is str, "prior-git-content")
        raw = base64.b64decode("".join(document["content"].split()), validate=True)
        same(identity(raw), pin, "prior-complete-body-identity")
        self.save("prior-custody/" + name + (".json" if name == "inspection" else ".body"), raw)
        return raw

    def verify_prior_custody(self):
        packet = object_json(self.prior_blob("inspection"))
        conflict_raw = self.prior_blob("conflict")
        conflict = object_json(conflict_raw)
        same(conflict["status"], "409", "prior-conflict-status")
        same(conflict["message"], "Cannot cancel a workflow re-run that has not yet queued.",
             "prior-conflict-message")
        for key, expected in (
            ("schema", "p196.original-cleanup-failure-actual-inspection.v1"),
            ("status", "INSPECTED_ORIGINAL_CLEANUP_FAILURE_ARTIFACT"),
            ("repository", REPOSITORY),
            ("source_envelope", "a7e8f2f0cbe8e7201f5854c2921bf76c29ddf8a9"),
        ):
            same(packet[key], expected, "prior-packet-" + key)
        inspection_control = "327d7ddb2f5ca47aa11d549559a646fa85c7d3a2"
        inspection_tree = "e01f91e1884ec2cdf6291ebb0598746a3b5e2a24"
        same(packet["inspection_controller"]["sha"], inspection_control, "prior-inspection-controller")
        same(packet["inspection_controller"]["tree"]["sha"], inspection_tree, "prior-inspection-tree")
        run = packet["provider_run"]
        for key, expected in (
            ("id", 51758190159), ("run_attempt", 1), ("head_sha", inspection_control),
            ("head_branch", "maintenance/subject-migration-native-queue-cleanup-inspection-20261225"),
            ("event", "push"), ("status", "completed"), ("conclusion", "success"),
            ("workflow_id", WORKFLOW_ID), ("path", WORKFLOW_PATH),
            ("name", "Inspect original cleanup conflict artifact"),
        ):
            same(run[key], expected, "prior-inspection-run-" + key)
        for key in ("repository", "head_repository"):
            same(run[key]["id"], REPOSITORY_ID, "prior-inspection-repository-id")
            same(run[key]["full_name"], REPOSITORY, "prior-inspection-repository-name")
        jobs = packet["provider_jobs"]["jobs"]
        need(type(jobs) is list and len(jobs) == 1, "prior-inspection-job-count")
        for key, expected in (
            ("id", 160006870211), ("run_id", 51758190159), ("name", "inspect_original"),
            ("status", "completed"), ("conclusion", "success"),
        ):
            same(jobs[0][key], expected, "prior-inspection-job-" + key)
        same(packet["actual_runtime_verdict"], {
            "exit_code": 0, "native_acceptance": "NOT_CLAIMED",
            "original_file_count_retained": 71, "original_run_conclusion": "failure",
            "status": "INSPECTED_ORIGINAL_CLEANUP_FAILURE_ARTIFACT",
        }, "prior-inspection-runtime-verdict")
        same(packet["original_archive"], {
            "artifact_id": 17836548784, "bytes": 61688,
            "sha256": "492ad49223f61630cd5d3914fe5c0d050149943b4750eeb54329d946f7605a9d",
            "retained_inside_inspection_artifact": 17837183640,
        }, "prior-original-archive")
        frames = packet["root_frame_verification"]
        same(frames["status"], "PASS_COMPLETE_ORIGINAL_CLEANUP_FAILURE_FILE_TRANSPORT",
             "prior-frame-verification")
        same(frames["end"]["complete_files"], 71, "prior-frame-file-count")
        same(frames["end"]["complete_bytes"], 209822, "prior-frame-byte-count")
        listed = frames["begin"]["files"]
        files = packet["complete_original_files"]
        need(type(listed) is list and len(listed) == 71 and type(files) is list and len(files) == 71,
             "prior-file-universe")
        expected = {}
        for item in listed:
            need(type(item["path"]) is str and item["path"] not in expected,
                 "prior-manifest-duplicate")
            expected[item["path"]] = {key: item[key] for key in ("bytes", "sha256", "git_blob")}
        actual, total = {}, 0
        for item in files:
            name = item["path"]
            need(type(name) is str and name in expected and name not in actual
                 and type(item["text"]) is str, "prior-file-name-or-text")
            raw = item["text"].encode("utf-8")
            observed = identity(raw)
            same(observed, item["identity"], "prior-file-identity")
            same(observed, expected[name], "prior-frame-file-identity")
            actual[name], total = raw, total + len(raw)
        same(total, 209822, "prior-complete-original-byte-count")
        same(actual["cleanup/provider/10-cancel-response.body"], conflict_raw,
             "prior-conflict-custody-bytes")
        same(packet["original_409_response"]["text"].encode("utf-8"), conflict_raw,
             "prior-conflict-export-bytes")
        same(packet["original_409_response"]["identity"], PRIOR_CUSTODY["conflict"],
             "prior-conflict-export-identity")
        previous = object_json(actual["cleanup/cleanup-receipt.json"])
        for key, expected_value in (
            ("status", "POST_CONFLICT_TERMINAL_UNCONFIRMED"), ("target_run_id", RUN),
            ("cancel_post_attempts", 1), ("cancel_http_status", 409), ("exit_code", 1),
            ("terminal_cancelled_observed", False), ("force_cancel", False),
            ("original_failed_job_id", ORIGINAL_JOB), ("original_failed_job_conclusion", "failure"),
            ("cancellation_causation", "NOT_ESTABLISHED_BY_POST_AND_READ_OBSERVATIONS"),
        ):
            same(previous[key], expected_value, "prior-original-receipt-" + key)
        same(previous["cleanup_execution"], {
            "GITHUB_REF": "refs/heads/maintenance/subject-migration-native-queue-cleanup-20261225",
            "GITHUB_RUN_ATTEMPT": "1", "GITHUB_RUN_ID": "51756802981",
            "GITHUB_SHA": "ff09410a26419228676a787d9c6fe4cfd26ce5b4",
        }, "prior-ordinary-cleanup-execution")
        post = object_json(actual["cleanup/provider/10-cancel-response.response.json"])
        same(post["method"], "POST", "prior-ordinary-method")
        same(post["route"], "cancel", "prior-ordinary-route")
        same(post["http_status"], 409, "prior-ordinary-http-status")
        same(post["response_complete"], True, "prior-ordinary-response-complete")
        same(post["raw_response"], {
            "path": "provider/10-cancel-response.body", **PRIOR_CUSTODY["conflict"],
        }, "prior-ordinary-response-identity")
        same([item for item in previous["network"] if item["method"] == "POST"], [post],
             "prior-single-ordinary-post")
        prior_intent_raw = actual["cleanup/cancel-request-intent.json"]
        same(previous["request_intent"], {
            "path": "cancel-request-intent.json", **identity(prior_intent_raw),
        }, "prior-original-intent-identity")
        prior_intent = object_json(prior_intent_raw)
        for key, expected_value in (
            ("run_id", RUN), ("controller_commit", CONTROL), ("controller_tree", CONTROL_TREE),
            ("original_failed_job_id", ORIGINAL_JOB), ("force_cancel", False),
            ("route", "/actions/runs/51707347346/cancel"),
        ):
            same(prior_intent[key], expected_value, "prior-original-intent-" + key)
        verified = {
            "schema": "p196.force-cancel-prior-custody-binding.v1",
            "status": "VERIFIED_PINNED_ORIGINAL_CONFLICT_AND_INSPECTION",
            "pins": PRIOR_CUSTODY, "original_file_count": 71, "original_file_bytes": total,
            "inspection_run_id": 51758190159, "inspection_attempt": 1,
            "inspection_job_id": 160006870211, "inspection_controller": inspection_control,
            "ordinary_cleanup_run_id": 51756802981, "ordinary_cleanup_attempt": 1,
            "ordinary_cleanup_http_status": 409, "ordinary_cleanup_post_attempts": 1,
            "ordinary_cleanup_status": previous["status"], "ordinary_response": conflict,
            "scope": "Pinned historical custody and exact embedded bytes; no new artifact acquisition or provider-job observation.",
            "force_cancel_result": "NOT_PREDICTED",
        }
        saved = self.save("prior-custody-verification.json", encoded(verified))
        self.prior_custody = {**verified, "verification_receipt": saved}

    def run_identity(self, run):
        for key, expected in (
            ("id", RUN), ("head_sha", CONTROL), ("head_branch", BRANCH),
            ("workflow_id", WORKFLOW_ID), ("path", WORKFLOW_PATH), ("name", WORKFLOW_NAME),
            ("event", "push"),
        ):
            same(run[key], expected, "run-" + key)
        for key in ("repository", "head_repository"):
            same(run[key]["id"], REPOSITORY_ID, "repository-id")
            same(run[key]["full_name"], REPOSITORY, "repository-name")

    def complete_jobs(self, document, response):
        need(type(document.get("jobs")) is list and type(document.get("total_count")) is int,
             "jobs-shape")
        need(document["total_count"] == len(document["jobs"]) <= 100
             and not response["pagination_link_present"], "incomplete-jobs-page")
        return document["jobs"]

    def preflight(self, number):
        snapshot = {"round": number, "started_at": stamp(), "status": "NOT_CONFIRMED"}
        self.preflights.append(snapshot)
        try:
            snapshot["age"] = queue_age()
            branch, _ = self.get("branch", "preflight-%d-branch" % number)
            same(branch["ref"], "refs/heads/" + BRANCH, "native-branch-ref")
            same(branch["object"]["type"], "commit", "native-branch-type")
            same(branch["object"]["sha"], CONTROL, "native-branch-sha")
            original, original_response = self.get("original_jobs", "preflight-%d-original-jobs" % number)
            original_jobs = self.complete_jobs(original, original_response)
            same(len(original_jobs), 1, "original-attempt-job-count")
            job = original_jobs[0]
            for key, expected in (
                ("id", ORIGINAL_JOB), ("run_id", RUN), ("run_attempt", 1), ("name", "native"),
                ("head_sha", CONTROL), ("head_branch", BRANCH),
                ("status", "completed"), ("conclusion", "failure"),
            ):
                same(job[key], expected, "original-job-" + key)
            latest, latest_response = self.get("latest_jobs", "preflight-%d-latest-jobs" % number)
            jobs = self.complete_jobs(latest, latest_response)
            same(latest["total_count"], 0, "latest-job-count")
            same(jobs, [], "latest-jobs-not-empty")
            run, _ = self.get("latest_run", "preflight-%d-latest-run" % number)
            self.run_identity(run)
            for key, expected in (
                ("status", "queued"), ("conclusion", None), ("run_attempt", 1),
                ("updated_at", QUEUED_AT), ("run_started_at", QUEUED_AT),
            ):
                same(run[key], expected, "queued-run-" + key)
            snapshot["age"] = queue_age()
            snapshot.update(status="ELIGIBLE_OBSERVED", latest_job_count=0,
                            original_job_id=ORIGINAL_JOB, original_job_conclusion="failure")
            self.eligible_rounds += 1
        except BaseException as error:
            snapshot["error"] = error_record(error)
            raise
        finally:
            snapshot["finished_at"] = stamp()
            snapshot["atomic_snapshot"] = False
            self.save("preflight-%d.json" % number, encoded(snapshot))

    def perform(self):
        queue_age()
        try:
            self.verify_prior_custody()
        except GuardMismatch as error:
            raise OperationalFailure("prior-custody-" + str(error)) from None
        controller, _ = self.get("controller", "original-controller")
        same(controller["sha"], CONTROL, "original-controller-commit")
        same(controller["tree"]["sha"], CONTROL_TREE, "original-controller-tree")
        self.preflight(1)
        self.preflight(2)
        need(self.remaining() >= 45, "insufficient-post-and-custody-budget")
        intent = {
            "schema": "p196.owned-queued-retry-force-cancel-intent.v1", "prepared_at": stamp(),
            "repository": REPOSITORY, "run_id": RUN, "expected_attempt_before_post": 1,
            "method": "POST", "route": ROUTES["force_cancel"], "maximum_post_attempts": 1,
            "age": queue_age(), "preflight_rounds": self.preflights,
            "controller_commit": CONTROL, "controller_tree": CONTROL_TREE,
            "original_failed_job_id": ORIGINAL_JOB, "failure_references": FAILURE_REFERENCES,
            "race_scope": RACE_SCOPE, "force_cancel": True, "retry_or_reactivation": False,
            "prior_custody": self.prior_custody, "ordinary_cancel_requested": False,
            "status": "INTENT_ONLY_NOT_A_PROVIDER_RESULT",
        }
        self.intent = self.save("force-cancel-request-intent.json", encoded(intent))
        queue_age()
        try:
            self.api("force_cancel", "force-cancel-response", method="POST")
        except BaseException as error:
            self.post_error = error_record(error)
            # The request may have reached the provider. Never issue another POST.
            if isinstance(error, Interrupted):
                raise
        if self.post_attempts != 1:
            raise OperationalFailure("cancel-dispatch-not-started")
        return self.poll()

    def poll(self):
        until = min(self.deadline, time.monotonic() + POLL_SECONDS)
        for number in range(1, MAX_POLLS + 1):
            if time.monotonic() >= until:
                break
            snapshot = {"poll": number, "started_at": stamp(), "atomic_snapshot": False,
                        "terminal_cancelled_observed": False}
            self.polls.append(snapshot)
            try:
                run, _ = self.get("latest_run", "poll-%d-latest-run" % number)
                self.run_identity(run)
                need(type(run.get("run_attempt")) is int and run["run_attempt"] >= 1,
                     "post-run-attempt-shape")
                document, response = self.get("latest_jobs", "poll-%d-latest-jobs" % number)
                jobs = self.complete_jobs(document, response)
                summaries = []
                for job in jobs:
                    same(job["run_id"], RUN, "post-job-run")
                    same(job["head_sha"], CONTROL, "post-job-head")
                    need(type(job.get("id")) is int and job["id"] > 0
                         and type(job.get("run_attempt")) is int and job["run_attempt"] >= 1
                         and type(job.get("status")) is str, "post-job-shape")
                    summaries.append({key: job.get(key) for key in
                                      ("id", "run_attempt", "status", "conclusion")})
                no_active = all(job["status"] == "completed" for job in jobs)
                observed = run["status"] == "completed" and run["conclusion"] == "cancelled" and no_active
                snapshot.update(run_attempt=run["run_attempt"], run_status=run["status"],
                                run_conclusion=run["conclusion"], latest_jobs=summaries,
                                latest_jobs_total_count=document["total_count"],
                                no_active_latest_jobs_observed=no_active,
                                terminal_cancelled_observed=observed)
            except BaseException as error:
                snapshot["error"] = error_record(error)
                if isinstance(error, Interrupted):
                    raise
            finally:
                snapshot["finished_at"] = stamp()
                self.save("poll-%d.json" % number, encoded(snapshot))
            if snapshot["terminal_cancelled_observed"]:
                return True
            remaining = min(until, self.deadline) - time.monotonic()
            if number < MAX_POLLS and remaining > 0:
                time.sleep(min(POLL_INTERVAL_SECONDS, remaining))
        return False


    def emit_frame(self, marker, value):
        need(time.monotonic() < self.start + TOTAL_SECONDS, "framing-total-deadline")
        raw = (marker + " " + json.dumps(value, ensure_ascii=True, sort_keys=True,
                                        separators=(",", ":"), allow_nan=False) + "\n").encode()
        need(self.stdout_bytes + len(raw) <= MAX_STDOUT_BYTES, "stdout-frame-bound")
        sys.stdout.buffer.write(raw)
        sys.stdout.buffer.flush()
        self.stdout_bytes += len(raw)

    def final_frames(self, terminal):
        selected = [("terminal-receipt", terminal)]
        if self.intent is not None:
            selected.append(("request-intent", self.intent))
        posts = [item for item in self.network if item["route"] == "force_cancel"]
        need(len(posts) <= 1, "framing-post-count")
        post = posts[0] if posts else {}
        if isinstance(post.get("raw_response"), dict):
            selected.append(("force-response", post["raw_response"]))
        prepared = []
        for role, item in selected:
            name = item["path"]
            need(re.fullmatch(r"[a-z0-9][a-z0-9._/-]*", name) is not None
                 and all(part not in ("", ".", "..") for part in name.split("/")),
                 "framing-evidence-path")
            path = self.root / name
            need(path.is_file() and not path.is_symlink()
                 and path.resolve(strict=True) == path
                 and path.stat().st_size <= MAX_FRAME_FILE_BYTES, "framing-file-type-or-bound")
            raw = path.read_bytes()
            same(identity(raw), {key: item[key] for key in ("bytes", "sha256", "git_blob")},
                 "framing-preimage")
            need(self.token.encode() not in raw and SECRET_TEXT.search(raw) is None,
                 "stdout-secret-output-blocked")
            prepared.append((role, item, raw))
        manifest = [{"role": role, **item} for role, item, _ in prepared]
        context = {
            "schema": "p196.owned-force-cancel-base64-frames.v1",
            "target_run_id": RUN, "force_post_attempts": self.post_attempts,
            "force_http_status": self.post_status,
            "provider_response_complete": post.get("response_complete", False),
            "provider_response_bytes_retained": isinstance(post.get("raw_response"), dict),
            "ordinary_cancel_requested": False,
            "cancellation_causation": "NOT_ESTABLISHED_BY_POST_AND_READ_OBSERVATIONS",
        }
        self.emit_frame("P196_FORCE_CLEANUP_FILES_BEGIN", {**context, "files": manifest})
        for index, (role, item, raw) in enumerate(prepared):
            count = max(1, (len(raw) + FRAME_BYTES - 1) // FRAME_BYTES)
            for part in range(count):
                offset = part * FRAME_BYTES
                chunk = raw[offset:offset + FRAME_BYTES]
                self.emit_frame("P196_FORCE_CLEANUP_FILE_FRAME", {
                    "file_index": index, "role": role, "path": item["path"],
                    "part": part, "parts": count, "offset_bytes": offset,
                    "decoded_bytes": len(chunk), "file_bytes": item["bytes"],
                    "file_sha256": item["sha256"], "chunk_sha256": hashlib.sha256(chunk).hexdigest(),
                    "base64": base64.b64encode(chunk).decode("ascii"),
                })
        self.emit_frame("P196_FORCE_CLEANUP_FILES_END", {
            **context, "complete_retained_files": len(prepared),
            "complete_retained_bytes": sum(len(raw) for _, _, raw in prepared),
            "manifest_identity": identity(encoded(manifest)),
        })
        return {**context, "complete": True, "files": manifest,
                "stdout_bytes": self.stdout_bytes,
                "scope": "Complete retained bytes only; an incomplete or unknown provider response remains incomplete or unknown."}


def interrupt(signum, _frame):
    raise Interrupted("signal-%d" % signum)


def hard_stop(_signum, _frame):
    os.write(2, b"P196_FORCE_CLEANUP_HARD_DEADLINE\n")
    os._exit(124)


def main():
    token = os.environ.pop("GH_TOKEN", "")
    cleanup = None
    receipt = {
        "schema": "p196.owned-queued-native-retry-force-cleanup.v1", "started_at": stamp(),
        "status": "NO_ACTION", "repository": REPOSITORY, "target_run_id": RUN,
        "original_failed_job_id": ORIGINAL_JOB, "original_failed_job_conclusion": "failure",
        "failure_references": FAILURE_REFERENCES, "race_scope": RACE_SCOPE,
        "native_execution_by_this_helper": False, "native_retry_requested": False,
        "cache_or_artifact_operation": False, "source_or_ref_or_main_write": False,
        "force_cancel": True, "maximum_cancel_posts": 1, "terminal_cancelled_observed": False,
        "ordinary_cancel_requested": False, "prior_custody_required": PRIOR_CUSTODY,
        "cancellation_causation": "NOT_ESTABLISHED_BY_POST_AND_READ_OBSERVATIONS",
        "bounds": {"total_seconds": TOTAL_SECONDS, "work_seconds": WORK_SECONDS,
                   "http_seconds": HTTP_SECONDS, "poll_seconds": POLL_SECONDS,
                   "maximum_polls": MAX_POLLS, "maximum_requests": MAX_REQUESTS,
                   "response_bytes": MAX_RESPONSE_BYTES, "wire_bytes": MAX_WIRE_BYTES,
                   "prior_blob_api_response_bytes": MAX_PRIOR_API_BYTES,
                   "frame_file_bytes": MAX_FRAME_FILE_BYTES, "stdout_bytes": MAX_STDOUT_BYTES},
    }
    exit_code = 1
    try:
        need(16 <= len(token) <= 4096 and "\n" not in token and "\r" not in token, "github-token-input")
        same(os.environ.get("GITHUB_REPOSITORY"), REPOSITORY, "cleanup-repository")
        same(os.environ.get("GITHUB_EVENT_NAME"), "push", "cleanup-event")
        same(os.environ.get("GITHUB_REF"), "refs/heads/" + CLEANUP_BRANCH, "cleanup-branch")
        need(re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")) is not None,
             "cleanup-controller-sha")
        for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
            need(re.fullmatch(r"[1-9][0-9]{0,19}", os.environ.get(key, "")) is not None,
                 "cleanup-runtime-id")
        need(int(os.environ["GITHUB_RUN_ID"]) != RUN, "cleanup-cannot-be-target-run")
        outer = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True) / EVIDENCE_NAME
        same(Path(os.environ["P196_EVIDENCE"]), outer, "cleanup-evidence-root")
        need(outer.is_dir() and not outer.is_symlink(), "cleanup-evidence-directory")
        root = outer / "cleanup"
        root.mkdir(mode=0o700)
        cleanup = Cleanup(root, token)
        receipt["cleanup_execution"] = {key: os.environ[key] for key in
            ("GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_REF")}
        cleanup.save("started.json", encoded(receipt))
        for signum in (signal.SIGALRM, signal.SIGTERM, signal.SIGINT):
            signal.signal(signum, interrupt)
        signal.setitimer(signal.ITIMER_REAL, WORK_SECONDS)
        observed = cleanup.perform()
        receipt["terminal_cancelled_observed"] = observed
        disposition = ("ACCEPTED" if cleanup.post_status == 202 else
                       "CONFLICT" if cleanup.post_status == 409 else
                       "RESPONSE_UNKNOWN" if cleanup.post_status is None else "REJECTED")
        receipt["post_disposition"] = disposition
        receipt["status"] = "FORCE_POST_" + disposition + ("_CANCELLED_OBSERVED" if observed else "_TERMINAL_UNCONFIRMED")
        exit_code = 0 if disposition == "ACCEPTED" and observed and not cleanup.custody_errors and cleanup.post_error is None else 1
    except BaseException as error:
        receipt["error"] = error_record(error)
        if cleanup is not None and cleanup.post_attempts:
            receipt["status"] = "FORCE_POST_ATTEMPTED_TERMINAL_UNCONFIRMED"
        else:
            receipt["status"] = "NO_ACTION"
        exit_code = 0 if isinstance(error, GuardMismatch) and not (cleanup and cleanup.post_attempts) else 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        if cleanup is not None:
            signal.signal(signal.SIGALRM, hard_stop)
            signal.setitimer(signal.ITIMER_REAL, max(0.001, cleanup.start + TOTAL_SECONDS - time.monotonic()))
            receipt.update(finished_at=stamp(), exit_code=exit_code,
                           cancel_post_attempts=cleanup.post_attempts,
                           cancel_http_status=cleanup.post_status, cancel_error=cleanup.post_error,
                           request_intent=cleanup.intent, prior_custody=cleanup.prior_custody, network=cleanup.network,
                           preflights=cleanup.preflights, polls=cleanup.polls,
                           custody_errors=cleanup.custody_errors,
                           wire_bytes_observed=cleanup.wire_bytes,
                           elapsed_seconds=time.monotonic() - cleanup.start)
            terminal = None
            try:
                terminal = cleanup.save("force-cleanup-receipt.json", encoded(receipt))
            except BaseException as error:
                receipt["status_before_custody_failure"] = receipt["status"]
                receipt["status"] = "CUSTODY_FAILED"
                receipt["custody_error"] = error_record(error)
                exit_code = exit_code or 74
            if terminal is not None:
                try:
                    framing = cleanup.final_frames(terminal)
                    cleanup.save("stdout-framing.json", encoded(framing))
                    receipt["stdout_framing_status"] = "COMPLETE_RETAINED_BYTES"
                except BaseException as error:
                    receipt["stdout_framing_status"] = "FAILED"
                    receipt["stdout_framing_error"] = error_record(error)
                    exit_code = exit_code or 74
                    try:
                        cleanup.save("stdout-framing-failure.json", encoded({
                            "original_terminal_receipt": terminal,
                            "original_terminal_status": receipt["status"],
                            "original_exit_code": receipt["exit_code"],
                            "final_exit_code": exit_code, "error": error_record(error),
                        }))
                    except BaseException:
                        print("P196_FORCE_CLEANUP_FRAMING_CUSTODY_FAILED", flush=True)
        summary = {key: receipt.get(key) for key in
                   ("status", "target_run_id", "cancel_post_attempts", "cancel_http_status",
                    "terminal_cancelled_observed", "original_failed_job_id",
                    "original_failed_job_conclusion")}
        summary.update(exit_code=exit_code, native_acceptance="NOT_CLAIMED",
                       read_post_race_is_not_cas=True, force_cancel=True,
                       ordinary_cancel_requested=False,
                       stdout_framing_status=receipt.get("stdout_framing_status"))
        print("P196_FORCE_CLEANUP_RESULT " + json.dumps(summary, sort_keys=True), flush=True)
        signal.setitimer(signal.ITIMER_REAL, 0)
        token = ""
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
