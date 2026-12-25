#!/usr/bin/env python3
"""Cancel at most one precisely bound stalled queued retry; no force-cancel."""
from __future__ import annotations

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
CLEANUP_BRANCH = "maintenance/subject-migration-native-queue-cleanup-20261225"
WORKFLOW_ID = 467499073
WORKFLOW_PATH = ".github/workflows/subject-migration.yml"
WORKFLOW_NAME = "Verify physical migration native inputs"
QUEUED_AT = "2026-12-25T08:03:38Z"
MINIMUM_AGE_SECONDS = 1800
EVIDENCE_NAME = "native-queue-cleanup-51707347346"
API = "https://api.github.com/repos/" + REPOSITORY
ROUTES = {
    "controller": "/git/commits/" + CONTROL,
    "branch": "/git/ref/heads/" + BRANCH,
    "original_jobs": "/actions/runs/51707347346/attempts/1/jobs?per_page=100",
    "latest_jobs": "/actions/runs/51707347346/jobs?filter=latest&per_page=100",
    "latest_run": "/actions/runs/51707347346",
    "cancel": "/actions/runs/51707347346/cancel",
}
TOTAL_SECONDS = 360
WORK_SECONDS = 330
HTTP_SECONDS = 15
POLL_SECONDS = 120
POLL_INTERVAL_SECONDS = 10
MAX_POLLS = 8
MAX_REQUESTS = 26
MAX_RESPONSE_BYTES = 256 * 1024
MAX_WIRE_BYTES = 8 * 1024 * 1024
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
        need((method == "GET" and route != "cancel") or (method == "POST" and route == "cancel"),
             "fixed-api-method")
        need(len(self.network) < MAX_REQUESTS, "request-count-bound")
        if method == "POST":
            need(self.post_attempts == 0 and self.eligible_rounds == 2 and self.intent is not None,
                 "single-cancel-intent-required")
        number = len(self.network) + 1
        record = {"sequence": number, "route": route, "method": method,
                  "started_at": stamp(), "status": "started", "response_complete": False}
        self.network.append(record)
        request = urllib.request.Request(
            API + ROUTES[route], data=b"" if method == "POST" else None, method=method,
            headers={"Authorization": "Bearer " + self.token,
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "User-Agent": "p196-owned-stalled-queue-cleanup",
                     "Accept-Encoding": "identity", "Cache-Control": "no-cache"},
        )
        response, chunks, total, error = None, [], 0, None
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
                     and int(length) <= MAX_RESPONSE_BYTES, "response-content-length")
            while True:
                self.remaining()
                chunk = response.read(min(65536, MAX_RESPONSE_BYTES + 1 - total))
                if not chunk:
                    break
                chunks.append(chunk)
                total += len(chunk)
                self.wire_bytes += len(chunk)
                need(total <= MAX_RESPONSE_BYTES and self.wire_bytes <= MAX_WIRE_BYTES,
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
        controller, _ = self.get("controller", "original-controller")
        same(controller["sha"], CONTROL, "original-controller-commit")
        same(controller["tree"]["sha"], CONTROL_TREE, "original-controller-tree")
        self.preflight(1)
        self.preflight(2)
        need(self.remaining() >= 45, "insufficient-post-and-custody-budget")
        intent = {
            "schema": "p196.owned-queued-retry-cancel-intent.v1", "prepared_at": stamp(),
            "repository": REPOSITORY, "run_id": RUN, "expected_attempt_before_post": 1,
            "method": "POST", "route": ROUTES["cancel"], "maximum_post_attempts": 1,
            "age": queue_age(), "preflight_rounds": self.preflights,
            "controller_commit": CONTROL, "controller_tree": CONTROL_TREE,
            "original_failed_job_id": ORIGINAL_JOB, "failure_references": FAILURE_REFERENCES,
            "race_scope": RACE_SCOPE, "force_cancel": False, "retry_or_reactivation": False,
            "status": "INTENT_ONLY_NOT_A_PROVIDER_RESULT",
        }
        self.intent = self.save("cancel-request-intent.json", encoded(intent))
        queue_age()
        try:
            self.api("cancel", "cancel-response", method="POST")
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


def interrupt(signum, _frame):
    raise Interrupted("signal-%d" % signum)


def hard_stop(_signum, _frame):
    os.write(2, b"P196_QUEUE_CLEANUP_HARD_DEADLINE\n")
    os._exit(124)


def main():
    token = os.environ.pop("GH_TOKEN", "")
    cleanup = None
    receipt = {
        "schema": "p196.owned-queued-native-retry-cleanup.v1", "started_at": stamp(),
        "status": "NO_ACTION", "repository": REPOSITORY, "target_run_id": RUN,
        "original_failed_job_id": ORIGINAL_JOB, "original_failed_job_conclusion": "failure",
        "failure_references": FAILURE_REFERENCES, "race_scope": RACE_SCOPE,
        "native_execution_by_this_helper": False, "native_retry_requested": False,
        "cache_or_artifact_operation": False, "source_or_ref_or_main_write": False,
        "force_cancel": False, "maximum_cancel_posts": 1, "terminal_cancelled_observed": False,
        "cancellation_causation": "NOT_ESTABLISHED_BY_POST_AND_READ_OBSERVATIONS",
        "bounds": {"total_seconds": TOTAL_SECONDS, "work_seconds": WORK_SECONDS,
                   "http_seconds": HTTP_SECONDS, "poll_seconds": POLL_SECONDS,
                   "maximum_polls": MAX_POLLS, "maximum_requests": MAX_REQUESTS,
                   "response_bytes": MAX_RESPONSE_BYTES, "wire_bytes": MAX_WIRE_BYTES},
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
        receipt["status"] = "POST_" + disposition + ("_CANCELLED_OBSERVED" if observed else "_TERMINAL_UNCONFIRMED")
        exit_code = 0 if disposition == "ACCEPTED" and observed and not cleanup.custody_errors and cleanup.post_error is None else 1
    except BaseException as error:
        receipt["error"] = error_record(error)
        if cleanup is not None and cleanup.post_attempts:
            receipt["status"] = "POST_ATTEMPTED_TERMINAL_UNCONFIRMED"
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
                           request_intent=cleanup.intent, network=cleanup.network,
                           preflights=cleanup.preflights, polls=cleanup.polls,
                           custody_errors=cleanup.custody_errors,
                           wire_bytes_observed=cleanup.wire_bytes,
                           elapsed_seconds=time.monotonic() - cleanup.start)
            try:
                cleanup.save("cleanup-receipt.json", encoded(receipt))
            except BaseException as error:
                receipt["status_before_custody_failure"] = receipt["status"]
                receipt["status"] = "CUSTODY_FAILED"
                receipt["custody_error"] = error_record(error)
                exit_code = exit_code or 74
        summary = {key: receipt.get(key) for key in
                   ("status", "target_run_id", "cancel_post_attempts", "cancel_http_status",
                    "terminal_cancelled_observed", "original_failed_job_id",
                    "original_failed_job_conclusion")}
        summary.update(exit_code=exit_code, native_acceptance="NOT_CLAIMED", read_post_race_is_not_cas=True)
        print("P196_QUEUE_CLEANUP_RESULT " + json.dumps(summary, sort_keys=True), flush=True)
        signal.setitimer(signal.ITIMER_REAL, 0)
        token = ""
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
