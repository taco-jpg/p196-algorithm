#!/usr/bin/env python3
"""Submit at most one normal cancel request for one fully bound old native run."""
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import sys
import traceback
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
API = "https://api.github.com"
PREFIX = "/repos/" + REPOSITORY
RETIREMENT_BRANCH = "maintenance/subject-migration-native-retirement-20261225"
WORKFLOW_PATH = ".github/workflows/retire-native-run.yml"
NATIVE_GROUP = "p196-physical-subject-migration"
SEAL_PATH = "docs/audit/migrations/final-full-gate/final-binding.json"
OLD = {
    "run_id": 51860044015,
    "run_attempt": 1,
    "job_id": 160332652114,
    "head_sha": "f4bbf419965e21a99824e560a666ff0ad15d328e",
    "head_branch": "maintenance/subject-migration-final-continuation-20261225",
    "workflow_path": ".github/workflows/subject-migration-final.yml",
}
CANCEL_PATH = PREFIX + "/actions/runs/51860044015/cancel"
MAX_RESPONSE = 4 * 1024 * 1024
API_VERSION = "2026-03-10"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def identity(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique_object)


def write_bytes(path, data):
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())


def write_json(path, value):
    write_bytes(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


def valid_identity(value):
    return (
        isinstance(value, dict)
        and type(value.get("bytes")) is int and value["bytes"] > 0
        and re.fullmatch(r"[0-9a-f]{40}", str(value.get("git_blob", ""))) is not None
        and re.fullmatch(r"[0-9a-f]{64}", str(value.get("sha256", ""))) is not None
    )


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class APIClient:
    def __init__(self, token, evidence, result):
        self.token, self.evidence, self.result = token, evidence, result
        self.sequence = 0
        self.opener = urllib.request.build_opener(
            urllib.request.ProxyHandler({}), NoRedirect()
        )

    def request(self, label, path, method="GET"):
        require(path.startswith(PREFIX + "/") or path == PREFIX, "Off-repository API path")
        require(method == "GET" or (method == "POST" and path == CANCEL_PATH),
                "Only the designated normal cancellation POST is permitted")
        require(method != "GET" or "/logs" not in path and "/artifacts" not in path
                and "/caches" not in path, "Original evidence endpoints are excluded")
        self.sequence += 1
        require(self.sequence <= 20, "Metadata request bound exceeded")
        name = f"{self.sequence:02d}-{label}"
        descriptor = {"method": method, "url": API + path, "started_at": now()}
        write_json(self.evidence / (name + ".request.json"), descriptor)
        if method == "POST":
            require(self.result["cancel_post_attempts"] == 0, "Cancellation already attempted")
            write_json(self.evidence / "cancel-post-intent.json", {
                "method": "POST", "url": API + CANCEL_PATH,
                "old": OLD, "recorded_at": now(), "automatic_retry": False,
            })
            self.result["cancel_post_attempts"] = 1
            self.result["cancel_delivery"] = "unknown-until-response"
        request = urllib.request.Request(
            API + path, data=b"" if method == "POST" else None, method=method,
            headers={"Authorization": "Bearer " + self.token,
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": API_VERSION,
                     "User-Agent": "p196-one-shot-native-retirement"},
        )
        try:
            response = self.opener.open(request, timeout=10)
        except urllib.error.HTTPError as error:
            response = error
        if method == "POST":
            self.result["cancel_http_status"] = response.code
            self.result["cancel_delivery"] = (
                "provider-accepted-202" if response.code == 202
                else "provider-response-non-202"
            )
        with response:
            raw = response.read(MAX_RESPONSE + 1)
            descriptor.update(
                status=response.code, finished_at=now(),
                request_id=response.headers.get("X-GitHub-Request-Id"),
                response_date=response.headers.get("Date"),
                truncated=len(raw) > MAX_RESPONSE,
                response_identity=identity(raw),
            )
        write_bytes(self.evidence / (name + ".response.bin"), raw)
        write_json(self.evidence / (name + ".response.json"), descriptor)
        self.result["requests"].append(descriptor)
        require(not descriptor["truncated"], "API response exceeded the bound")
        expected = 202 if method == "POST" else 200
        require(descriptor["status"] == expected,
                f"{method} {path}: HTTP {descriptor['status']}; no retry or escalation")
        return None if method == "POST" else parse(raw)


def check_run(value, expected, repository_id):
    for key in ("run_id", "run_attempt", "head_sha", "head_branch"):
        actual_key = "id" if key == "run_id" else key
        if key in ("run_id", "run_attempt"):
            require(type(value.get(actual_key)) is int, "Noninteger run field: " + key)
        require(value.get(actual_key) == expected[key], "Run identity mismatch: " + key)
    require(value.get("event") == "push", "Run event must be push")
    require(value.get("path", "").split("@", 1)[0] == expected["workflow_path"],
            "Workflow path mismatch")
    for key in ("repository", "head_repository"):
        repo = value.get(key, {})
        require(repo.get("full_name") == REPOSITORY and repo.get("id") == repository_id,
                "Run repository mismatch: " + key)


def validate_binding(binding):
    require(binding.get("schema") == "p196.native-retirement-binding.v1", "Binding schema")
    require(binding.get("status") == "BOUND_AFTER_INDEPENDENT_REVIEW", "Binding is unbound")
    require(binding.get("repository") == REPOSITORY, "Binding repository")
    require(json.dumps(binding.get("old"), sort_keys=True) == json.dumps(OLD, sort_keys=True),
            "The original run tuple is immutable")
    require(json.dumps(binding.get("native_concurrency"), sort_keys=True) ==
            json.dumps({"group": NATIVE_GROUP, "cancel-in-progress": False}, sort_keys=True),
            "Native concurrency changed")
    for name in ("source_seal", "source_seal_review", "native_controller_review"):
        require(valid_identity(binding.get(name)), "Missing genuine reviewed binding: " + name)
    candidate = binding["candidate"]
    for key in ("commit", "tree"):
        require(re.fullmatch(r"[0-9a-f]{40}", str(candidate.get(key, ""))), "Candidate " + key)
    require(candidate["commit"] != "d10729996a6029dd1923e1dff46e296ead11b665",
            "Replacement candidate must be the new integrated source")
    replacement = binding["replacement"]
    require(type(replacement.get("run_id")) is int and replacement["run_id"] > 0
            and replacement["run_id"] != OLD["run_id"], "Replacement run ID")
    require(type(replacement.get("run_attempt")) is int and replacement["run_attempt"] == 1,
            "Replacement must be first attempt")
    for key in ("head_sha", "controller_tree"):
        require(re.fullmatch(r"[0-9a-f]{40}", str(replacement.get(key, ""))),
                "Replacement " + key)
    require(replacement["head_sha"] != OLD["head_sha"], "Old controller is not a replacement")
    require(isinstance(replacement.get("head_branch"), str)
            and re.fullmatch(r"maintenance/[A-Za-z0-9._/-]+", replacement["head_branch"])
            and replacement["head_branch"] != RETIREMENT_BRANCH, "Replacement branch")
    require(replacement.get("workflow_path") == OLD["workflow_path"], "Replacement workflow")
    require(valid_identity(replacement.get("workflow")), "Replacement workflow body pin")
    return candidate, replacement


def run(binding, api, result, evidence):
    candidate, replacement = validate_binding(binding)
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Runner repository")
    require(os.environ.get("GITHUB_API_URL") == API, "Runner API host")
    require(os.environ.get("GITHUB_SERVER_URL") == "https://github.com", "Runner server")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Retirement event")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + RETIREMENT_BRANCH, "Retirement branch")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Retirement reruns are rejected")
    require(os.environ.get("GITHUB_WORKFLOW_REF") ==
            REPOSITORY + "/" + WORKFLOW_PATH + "@refs/heads/" + RETIREMENT_BRANCH,
            "Retirement workflow reference")
    self_id = int(os.environ["GITHUB_RUN_ID"])
    repository_id = int(os.environ["GITHUB_REPOSITORY_ID"])
    require(self_id not in (OLD["run_id"], replacement["run_id"]), "Control is not a native run")
    repo = api.request("repository", PREFIX)
    require(repo.get("full_name") == REPOSITORY and repo.get("id") == repository_id,
            "Authenticated repository identity")
    own = api.request("control-run", PREFIX + f"/actions/runs/{self_id}")
    check_run(own, {"run_id": self_id, "run_attempt": 1,
                   "head_sha": os.environ["GITHUB_SHA"], "head_branch": RETIREMENT_BRANCH,
                   "workflow_path": WORKFLOW_PATH}, repository_id)
    query = urllib.parse.urlencode({
        "branch": RETIREMENT_BRANCH, "event": "push", "per_page": 2, "page": 1,
    })
    same = api.request("one-control-run", PREFIX + f"/actions/workflows/{own['workflow_id']}/runs?" + query)
    require(same.get("total_count") == 1 and len(same.get("workflow_runs", [])) == 1
            and same["workflow_runs"][0].get("id") == self_id,
            "The designated retirement branch must have exactly one push run")
    old = api.request("old-run", PREFIX + f"/actions/runs/{OLD['run_id']}")
    check_run(old, OLD, repository_id)
    jobs = api.request("old-attempt-jobs",
                       PREFIX + f"/actions/runs/{OLD['run_id']}/attempts/1/jobs?per_page=100&page=1")
    require(type(jobs.get("total_count")) is int
            and jobs["total_count"] == len(jobs.get("jobs", []))
            and jobs["total_count"] <= 100, "Old attempt jobs must be complete")
    matches = [job for job in jobs["jobs"] if job.get("id") == OLD["job_id"]]
    require(len(matches) == 1, "Exact old job is absent or ambiguous in attempt 1")
    job = matches[0]
    require(job.get("run_id") == OLD["run_id"] and job.get("head_sha") == OLD["head_sha"]
            and job.get("head_branch") == OLD["head_branch"], "Old job identity mismatch")
    new = api.request("replacement-run", PREFIX + f"/actions/runs/{replacement['run_id']}")
    check_run(new, replacement, repository_id)
    commit = api.request("candidate-commit", PREFIX + "/git/commits/" + candidate["commit"])
    require(commit.get("sha") == candidate["commit"]
            and commit.get("tree", {}).get("sha") == candidate["tree"], "Candidate tree binding")
    control = api.request("replacement-commit", PREFIX + "/git/commits/" + replacement["head_sha"])
    require(control.get("sha") == replacement["head_sha"]
            and control.get("tree", {}).get("sha") == replacement["controller_tree"],
            "Replacement controller tree")
    tree = api.request("replacement-tree",
                       PREFIX + "/git/trees/" + replacement["controller_tree"] + "?recursive=1")
    require(tree.get("sha") == replacement["controller_tree"] and tree.get("truncated") is False,
            "Complete replacement controller tree required")
    entries = tree.get("tree", [])
    for path, pin in ((replacement["workflow_path"], replacement["workflow"]),
                      (SEAL_PATH, binding["source_seal"])):
        matches = [entry for entry in entries if entry.get("path") == path]
        require(len(matches) == 1 and matches[0].get("mode") == "100644"
                and matches[0].get("type") == "blob"
                and matches[0].get("sha") == pin["git_blob"]
                and matches[0].get("size") == pin["bytes"], "Controller source pin: " + path)
    source = api.request("replacement-workflow", PREFIX + "/git/blobs/" + replacement["workflow"]["git_blob"])
    require(source.get("encoding") == "base64", "Workflow blob encoding")
    workflow = base64.b64decode("".join(source["content"].split()), validate=True)
    require(identity(workflow) == replacement["workflow"], "Complete replacement workflow identity")
    write_bytes(evidence / "replacement-workflow.yml", workflow)
    text = workflow.decode("utf-8")
    require(len(re.findall(r"(?m)^[ \t]*concurrency:", text)) == 1
            and "\nconcurrency:\n  group: " + NATIVE_GROUP +
            "\n  cancel-in-progress: false\n" in "\n" + text,
            "Replacement must preserve the exact native concurrency group")
    for key, value in (("P196_CANDIDATE_COMMIT", candidate["commit"]),
                       ("P196_CANDIDATE_TREE", candidate["tree"]),
                       ("P196_FINAL_BINDING_SHA256", binding["source_seal"]["sha256"])):
        require(re.findall(r"(?m)^  " + re.escape(key) + r": ([^\r\n]+)$", text) == [value],
                "Replacement source binding: " + key)
    for role in ("source_seal_review", "native_controller_review"):
        pin = binding[role]
        review = api.request(role, PREFIX + "/git/blobs/" + pin["git_blob"])
        require(review.get("encoding") == "base64", "Review blob encoding: " + role)
        review_bytes = base64.b64decode("".join(review["content"].split()), validate=True)
        require(identity(review_bytes) == pin, "Complete review identity: " + role)
        write_bytes(evidence / (role + ".original"), review_bytes)
    result["preconditions_verified"] = True
    result["old_observed"] = {key: old.get(key) for key in ("id", "run_attempt", "status", "conclusion")}
    result["replacement_observed"] = {key: new.get(key) for key in ("id", "run_attempt", "status", "conclusion")}
    if old.get("status") == "completed":
        result["status"] = "no-op-old-already-terminal"
        return
    require(old.get("status") == "in_progress", "Old run is not active or terminal")
    require(new.get("status") in ("queued", "pending") and new.get("conclusion") is None,
            "Replacement is not queued behind the native concurrency gate")
    new = api.request("replacement-final-check", PREFIX + f"/actions/runs/{replacement['run_id']}")
    old = api.request("old-final-check", PREFIX + f"/actions/runs/{OLD['run_id']}")
    check_run(new, replacement, repository_id)
    check_run(old, OLD, repository_id)
    result["old_observed"] = {key: old.get(key) for key in ("id", "run_attempt", "status", "conclusion")}
    result["replacement_observed"] = {key: new.get(key) for key in ("id", "run_attempt", "status", "conclusion")}
    if old.get("status") == "completed":
        result["status"] = "no-op-old-became-terminal"
        return
    require(old.get("status") == "in_progress"
            and new.get("status") in ("queued", "pending") and new.get("conclusion") is None,
            "Final native run state guard")
    api.request("cancel-once", CANCEL_PATH, method="POST")
    result["cancel_delivery"] = "provider-accepted-202"
    result["status"] = "cancel-request-accepted-terminal-outcome-unobserved"


def deadline_expired(*_):
    raise TimeoutError("150-second control limit")


def main():
    evidence = Path(os.environ["P196_RETIREMENT_EVIDENCE"])
    evidence.mkdir(parents=True, exist_ok=True)
    result = {
        "schema": "p196.native-retirement-result.v1", "status": "started",
        "started_at": now(), "old": OLD, "cancel_post_attempts": 0,
        "cancel_delivery": "not-attempted", "cancel_http_status": None,
        "preconditions_verified": False,
        "requests": [], "native_acceptance": False, "main_updated": False,
        "original_evidence_acquisitions": 0,
        "original_terminal_custody_owner": "Root244/physical234",
        "original_terminal_or_artifact_outcome": None,
    }
    exit_code = 1
    try:
        write_json(evidence / "control-started.json", {
            "started_at": result["started_at"],
            "provider": {key: os.environ.get(key) for key in (
                "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_RUN_ID",
                "GITHUB_RUN_ATTEMPT", "GITHUB_WORKFLOW_REF")},
        })
        require(len(sys.argv) == 2, "Usage: retire_native_run.py retirement-binding.json")
        binding_path = Path(sys.argv[1])
        require(binding_path.is_file() and not binding_path.is_symlink(), "Ordinary binding file")
        raw = binding_path.read_bytes()
        require(len(raw) <= 65536, "Binding size limit")
        write_bytes(evidence / "binding.original.json", raw)
        result["binding_identity"] = identity(raw)
        result["script_identity"] = identity(Path(__file__).read_bytes())
        token = os.environ.pop("GH_TOKEN", "")
        require(bool(token), "Only this workflow's GITHUB_TOKEN is accepted")
        signal.signal(signal.SIGALRM, deadline_expired)
        signal.alarm(150)
        run(parse(raw), APIClient(token, evidence, result), result, evidence)
        exit_code = 0
    except Exception as error:
        result["status"] = "failed"
        result["error"] = {"type": type(error).__name__, "message": str(error)}
        write_bytes(evidence / "failure.txt", traceback.format_exc().encode())
    finally:
        signal.alarm(0)
        result["finished_at"] = now()
        result["exit_code"] = exit_code
        write_json(evidence / "result.json", result)
        print(json.dumps({"status": result["status"], "cancel_post_attempts": result["cancel_post_attempts"],
                          "native_acceptance": False, "exit_code": exit_code}, sort_keys=True))
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
