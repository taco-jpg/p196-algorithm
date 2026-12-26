#!/usr/bin/env python3
"""Observe only the fixed pre-archive D4 collector metadata routes; print safe request statuses."""
import json, os, resource, signal
import urllib.request, urllib.error, urllib.parse

REPO = "taco-jpg/p196-algorithm"
BRANCH = "research/e8-d4-split32-collector-metadata-diagnostic01"
WORKFLOW = ".github/workflows/research-e8-d4-split32-collector-metadata-diagnostic01.yml"
ORIGINAL_RUN = 51885075162
ORIGINAL_JOB = 160413237634
ORIGINAL_HEAD = "0a7beebd15b874555d4cc0f6954bad4c1d635c97"
ORIGINAL_BRANCH = "research/e8-hosted-d4-source028096-split32-01"
ORIGINAL_WORKFLOW = ".github/workflows/research-e8-hosted-d4-source028096-split32-01.yml"
COLLECTOR_RUN = 51887169257
COLLECTOR_JOB = 160419930507
COLLECTOR_HEAD = "0f2eb0dc882208f7ed7e0a2153ac9201b8d8142e"
COLLECTOR_TREE = "df7b65c0c21d80a76a50ac1e80df1c25435808c1"
COLLECTOR_BRANCH = "research/e8-d4-source028096-split32-result-original-collector01"
COLLECTOR_WORKFLOW = ".github/workflows/research-e8-d4-source028096-split32-result-original-collector01.yml"
MAX_METADATA_BYTES = 8 * 1024**2
MAX_REQUESTS = 8
TOKEN = None
CURRENT_PATH = ""
ALLOWED_PATHS = set()
REQUESTED_PATHS = set()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, hdrs, newurl):
        return None

class DiagnosticFailure(Exception):
    def __init__(self, status):
        self.status = status

def emit(status, path="", rate_limit=None):
    row = {"method": "GET", "path": path, "status": status}
    if rate_limit:
        row["rate_limit"] = rate_limit
    print(json.dumps(row, sort_keys=True, separators=(",", ":")), flush=True)

def require(condition):
    if not condition:
        raise DiagnosticFailure("FIXED_METADATA_VALIDATION_FAILED")

def stop(signum, frame):
    signal.setitimer(signal.ITIMER_REAL, 0)
    raise DiagnosticFailure("BOUNDED_WALL_LIMIT")

def safe_rate_limit(headers):
    result = {}
    for name in ("X-RateLimit-Limit", "X-RateLimit-Remaining",
                 "X-RateLimit-Used", "X-RateLimit-Reset", "Retry-After"):
        value = headers.get(name)
        if isinstance(value, str) and 0 < len(value) <= 20:
            if all(char in "0123456789" for char in value):
                result[name.lower()] = int(value)
    return result

def request(path):
    global CURRENT_PATH
    require(path in ALLOWED_PATHS)
    require(path not in REQUESTED_PATHS and len(REQUESTED_PATHS) < MAX_REQUESTS)
    require(path.startswith("/") and not path.startswith("//") and len(path) <= 512)
    CURRENT_PATH = path
    REQUESTED_PATHS.add(path)
    emit("REQUEST_STARTED", path)
    req = urllib.request.Request("https://api.github.com/repos/" + REPO + path,
        method="GET", headers={"Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json",
        "User-Agent": "e8-fixed-prearchive-metadata-diagnostic",
        "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(NoRedirect())
    try:
        with opener.open(req, timeout=45) as response:
            emit(response.status, path, safe_rate_limit(response.headers))
            require(response.status == 200)
            raw = response.read(MAX_METADATA_BYTES + 1)
            if len(raw) > MAX_METADATA_BYTES:
                raise DiagnosticFailure("METADATA_SIZE_LIMIT")
    except urllib.error.HTTPError as error:
        emit(error.code, path, safe_rate_limit(error.headers))
        error.close()
        raise DiagnosticFailure("HTTP_METADATA_FAILURE") from None
    except (urllib.error.URLError, TimeoutError, OSError):
        raise DiagnosticFailure("METADATA_TRANSPORT_FAILURE") from None
    try:
        value = json.loads(raw)
    except (ValueError, UnicodeError):
        raise DiagnosticFailure("INVALID_METADATA_JSON") from None
    require(type(value) is dict)
    return value

def history_path(run, branch):
    require(branch in (BRANCH, COLLECTOR_BRANCH))
    workflow_id = run.get("workflow_id")
    require(type(workflow_id) is int and 0 < workflow_id < 10**20)
    path = ("/actions/workflows/" + str(workflow_id) +
            "/runs?branch=" + urllib.parse.quote(branch, safe="") + "&per_page=100")
    ALLOWED_PATHS.add(path)
    return path

def require_single_run(history, run_id):
    require(history["total_count"] == len(history["workflow_runs"]) == 1)
    require(history["workflow_runs"][0]["id"] == run_id)

def main():
    global TOKEN
    try:
        require(__debug__)
        require(os.environ["GITHUB_REPOSITORY"] == REPO)
        require(os.environ["GITHUB_REF_NAME"] == BRANCH)
        require(os.environ["GITHUB_RUN_ATTEMPT"] == "1")
        require(os.environ["GITHUB_EVENT_NAME"] == "push")
        require(os.environ["GITHUB_JOB"] == "diagnose")
        current_run = int(os.environ["GITHUB_RUN_ID"])
        current_head = os.environ["GITHUB_SHA"]
        require(0 < current_run < 10**20)
        require(len(current_head) == 40 and all(c in "0123456789abcdef" for c in current_head))
        TOKEN = os.environ.pop("GH_TOKEN", "")
        require(bool(TOKEN))
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))
        resource.setrlimit(resource.RLIMIT_CPU, (600, 600))
        for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGALRM):
            signal.signal(sig, stop)
        signal.setitimer(signal.ITIMER_REAL, 1200)
        ALLOWED_PATHS.update((
            "/actions/runs/" + str(current_run),
            "/actions/runs/" + str(COLLECTOR_RUN),
            "/actions/runs/" + str(ORIGINAL_RUN),
            "/actions/runs/" + str(ORIGINAL_RUN) + "/jobs",
            "/git/commits/" + COLLECTOR_HEAD,
            "/actions/runs/" + str(COLLECTOR_RUN) + "/jobs",
        ))

        current = request("/actions/runs/" + str(current_run))
        require(current["id"] == current_run and current["head_sha"] == current_head)
        require(current["head_branch"] == BRANCH and current["path"] == WORKFLOW)
        require(current["run_attempt"] == 1)
        own_history = request(history_path(current, BRANCH))
        require_single_run(own_history, current_run)

        collector = request("/actions/runs/" + str(COLLECTOR_RUN))
        require(collector["id"] == COLLECTOR_RUN and collector["head_sha"] == COLLECTOR_HEAD)
        require(collector["head_branch"] == COLLECTOR_BRANCH and collector["path"] == COLLECTOR_WORKFLOW)
        require(collector["run_attempt"] == 1)
        require(collector["status"] == "completed" and collector["conclusion"] == "failure")
        history = request(history_path(collector, COLLECTOR_BRANCH))
        require_single_run(history, COLLECTOR_RUN)

        original = request("/actions/runs/" + str(ORIGINAL_RUN))
        require(original["id"] == ORIGINAL_RUN and original["head_sha"] == ORIGINAL_HEAD)
        require(original["run_attempt"] == 1)
        require(original["status"] == "completed" and original["conclusion"] == "success")
        require(original["head_branch"] == ORIGINAL_BRANCH and original["path"] == ORIGINAL_WORKFLOW)
        jobs = request("/actions/runs/" + str(ORIGINAL_RUN) + "/jobs")
        require(len(jobs["jobs"]) == 1 and jobs["jobs"][0]["id"] == ORIGINAL_JOB)
        require(jobs["jobs"][0]["conclusion"] == "success")
        source = request("/git/commits/" + COLLECTOR_HEAD)
        require(source["sha"] == COLLECTOR_HEAD and source["tree"]["sha"] == COLLECTOR_TREE)
        collector_jobs = request("/actions/runs/" + str(COLLECTOR_RUN) + "/jobs")
        require(len(collector_jobs["jobs"]) == 1 and collector_jobs["jobs"][0]["id"] == COLLECTOR_JOB)
        require(collector_jobs["jobs"][0]["conclusion"] == "failure")
        require(len(REQUESTED_PATHS) == MAX_REQUESTS)
        emit("METADATA_DIAGNOSTIC_COMPLETE", CURRENT_PATH)
        return 0
    except DiagnosticFailure as error:
        emit(error.status, CURRENT_PATH)
        return 1
    except BaseException:
        emit("LOCAL_METADATA_DIAGNOSTIC_FAILURE", CURRENT_PATH)
        return 1
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        TOKEN = None

if __name__ == "__main__":
    raise SystemExit(main())
