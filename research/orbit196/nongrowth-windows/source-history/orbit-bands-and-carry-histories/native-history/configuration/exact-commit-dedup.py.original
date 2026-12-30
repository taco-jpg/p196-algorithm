#!/usr/bin/env python3
"""Prevent a second native execution for the same workflow and exact commit."""
import json
import os
import time
import urllib.error
from pathlib import Path
import urllib.parse
import urllib.request

def execution_decision(current_id, current_sha, workflow_id, attempt, runs):
    if attempt != 1:
        return {"execute": False, "reason": "REPEATED_RUN_ATTEMPT", "prior_run_ids": [current_id]}
    prior = sorted({
        int(row["id"]) for row in runs
        if row.get("head_sha") == current_sha
        and int(row.get("workflow_id", -1)) == workflow_id
        and int(row["id"]) < current_id
    })
    return {
        "execute": not prior,
        "reason": "NO_EARLIER_EXACT_COMMIT_RUN" if not prior else "EARLIER_EXACT_COMMIT_RUN_EXISTS",
        "prior_run_ids": prior,
    }

def retry_delay(code, headers, attempt, now, budget):
    """Return a bounded delay only for transient errors or explicit rate limits."""
    retry_after = headers.get('Retry-After')
    remaining = headers.get('X-RateLimit-Remaining')
    try:
        if retry_after is not None and (code == 429 or code == 403):
            delay = max(0.0, float(retry_after))
        elif code == 403 and remaining == '0':
            delay = max(0.0, float(headers['X-RateLimit-Reset']) - now) + 1.0
        elif code in (408, 429, 500, 502, 503, 504):
            delay = float(2 ** attempt)
        else:
            return None
    except (KeyError, ValueError, TypeError):
        return None
    return delay if delay <= budget else None

def main():
    root = Path(os.environ["RUNNER_TEMP"]) / "p196-2fda-native162" / "evidence"
    root.mkdir(parents=True, exist_ok=True)
    record = {
        "schema": "p196.cp162.native-exact-commit-deduplication.v1",
        "status": "CHECKING",
        "run_id": int(os.environ["GITHUB_RUN_ID"]),
        "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "commit": os.environ["GITHUB_SHA"],
        "repository": os.environ["GITHUB_REPOSITORY"],
        "native_proof_invocations_in_guard": 0,
        "accepted_provider_compilations_in_guard": 0,
        "api_requests": 0,
        "api_failures": [],
    }
    def emit(execute):
        (root / "deduplication.json").write_text(json.dumps(record, indent=2) + "\n")
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            out.write("execute=" + ("true" if execute else "false") + "\n")
        print(json.dumps({k: record[k] for k in ("status", "run_id", "commit")}))

    deadline = time.monotonic() + 480.0

    def api(path):
        request = urllib.request.Request(
            "https://api.github.com/repos/" + record["repository"] + path,
            headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "User-Agent": "p196-native-exact-commit-deduplication"},
        )
        record['last_api_path'] = path
        for attempt in range(4):
            record['api_requests'] += 1
            try:
                with urllib.request.urlopen(request, timeout=30) as response:
                    return json.load(response)
            except urllib.error.HTTPError as exc:
                wait = retry_delay(exc.code, exc.headers, attempt, time.time(),
                                   max(0.0, deadline - time.monotonic()))
                record['api_failures'].append({
                    'path': path, 'attempt': attempt + 1, 'http_status': exc.code,
                    'rate_limit_remaining': exc.headers.get('X-RateLimit-Remaining'),
                    'rate_limit_reset': exc.headers.get('X-RateLimit-Reset'),
                    'retry_after': exc.headers.get('Retry-After'),
                    'retry_delay_seconds': wait if attempt < 3 else None,
                })
                if wait is None or attempt == 3:
                    raise
                stop = time.monotonic() + wait
                while time.monotonic() < stop:
                    time.sleep(min(30.0, stop - time.monotonic()))
            except (TimeoutError, urllib.error.URLError) as exc:
                wait = float(2 ** attempt)
                record['api_failures'].append({
                    'path': path, 'attempt': attempt + 1, 'error_type': type(exc).__name__,
                    'retry_delay_seconds': wait if attempt < 3 else None,
                })
                if attempt == 3 or wait > deadline - time.monotonic():
                    raise
                time.sleep(wait)

    try:
        current = api("/actions/runs/" + str(record["run_id"]))
        assert int(current["id"]) == record["run_id"]
        assert current["head_sha"] == record["commit"]
        workflow_id = int(current["workflow_id"])
        runs = []
        for page in range(1, 101):
            query = urllib.parse.urlencode({
                "head_sha": record["commit"], "per_page": 100, "page": page
            })
            response = api("/actions/workflows/" + str(workflow_id) + "/runs?" + query)
            batch = response["workflow_runs"]
            runs.extend(batch)
            if len(batch) < 100:
                break
        else:
            raise RuntimeError("Workflow history exceeds the bounded complete-read limit")
        decision = execution_decision(
            record["run_id"], record["commit"], workflow_id, record["run_attempt"], runs
        )
        record.update(decision)
        record["workflow_id"] = workflow_id
        record["history_rows_read"] = len(runs)
        record["status"] = "EXECUTE_ORIGINAL_RUN" if decision["execute"] else "SKIP_DUPLICATE_NO_NATIVE_EXECUTION"
        emit(decision["execute"])
    except Exception as exc:
        record["status"] = "BLOCKED_DEDUPLICATION_CHECK"
        record["error_type"] = type(exc).__name__
        if isinstance(exc, urllib.error.HTTPError):
            record["error_http_status"] = exc.code
            record["error_http_reason"] = str(exc.reason)[:160]
        record["execute"] = False
        emit(False)
        raise SystemExit(1)

if __name__ == "__main__":
    main()
