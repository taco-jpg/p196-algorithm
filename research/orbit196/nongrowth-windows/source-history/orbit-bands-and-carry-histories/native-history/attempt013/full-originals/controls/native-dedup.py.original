#!/usr/bin/env python3
"""Prevent a second native execution for the same workflow and exact commit."""
import json
import os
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
    }
    def emit(execute):
        (root / "deduplication.json").write_text(json.dumps(record, indent=2) + "\n")
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
            out.write("execute=" + ("true" if execute else "false") + "\n")
        print(json.dumps({k: record[k] for k in ("status", "run_id", "commit")}))

    def api(path):
        request = urllib.request.Request(
            "https://api.github.com/repos/" + record["repository"] + path,
            headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "User-Agent": "p196-native-exact-commit-deduplication"},
        )
        with urllib.request.urlopen(request, timeout=30) as response:
            return json.load(response)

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
        record["execute"] = False
        emit(False)
        raise SystemExit(1)

if __name__ == "__main__":
    main()
