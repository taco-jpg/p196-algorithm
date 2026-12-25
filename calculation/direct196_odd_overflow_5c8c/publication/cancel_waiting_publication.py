#!/usr/bin/env python3
"""Cancel only one exact own unstarted publication attempt before replacement."""
from __future__ import annotations
import importlib.util
import json
import os
from pathlib import Path
import time
import urllib.request

import publish_checked_catalog as P

ROOT = Path(__file__).resolve().parents[3]
PREFIX = "calculation/direct196_odd_overflow_5c8c"
REPOSITORY = "taco-jpg/p196-algorithm"
OWN_BRANCH = "research/direct196-a-cancel-obsolete-runtime6-5c8c105226cc"
OLD_RUN = 51689808630
OLD_SOURCE = "459db7afa313ae4810012b8710318c2fafaac423"
OLD_BRANCH = "research/direct196-a-publish-runtime6-5c8c105226cc"
OLD_WORKFLOW = 467281354
EXPORTER_SHA = "794cc8a1c2ddc95fb1154df2bd2eb3adde38b88e79c1d3345ce5b10d7c147876"


def validate_origin(run, jobs):
    P.need(run["id"] == OLD_RUN and run["head_sha"] == OLD_SOURCE
           and run["head_branch"] == OLD_BRANCH and run["event"] == "push"
           and run["workflow_id"] == OLD_WORKFLOW and run["run_attempt"] == 1,
           "only the exact own original attempt may be superseded")
    P.need(jobs["total_count"] == 0 and jobs["jobs"] == [],
           "the previous attempt has jobs; no replacement may proceed")


def cancelled_without_jobs(run, jobs):
    validate_origin(run, jobs)
    return run["status"] == "completed" and run["conclusion"] == "cancelled"


def main():
    P.need(os.environ["GITHUB_REF"] == "refs/heads/" + OWN_BRANCH
           and int(os.environ["GITHUB_RUN_ID"]) != OLD_RUN, "exact new owned controller")
    P.need(int(time.time()) < int(os.environ["P196_MAINT_DEADLINE"]), "original deadline")
    out = Path(os.environ["RUNNER_TEMP"]) / "direct196-source-preparation" / "cancelled_previous"
    P.need(not out.resolve().is_relative_to(ROOT.resolve()), "external original evidence")
    out.mkdir(parents=True, exist_ok=True)
    receipt = {"schema": 1, "status": "STARTED", "old_run": OLD_RUN,
               "old_source": OLD_SOURCE, "old_branch": OLD_BRANCH,
               "new_run": os.environ["GITHUB_RUN_ID"], "new_source": os.environ["GITHUB_SHA"],
               "cancel_requests": 0, "force_cancel_requests": 0,
               "main_ref_updates": 0, "proof_calls": 0, "catalog_calls": 0}
    def save():
        P.atomic_save_receipt(out / "receipt.json", receipt)
    save()
    helper = ROOT / PREFIX / "publication/preserve_artifact_blobs.py"
    P.need(P.digest(helper.read_bytes()) == EXPORTER_SHA, "reviewed API reader")
    spec = importlib.util.spec_from_file_location("original_archive_reader", helper)
    E = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(E)
    reader = E.load_restorer(ROOT)
    api = "https://api.github.com/repos/" + REPOSITORY + "/actions/runs/" + str(OLD_RUN)
    def snapshot(label):
        run_raw = reader.get(api)
        jobs_raw = reader.get(api + "/jobs?filter=all&per_page=100")
        (out / (label + ".run.original.json")).write_bytes(run_raw)
        (out / (label + ".jobs.original.json")).write_bytes(jobs_raw)
        run, jobs = E.parse(run_raw), E.parse(jobs_raw)
        validate_origin(run, jobs)
        return run, jobs
    run, jobs = snapshot("before")
    if not cancelled_without_jobs(run, jobs):
        P.need(run["status"] in ("pending", "queued"), "previous controller is not unstarted")
        receipt.update(status="CANCELLATION_OUTCOME_UNCONFIRMED", cancel_requests=1)
        save()
        request = urllib.request.Request(api + "/cancel", data=b"", method="POST", headers={
            "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
            "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
        with urllib.request.build_opener(reader.SafeRedirect()).open(request, timeout=30) as response:
            receipt["cancel_http_status"] = response.status
            (out / "cancel_response.original").write_bytes(response.read())
        save()
        P.need(receipt["cancel_http_status"] == 202, "ordinary cancellation was not accepted")
        for index in range(10):
            run, jobs = snapshot("after_" + str(index))
            if cancelled_without_jobs(run, jobs):
                break
            P.need(run["status"] in ("pending", "queued"), "previous execution changed; stop")
            time.sleep(2)
        else:
            raise ValueError("cancellation not confirmed; no replacement may proceed")
    receipt.update(status="PASS_PREVIOUS_ATTEMPT_CANCELLED_WITH_ZERO_JOBS",
                   observed_status=run["status"], observed_conclusion=run["conclusion"],
                   observed_total_jobs=jobs["total_count"])
    save()
    print(json.dumps(receipt, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
