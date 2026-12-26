#!/usr/bin/env python3
"""Plan original archive retries conservatively; never launch a build."""
import argparse
import datetime
import json
import os
from pathlib import Path
import re
import urllib.parse
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
CONTRACT = "f0226331937874c910faa84d6bf48c4f426e94a3"
FAILURE_RUN = 51531667591
FAILURE_HEAD = "8f74b0faa15016e999e880152963ba12d4020610"
PACKAGES = tuple([f"K7C{i:03}" for i in range(19)] + [
    "K8C001", "K8C002", "K8C003", "K8C004", "K8C005", "K8C006",
    "K8C007", "K8C009", "K8C010", "K8C012", "K8C013", "K8C015"])
EXCLUDED_PASSES = frozenset({
    "K7C000", "K7C001", "K7C002", "K7C003", "K7C007", "K7C008",
    "K7C013", "K7C016", "K7C018"})
EXCLUDED_PILOT = "K8C010"
LIVE_STATUSES = ("queued", "in_progress", "pending", "waiting", "requested")
READ_ONLY = frozenset({
    "organization-archive-collect.yml", "organization-collect-archive-serial.yml",
    "organization-preserve-archive-cache.yml",
    "organization-archive-queue-reconcile.yml", "organization-collect-archive-queue.yml",
    "organization-bind-retained-scope-evidence.yml"})
RETRY_WORKFLOW = "organization-archive-serial-continuation.yml"
# GitHub returns the actual run's filename. Original branch runs retain their
# original identity; migrated main uses the descriptive filename below.
RETRY_WORKFLOWS = frozenset({RETRY_WORKFLOW, "continue-uncovered-archive-verification.yml"})
PACKAGE_JOB = re.compile(r"(?:Verify|Retry original) (K[78]C[0-9]{3})\Z")


def get_json(path):
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if not token:
        raise ValueError("An authenticated read-only GitHub token is required")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPOSITORY + path,
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28"})
    with urllib.request.urlopen(request, timeout=60) as response:
        return json.load(response)


def pages(path, key, getter=get_json):
    result, page, identities = [], 1, set()
    while True:
        suffix = "&" if "?" in path else "?"
        data = getter(path + suffix + "per_page=100&page=" + str(page))
        rows = data.get(key)
        if not isinstance(rows, list) or not isinstance(data.get("total_count"), int):
            raise ValueError("Malformed or incomplete GitHub collection: " + path)
        for row in rows:
            if not isinstance(row, dict) or type(row.get("id")) is not int or row["id"] in identities:
                raise ValueError("Malformed or duplicate GitHub collection identity: " + path)
            identities.add(row["id"])
        result.extend(rows)
        if len(rows) < 100:
            if len(result) < data["total_count"]:
                raise ValueError("GitHub pagination ended before total_count: " + path)
            return result
        page += 1
        if page > 100:
            raise ValueError("GitHub pagination bound exceeded")


def archive_run(run):
    path = run.get("path", "").split("@", 1)[0]
    return "archive" in path.lower() or "archiv" in run.get("name", "").lower()


def occupied_packages(run, jobs):
    """Pending whole matrices reserve their full future scope, not just live jobs."""
    if run.get("status") == "completed" or not archive_run(run):
        return set()
    workflow = run.get("path", "").split("@", 1)[0].rsplit("/", 1)[-1]
    if workflow in READ_ONLY:
        return set()
    if workflow == "organization-archive-k7c003-diagnostic.yml":
        return {"K7C003"}
    if workflow == "organization-archive-parallel.yml":
        # Only this exact original matrix excluded the separately running pilot.
        # Later continuation matrices did include K8C010.
        planned = set(PACKAGES)
        if run.get("id") == FAILURE_RUN and run.get("head_sha") == FAILURE_HEAD:
            planned.remove(EXCLUDED_PILOT)
    elif workflow in RETRY_WORKFLOWS:
        # A second pending controller may not yet expose its selected matrix.
        # Reserve its entire future universe until a bound scope is available.
        planned = set(PACKAGES)
    else:
        # Includes verify-archives.yml and any unknown archive controller.
        # Its future matrix may not yet have materialized, even when no job exists.
        return set(PACKAGES)
    seen, active = set(), set()
    for job in jobs:
        match = PACKAGE_JOB.fullmatch(job.get("name", ""))
        if match and match[1] in planned:
            seen.add(match[1])
            if job.get("status") != "completed":
                active.add(match[1])
    # Missing matrix jobs remain reserved. A completed failed matrix job is not
    # itself running, but a pending whole-repository workflow still blocks it.
    return (planned - seen) | active


SERIAL_GATE_STEP = "Run unchanged canonical gates with serial elaboration and a 16 GiB per-process limit"

def explicit_no_build_success(job):
    """A skipped known gate is not a successful compiler awaiting a receipt."""
    if (not re.fullmatch(r"Retry original K[78]C[0-9]{3}",job.get("name",""))
            or job.get("status")!="completed" or job.get("conclusion")!="success"):
        return False
    matching=[step for step in job.get("steps",[]) if step.get("name")==SERIAL_GATE_STEP]
    return (len(matching)==1 and matching[0].get("status")=="completed"
            and matching[0].get("conclusion")=="skipped")


def make_plan(failure_jobs, runs, jobs_by_run, ignore_run_id=None, accepted=None, requested=None):
    # Legacy read-only callers retain their original nine-pass/pilot exclusions.
    # Execution callers supply the freshly canonically validated accepted set.
    excluded = set(EXCLUDED_PASSES) if accepted is None else set(accepted)
    pilot_excluded = EXCLUDED_PILOT if accepted is None else None
    if pilot_excluded:
        excluded.add(pilot_excluded)
    scope = set(PACKAGES) if requested is None else set(requested)
    if not excluded <= set(PACKAGES) or not scope <= set(PACKAGES):
        raise ValueError("Unknown package in accepted or requested scope")
    completed_failures, awaiting = set(), set()
    for job in failure_jobs:
        match = PACKAGE_JOB.fullmatch(job.get("name", ""))
        if (match and match[1] in PACKAGES and job.get("status") == "completed"
                and job.get("conclusion") in {"failure", "timed_out"}):
            completed_failures.add(match[1])
        if (match and match[1] in PACKAGES and job.get("status") == "completed"
                and job.get("conclusion") == "success" and not explicit_no_build_success(job)):
            awaiting.add(match[1])
    candidates = (completed_failures - excluded - awaiting) & scope
    blocked, observations = set(), []
    for run in runs:
        if run.get("id") == ignore_run_id:
            continue
        occupied = occupied_packages(run, jobs_by_run.get(run["id"], []))
        if occupied:
            blocked.update(occupied)
            observations.append({"run_id": run["id"], "head_sha": run.get("head_sha"),
                "workflow": run.get("path"), "status": run.get("status"),
                "reserved_packages": sorted(occupied)})
    eligible = sorted(candidates - blocked)
    return {"schema": 1, "source_contract_commit": CONTRACT,
        "failure_source_run": FAILURE_RUN, "failure_source_head": FAILURE_HEAD,
        "excluded_passes": sorted(excluded - ({pilot_excluded} if pilot_excluded else set())),
        "excluded_pilot": pilot_excluded, "requested_packages": sorted(scope),
        "deferred_success_awaiting_receipt": sorted((awaiting - excluded) & scope),
        "completed_failure_candidates": sorted(candidates), "eligible_packages": eligible,
        "deferred_live_packages": sorted((blocked - excluded) & scope),
        "blocked_candidates": sorted(candidates & blocked), "coverage_observations": observations,
        "maximum_parallel_retries": 2, "launches_builds": False,
        "status": "eligible-retries-planned" if eligible else "blocked-no-new-builds",
        "scope": "Scheduling evidence only. Package acceptance requires the unchanged canonical verifier and aggregator."}


def live_plan(ignore_run_id=None, getter=get_json, accepted=None, requested=None, extra_failure_jobs=()):
    failure = getter("/actions/runs/" + str(FAILURE_RUN))
    if failure.get("head_sha") != FAILURE_HEAD:
        raise ValueError("Original failed-matrix source identity differs")
    failure_jobs = pages("/actions/runs/" + str(FAILURE_RUN) + "/jobs", "jobs", getter)
    live = {}
    for status in LIVE_STATUSES:
        for run in pages("/actions/runs?status=" + urllib.parse.quote(status), "workflow_runs", getter):
            if run.get("status") != "completed" and archive_run(run):
                live[run["id"]] = run
    jobs = {}
    for run_id, run in sorted(live.items()):
        if run_id == ignore_run_id:
            continue
        jobs[run_id] = pages("/actions/runs/" + str(run_id) + "/jobs", "jobs", getter)
    all_jobs = list(failure_jobs) + list(extra_failure_jobs)
    for rows in jobs.values():
        all_jobs.extend(rows)
    result = make_plan(all_jobs, list(live.values()), jobs, ignore_run_id, accepted, requested)
    result["observed_at_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--ignore-current-run", action="store_true")
    parser.add_argument("--expect-package", choices=PACKAGES)
    args = parser.parse_args()
    ignored = int(os.environ["GITHUB_RUN_ID"]) if args.ignore_current_run else None
    result = live_plan(ignored)
    if args.expect_package:
        result["requested_package"] = args.expect_package
        result["requested_package_eligible"] = args.expect_package in result["eligible_packages"]
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            output.write("packages=" + json.dumps(result["eligible_packages"], separators=(",", ":")) + "\n")
            output.write("has-packages=" + str(bool(result["eligible_packages"])).lower() + "\n")
            if args.expect_package:
                output.write("eligible=" + str(result["requested_package_eligible"]).lower() + "\n")
    print(json.dumps({key: result[key] for key in
        ("status", "eligible_packages", "blocked_candidates", "maximum_parallel_retries")}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
