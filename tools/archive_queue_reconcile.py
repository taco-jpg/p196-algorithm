#!/usr/bin/env python3
"""Reconcile exact known archive queues; never start a Lean process."""
from __future__ import annotations
import argparse
import datetime
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import tempfile
import time
import urllib.error
import urllib.request
import zipfile

import archive_continuation_plan as scheduling
import archive_input_gate
from archive_serial_continuation import original_contract

REPOSITORY = scheduling.REPOSITORY
API = "https://api.github.com/repos/" + REPOSITORY
SERIAL_RUN = 51571092675
SERIAL_HEAD = "74ac573d607430e20d18a0db9ac50564783fc06b"
PILOT_RUN = 51550064585
PILOT_HEAD = "df040211b2bfb2d518ac6ef309928368ec0a9bc9"
PENDING_RUN = 51580032019
PENDING_HEAD = "c326b93216cd8674fe71f18b1da9e65af77b9a14"
PACKAGE = "K8C010"
FINGERPRINT = "969a4ed23bf7908bd538960a9cf493c2bf80bf403f1da42557dd33e8893b0b72"
EXPECTED = {
    SERIAL_RUN: (SERIAL_HEAD, ".github/workflows/organization-archive-parallel.yml", "maintenance/archive-parallel-20261223"),
    PILOT_RUN: (PILOT_HEAD, ".github/workflows/verify-archives.yml", "main"),
    PENDING_RUN: (PENDING_HEAD, ".github/workflows/verify-archives.yml", "main"),
}
CORE = {"archive-preparation.json", "receipt.json", "verification.json", "verification.log"}
MAX_ZIP_BYTES = 64 * 1024 * 1024
MAX_MEMBER_BYTES = 128 * 1024 * 1024


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def bound_run(run, expected):
    head, workflow, branch = expected
    if run.get("id") not in EXPECTED or EXPECTED[run["id"]] != expected:
        raise ValueError("Exact authorized run ID binding differs")
    if (run.get("repository", {}).get("full_name") != REPOSITORY
            or run.get("head_sha") != head
            or run.get("path", "").split("@", 1)[0] != workflow
            or run.get("head_branch") != branch
            or run.get("run_attempt") != 1):
        raise ValueError("Exact authorized run/head/workflow/attempt binding differs")


class CachedGitHubReader:
    """Fresh conditional GETs; an authenticated 304 reuses exact prior bytes."""
    def __init__(self):
        self.cache = {}

    def __call__(self, path):
        headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                   "Accept": "application/vnd.github+json",
                   "X-GitHub-Api-Version": "2022-11-28"}
        prior = self.cache.get(path)
        if prior and prior[0]:
            headers["If-None-Match"] = prior[0]
        request = urllib.request.Request(API + path, headers=headers)
        try:
            with urllib.request.urlopen(request, timeout=45) as response:
                value = json.load(response)
                self.cache[path] = (response.headers.get("ETag"), value)
                return value
        except urllib.error.HTTPError as error:
            if error.code == 304 and prior:
                return prior[1]
            raise



def retryable_observation_error(error):
    """Only transient transport/pagination failures may defer a read."""
    if isinstance(error, urllib.error.HTTPError):
        return error.code in {408, 429, 500, 502, 503, 504}
    if isinstance(error, (urllib.error.URLError, TimeoutError, ConnectionError)):
        return True
    return (isinstance(error, ValueError)
            and str(error).startswith("GitHub pagination ended before total_count:"))


def guarded_observation(read, reader, ledger, output, stage):
    """Return no decision for an incomplete snapshot; preserve prior action evidence."""
    try:
        return read()
    except (urllib.error.URLError, TimeoutError, ConnectionError, ValueError) as error:
        if not retryable_observation_error(error):
            raise
        failure = {"observed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                   "stage": stage, "error_type": type(error).__name__, "error": str(error),
                   "mutation_permitted": False, "stale_snapshot_reused": False}
        ledger.setdefault("incomplete_observations", []).append(failure)
        reader.cache.clear()
        write(output / "decision.json", ledger)
        print(json.dumps({"incomplete_observation": failure, "proofs_launched": False}), flush=True)
        return None


def source_equivalent(comparison):
    return (comparison.get("should_verify") is False
            and comparison.get("changed_consumed_inputs") == []
            and isinstance(comparison.get("consumed_file_sha256"), dict)
            and comparison["consumed_file_sha256"]
            and comparison.get("consumed_registry_policy") == comparison.get("before_registry_policy"))


def cancellation_reasons(runs, jobs, equivalent, pilot_accepted=False):
    """Pure policy. Keep useful work until the duplicate package is the next queue entry."""
    reasons = {}
    for run_id, run in runs.items():
        if run_id not in EXPECTED:
            raise ValueError("Run outside the explicit reviewed cancellation allowlist")
        bound_run(run, EXPECTED[run_id])
    pending = runs[PENDING_RUN]
    if (equivalent.get(PENDING_RUN) and pending.get("status") != "completed"
            and not any(job.get("status") == "in_progress" for job in jobs[PENDING_RUN])):
        reasons[PENDING_RUN] = "Unstarted whole-archive queue has exactly the original consumed inputs; existing accepted receipts and active owners cover its work."
    pilot = runs[PILOT_RUN]
    if pilot_accepted and equivalent.get(PILOT_RUN) and pilot.get("status") != "completed":
        reasons[PILOT_RUN] = "Exact K8C010 receipt is canonically accepted; stop this old workflow before its redundant 31-package follow-on matrix."
    serial = runs[SERIAL_RUN]
    package_jobs = [job for job in jobs[SERIAL_RUN] if re.fullmatch(r"Verify K[78]C[0-9]{3}", job.get("name", ""))]
    selected = [job for job in package_jobs if job["name"] == "Verify " + PACKAGE]
    if len(selected) != 1:
        raise ValueError("Known serial matrix lacks exactly one selected K8C010 job")
    selected = selected[0]
    other_queued = [job for job in package_jobs if job is not selected and job.get("status") not in {"completed", "in_progress"}]
    protected = pilot_accepted or pilot.get("status") != "completed"
    if (equivalent.get(SERIAL_RUN) and equivalent.get(PILOT_RUN)
            and serial.get("status") != "completed"
            and selected.get("status") != "completed" and protected
            and (selected.get("status") == "in_progress" or not other_queued)):
        reasons[SERIAL_RUN] = "The source-identical K8C010 package is the next immutable queue entry while the earlier pilot owns or has accepted it; a run-level cancellation is the available boundary."
    return reasons


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def artifact_bytes(artifact):
    if artifact.get("expired") or not re.fullmatch(r"sha256:[0-9a-f]{64}", artifact.get("digest", "")):
        raise ValueError("Expired or digest-less artifact cannot be retained as exact evidence")
    expected_size = artifact.get("size_in_bytes")
    if type(expected_size) is not int or not 0 <= expected_size <= MAX_ZIP_BYTES:
        raise ValueError("Artifact exceeds bounded diagnostic transport")
    request = urllib.request.Request(API + "/actions/artifacts/" + str(artifact["id"]) + "/zip",
        headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json"})
    try:
        response = urllib.request.build_opener(NoRedirect()).open(request, timeout=45)
    except urllib.error.HTTPError as error:
        if error.code not in {301, 302, 303, 307, 308}:
            raise
        location = error.headers.get("Location", "")
        if not location.startswith("https://"):
            raise ValueError("Artifact redirect is not HTTPS")
        # Never forward the repository credential to the signed storage URL.
        response = urllib.request.urlopen(location, timeout=45)
    with response:
        raw = response.read(expected_size + 1)
    if len(raw) != expected_size or "sha256:" + digest(raw) != artifact["digest"]:
        raise ValueError("Artifact byte count or API digest differs")
    return raw


def members(raw):
    result = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries = archive.infolist()
        if len(entries) > 20000 or sum(item.file_size for item in entries) > 256 * 1024 * 1024:
            raise ValueError("Unbounded archive metadata")
        for item in entries:
            name = PurePosixPath(item.filename)
            if (name.is_absolute() or ".." in name.parts or "\\" in item.filename
                    or stat.S_ISLNK(item.external_attr >> 16) or item.file_size > MAX_MEMBER_BYTES):
                raise ValueError("Unsafe artifact member")
            if item.is_dir():
                continue
            if item.filename in result:
                raise ValueError("Duplicate artifact member")
            result[item.filename] = archive.read(item)
    return result


def artifact_binding(artifact, run):
    origin = artifact.get("workflow_run", {})
    if (origin.get("id") != run["id"] or origin.get("head_sha") != run["head_sha"]
            or origin.get("head_branch") != run["head_branch"]):
        raise ValueError("Artifact parent/head binding differs")


def preserve(run, artifacts, output, retained):
    for artifact in artifacts:
        artifact_binding(artifact, run)
        identity = str(artifact["id"])
        prior = retained.get(identity, {})
        if prior.get("local_path") and (output / prior["local_path"]).is_file():
            continue
        if "source-bound-progress" in artifact["name"] and prior:
            continue
        record = {key: artifact.get(key) for key in
                  ("id", "name", "size_in_bytes", "digest", "expired", "workflow_run")}
        # Source-bound cache bundles remain at their original immutable artifact.
        # Their exact manifest is also present in the canonical package ZIP.
        if "source-bound-progress" in artifact["name"]:
            record["retention_scope"] = "Original artifact and API identity retained; payload not independently downloaded."
        elif (artifact["name"].startswith(("archive-package-", "archive-pilot-"))
                or "complete-diagnostics" in artifact["name"]):
            record["mirror_attempts"] = prior.get("mirror_attempts", 0) + 1
            try:
                raw = artifact_bytes(artifact)
                members(raw)
                path = output / "retained-artifacts" / (identity + ".zip")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(raw)
                record.update(retention_scope="Exact digest-verified original ZIP retained", local_path=str(path.relative_to(output)))
            except (OSError, ValueError, KeyError) as error:
                record.update(retention_scope="Original remote artifact retained; local mirror unavailable",
                              mirror_error=type(error).__name__)
        else:
            continue
        retained[identity] = record


def accepted_pilot(runner, archive, bundle, run, artifacts, output, retained):
    matches = [item for item in artifacts if item.get("name") == "archive-pilot-K8C010" and not item.get("expired")]
    if not matches:
        return False
    if len(matches) != 1:
        raise ValueError("Ambiguous exact pilot artifact")
    item = matches[0]
    artifact_binding(item, run)
    stored = output / "retained-artifacts" / (str(item["id"]) + ".zip")
    raw = stored.read_bytes() if stored.exists() else artifact_bytes(item)
    if digest(raw) != item["digest"].removeprefix("sha256:"):
        raise ValueError("Retained pilot ZIP identity differs")
    files = members(raw)
    if not CORE <= files.keys():
        return False
    receipt = json.loads(files["receipt.json"])
    if receipt.get("status") != "passed":
        return False
    if receipt.get("selected_packages") != [PACKAGE] or receipt.get("input_fingerprint") != FINGERPRINT:
        raise ValueError("Pilot receipt belongs to a different package input")
    with tempfile.TemporaryDirectory(prefix="archive-pilot-receipt-") as directory:
        path = Path(directory)
        for name in CORE:
            (path / name).write_bytes(files[name])
        report = output / "pilot-canonical-validation.json"
        runner.aggregate(archive, path, report, bundle)
    result = json.loads(report.read_text())
    expected_missing = "missing or unverified packages: " + ", ".join(sorted(set(scheduling.PACKAGES) - {PACKAGE}))
    accepted = (result.get("verified_packages") == [PACKAGE]
                and result.get("errors") == [expected_missing, "verified source union does not equal every Lean member of the ZIP"])
    retained[str(item["id"])]["canonical_pilot_receipt_accepted"] = accepted
    return accepted


def fresh_cancellation_decision(run_id, equivalent, pilot_probe, getter=scheduling.get_json):
    """Recompute ownership immediately before mutation; no old job snapshot is reused."""
    pilot_accepted = bool(pilot_probe())
    current_runs = {key: getter("/actions/runs/" + str(key)) for key in EXPECTED}
    for key, run in current_runs.items():
        bound_run(run, EXPECTED[key])
    current_jobs = {key: scheduling.pages("/actions/runs/" + str(key) + "/jobs", "jobs", getter)
                    for key in EXPECTED}
    reasons = cancellation_reasons(current_runs, current_jobs, equivalent, pilot_accepted)
    return {"eligible": run_id in reasons, "reason": reasons.get(run_id),
            "observed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "pilot_receipt_accepted": pilot_accepted,
            "runs": {str(key): value for key, value in current_runs.items()},
            "jobs": {str(key): value for key, value in current_jobs.items()}}


def cancel(run_id):
    request = urllib.request.Request(API + "/actions/runs/" + str(run_id) + "/cancel",
        method="POST", data=b"", headers={"Authorization": "Bearer " + os.environ["GH_TOKEN"],
                 "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
    try:
        with urllib.request.urlopen(request, timeout=45) as response:
            return {"http_status": response.status, "force_cancel_used": False}
    except urllib.error.HTTPError as error:
        if error.code == 409:
            return {"http_status": 409, "note": "Run may already have completed; re-read before any further action.", "force_cancel_used": False}
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--contract-root", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--execute", action="store_true")
    parser.add_argument("--watch-seconds", type=int, default=0)
    parser.add_argument("--interval-seconds", type=int, default=15)
    args = parser.parse_args()
    if args.watch_seconds < 0 or not 1 <= args.interval_seconds <= 60:
        raise ValueError("Invalid bounded observation interval")
    if args.execute and (os.environ.get("GITHUB_REPOSITORY") != REPOSITORY
            or os.environ.get("GITHUB_REF") != "refs/heads/maintenance/archive-queue-reconcile-20261224"):
        raise ValueError("Cancellation execution is restricted to the reviewed isolated controller branch")
    root, archive, runner = original_contract(args.contract_root)
    args.output.mkdir(parents=True, exist_ok=True)
    bundle = runner.read_bundle(archive)
    spec = runner.specification(archive, [PACKAGE], bundle)
    if spec["manifest"]["input_fingerprint"] != FINGERPRINT:
        raise ValueError("Pinned original K8C010 input fingerprint differs")
    comparisons = {}
    equivalent = {}
    for run_id, (head, _workflow, _branch) in EXPECTED.items():
        comparison = archive_input_gate.decision(root, head, "push", fetch_missing=True)
        comparisons[str(run_id)] = comparison
        equivalent[run_id] = bool(source_equivalent(comparison))
    write(args.output / "consumed-input-comparisons.json", comparisons)
    ledger = {"schema": 1, "mode": "execute" if args.execute else "dry-run",
        "source_contract_commit": scheduling.CONTRACT,
        "source_archive_sha256": spec["manifest"]["archive_sha256"],
        "selected_package_input_fingerprint": FINGERPRINT,
        "expected_runs": {str(key): {"head_sha": value[0], "workflow": value[1], "branch": value[2]} for key, value in EXPECTED.items()},
        "actions": [], "retained_artifacts": {}, "proofs_launched": False,
        "replacement_controller_commit": "1e3032a0a1b4884cc0f2137c4360f3a2dc36491a",
        "replacement_policy": "Reuse canonically accepted receipts; retain exact compiled progress; use the existing all-live planner and both launch preflights before any future uncovered-package attempt.",
        "limitations": ["The REST mutation is run-level. A late API observation cannot retroactively remove work already started.",
                       "Normal cancellation preserves always-run receipt/cache steps where the runner can finish them; no force cancellation or artifact deletion is used."]}
    attempted = set()
    end = time.monotonic() + args.watch_seconds
    previous = None
    reader = CachedGitHubReader()
    next_live_inventory = 0
    live_inventory = None
    while True:
        def complete_observation():
            nonlocal live_inventory, next_live_inventory
            runs = {run_id: reader("/actions/runs/" + str(run_id)) for run_id in EXPECTED}
            for run_id, run in runs.items():
                bound_run(run, EXPECTED[run_id])
            jobs = {run_id: scheduling.pages("/actions/runs/" + str(run_id) + "/jobs", "jobs", reader) for run_id in EXPECTED}
            artifacts = {run_id: scheduling.pages("/actions/runs/" + str(run_id) + "/artifacts", "artifacts", reader) for run_id in EXPECTED}
            for run_id in (SERIAL_RUN, PILOT_RUN):
                preserve(runs[run_id], artifacts[run_id], args.output, ledger["retained_artifacts"])
            pilot_accepted = accepted_pilot(runner, archive, bundle, runs[PILOT_RUN], artifacts[PILOT_RUN], args.output, ledger["retained_artifacts"])
            reasons = cancellation_reasons(runs, jobs, equivalent, pilot_accepted)
            if time.monotonic() >= next_live_inventory:
                live_inventory = scheduling.live_plan(int(os.environ.get("GITHUB_RUN_ID", "0")), getter=reader)
                write(args.output / "all-live-archive-plan.json", live_inventory)
                next_live_inventory = time.monotonic() + 60
            return runs, jobs, artifacts, pilot_accepted, reasons
        observed = guarded_observation(complete_observation, reader, ledger, args.output, "complete-live-snapshot")
        if observed is None:
            if not args.execute or time.monotonic() >= end:
                return 1
            time.sleep(args.interval_seconds)
            continue
        runs, jobs, artifacts, pilot_accepted, reasons = observed
        state = {"all_live_coverage": live_inventory.get("coverage_observations", []), "runs": {str(key): {field: run.get(field) for field in ("id", "head_sha", "status", "conclusion", "path", "head_branch")} for key, run in runs.items()},
            "jobs": {str(key): [{field: job.get(field) for field in ("id", "name", "status", "conclusion", "started_at", "completed_at", "steps")} for job in values] for key, values in jobs.items()},
            "source_equivalent": {str(key): value for key, value in equivalent.items()},
            "pilot_receipt_accepted": pilot_accepted, "candidate_cancellations": {str(key): value for key, value in reasons.items()}}
        state_hash = digest(json.dumps(state, sort_keys=True).encode())
        if state_hash != previous:
            observation = {"observed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(), **state}
            with (args.output / "queue-observations.jsonl").open("a") as stream:
                stream.write(json.dumps(observation, sort_keys=True) + "\n")
            previous = state_hash
        for run_id, reason in reasons.items():
            if run_id in attempted:
                continue
            action = {"run_id": run_id, "head_sha": runs[run_id]["head_sha"],
                "reason": reason, "source_equivalence_record": "consumed-input-comparisons.json",
                "observed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                "state": "would-cancel" if not args.execute else "cancellation-requested"}
            if args.execute:
                def pilot_probe():
                    if pilot_accepted:
                        return True  # Immutable, already validated and retained proof evidence.
                    fresh_run = scheduling.get_json("/actions/runs/" + str(PILOT_RUN))
                    bound_run(fresh_run, EXPECTED[PILOT_RUN])
                    fresh_artifacts = scheduling.pages("/actions/runs/" + str(PILOT_RUN) + "/artifacts", "artifacts")
                    preserve(fresh_run, fresh_artifacts, args.output, ledger["retained_artifacts"])
                    return accepted_pilot(runner, archive, bundle, fresh_run, fresh_artifacts, args.output, ledger["retained_artifacts"])
                fresh = guarded_observation(
                    lambda: fresh_cancellation_decision(run_id, equivalent, pilot_probe),
                    reader, ledger, args.output, "final-pre-mutation-check")
                if fresh is None:
                    action["state"] = "deferred-incomplete-refresh-no-mutation"
                    ledger["actions"].append(action)
                    continue
                action["final_pre_mutation_check"] = fresh
                if not fresh["eligible"]:
                    action["state"] = "ownership-changed-no-mutation"
                else:
                    action["reason"] = fresh["reason"]
                    action["response"] = cancel(run_id)
                    attempted.add(run_id)
            ledger["actions"].append(action)
        ledger.update(observed_at_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(), latest_state=state)
        write(args.output / "decision.json", ledger)
        print(json.dumps({"candidate_cancellations": sorted(reasons), "executed_requests": sorted(attempted),
                          "pilot_receipt_accepted": pilot_accepted, "proofs_launched": False}), flush=True)
        if not args.execute or time.monotonic() >= end:
            break
        if all(runs[key].get("status") == "completed" for key in (SERIAL_RUN, PILOT_RUN)):
            break
        time.sleep(args.interval_seconds)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
