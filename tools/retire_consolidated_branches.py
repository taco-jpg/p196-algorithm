#!/usr/bin/env python3
"""Retire preserved branch tips, with exact leases; dry-run is the default.

Run from a full checkout of main after the consolidation receipt has merged.
Supply --apply only for the authorized retirement. GH_TOKEN is consumed by gh,
never copied into command arguments or the output receipt.
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import subprocess
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parents[1]
REPOSITORY = "taco-jpg/p196-algorithm"
MAIN = "main"
CONSOLIDATION_BRANCH = "consolidation/p196-single-branch-20261224"
SHA = re.compile(r"[0-9a-f]{40}\Z")
BRANCH = re.compile(r"[A-Za-z0-9][A-Za-z0-9._/-]*\Z")
WORKFLOW_PATH = re.compile(r"\.github/workflows/[A-Za-z0-9][A-Za-z0-9._-]*\.ya?ml\Z")
ACTIVE_STATUSES = ("queued", "in_progress", "waiting", "pending", "requested")
BATCH_SIZE = 50
# Temporary containment; resumption requires a separately reviewed source change.
RETIREMENT_APPLY_PAUSED = True
MAX_REPAIR_LEASE_SECONDS = 2 * 60 * 60


class Refusal(RuntimeError):
    """A safety precondition failed; no automatic workaround is attempted."""


def command(args, *, check=True):
    result = subprocess.run(
        list(args), cwd=ROOT, text=True, capture_output=True, shell=False,
    )
    if check and result.returncode:
        # Raw subprocess output is deliberately excluded: an authentication
        # helper or remote URL must never leak credentials into the receipt.
        raise Refusal(f"{args[0]} operation failed (exit {result.returncode})")
    return result


def safe_branch(name):
    if not isinstance(name, str) or not BRANCH.fullmatch(name):
        return False
    if name in {"HEAD", "@"} or name.endswith("/") or ".." in name:
        return False
    return all(part and not part.startswith(".") and not part.endswith((".", ".lock"))
               for part in name.split("/"))


def validate_receipt(data):
    if not isinstance(data, dict) or data.get("schema_version") != 1:
        raise Refusal("Unsupported consolidation receipt schema")
    if not SHA.fullmatch(str(data.get("snapshot_main", ""))):
        raise Refusal("Invalid original main commit")
    rows = data.get("branches")
    if not isinstance(rows, list) or not rows:
        raise Refusal("Consolidation receipt has no branch records")
    seen = set()
    for row in rows:
        if not isinstance(row, dict):
            raise Refusal("Invalid branch record")
        name, head = row.get("name"), row.get("head")
        if not safe_branch(name) or not isinstance(head, str) or not SHA.fullmatch(head):
            raise Refusal("Unsafe branch name or invalid branch commit")
        if name in seen:
            raise Refusal("Duplicate branch record")
        if name == MAIN and head != data["snapshot_main"]:
            raise Refusal("Original main record disagrees with the snapshot")
        seen.add(name)
    ref_independent_run_keys(data.get("ref_independent_runs", []))
    return rows


def ref_independent_run_keys(runs):
    """Validate the exact reviewed run/attempt/source/workflow/branch tuples."""
    if not isinstance(runs, list):
        raise Refusal("Invalid reviewed source-ref-independent run list")
    keys, attempts = set(), set()
    for run in runs:
        if not isinstance(run, dict):
            raise Refusal("Invalid reviewed source-ref-independent run")
        run_id, attempt = run.get("id"), run.get("attempt")
        head, path, branch = run.get("head_sha"), run.get("path"), run.get("head_branch")
        if (not isinstance(run_id, int) or isinstance(run_id, bool) or run_id <= 0
                or not isinstance(attempt, int) or isinstance(attempt, bool) or attempt <= 0
                or not isinstance(head, str) or not SHA.fullmatch(head)
                or not isinstance(path, str) or not WORKFLOW_PATH.fullmatch(path)
                or not safe_branch(branch) or run.get("event") != "push"
                or run.get("remote_write_target") not in {"none", "main"}):
            raise Refusal("Invalid reviewed source-ref-independent run identity")
        if (run_id, attempt) in attempts:
            raise Refusal("Duplicate reviewed source-ref-independent run attempt")
        attempts.add((run_id, attempt))
        keys.add((run_id, attempt, head, path, branch, run["event"]))
    return keys


def expected_remote(url):
    if url in {f"git@github.com:{REPOSITORY}", f"git@github.com:{REPOSITORY}.git"}:
        return True
    parsed = urlsplit(url)
    return (parsed.scheme == "https" and parsed.hostname == "github.com"
            and parsed.port in {None, 443} and not parsed.query and not parsed.fragment
            and parsed.path in {f"/{REPOSITORY}", f"/{REPOSITORY}.git"})


def check_repository():
    if os.environ.get("GITHUB_REPOSITORY", REPOSITORY) != REPOSITORY:
        raise Refusal("This tool is limited to the authorized repository")
    for extra in ([], ["--push"]):
        url = command(["git", "remote", "get-url", *extra, "origin"]).stdout.strip()
        if not expected_remote(url):
            raise Refusal("Origin is not the authorized GitHub repository")
    branch = command(["git", "symbolic-ref", "--quiet", "--short", "HEAD"], check=False)
    if branch.returncode or branch.stdout.strip() != MAIN:
        raise Refusal("A checkout of main is required")
    if command(["git", "rev-parse", "--is-shallow-repository"]).stdout.strip() != "false":
        raise Refusal("Full commit history is required for ancestry checks")


def ancestor(older, newer):
    result = command(["git", "merge-base", "--is-ancestor", older, newer], check=False)
    if result.returncode not in {0, 1}:
        raise Refusal("Cannot establish commit ancestry")
    return result.returncode == 0


def remote_heads():
    output = command(["git", "ls-remote", "--heads", "origin"]).stdout
    heads = {}
    for line in output.splitlines():
        fields = line.split("\t")
        if (len(fields) != 2 or not SHA.fullmatch(fields[0])
                or not fields[1].startswith("refs/heads/")):
            raise Refusal("Unexpected remote-ref advertisement")
        name = fields[1][len("refs/heads/"):]
        if name in heads:
            raise Refusal("Duplicate remote-ref advertisement")
        heads[name] = fields[0]
    return heads


def active_branches(*, ref_independent_runs=None, main_head=None):
    branches = set()
    current_run = os.environ.get("GITHUB_RUN_ID", "")
    reviewed = ref_independent_run_keys([] if ref_independent_runs is None else ref_independent_runs)
    if reviewed and (not isinstance(main_head, str) or not SHA.fullmatch(main_head)):
        raise Refusal("A verified current main commit is required for source-ref-independent run exceptions")
    preserved_ref_independent = {key for key in reviewed if ancestor(key[2], main_head)}
    for status in ACTIVE_STATUSES:
        endpoint = f"repos/{REPOSITORY}/actions/runs?status={status}&per_page=100"
        output = command([
            "gh", "api", "--hostname", "github.com", "--paginate", endpoint,
            "--jq", ".workflow_runs[] | [.id, .run_attempt, .head_sha, .path, .head_branch, .event, .status] | @json",
        ]).stdout
        for line in output.splitlines():
            try:
                row = json.loads(line)
            except json.JSONDecodeError as exc:
                raise Refusal("Unparseable workflow-run response") from exc
            if (not isinstance(row, list) or len(row) != 7
                    or not isinstance(row[0], int) or isinstance(row[0], bool)
                    or not isinstance(row[1], int) or isinstance(row[1], bool)
                    or not all(isinstance(value, str) for value in row[2:])):
                raise Refusal("Unexpected workflow-run response")
            # A merged-PR cleanup run can retain the former head_branch in
            # Actions metadata. It must not block its own completed PR branch.
            if str(row[0]) == current_run:
                continue
            # The committed receipt records a separate review that this exact
            # attempt uses immutable source without resolving or writing its
            # source branch. A main-only publisher remains independent of that ref. A rerun, changed source, or changed workflow stays busy.
            if tuple(row[:6]) in preserved_ref_independent:
                continue
            if row[6] != "completed":
                branches.add(row[4])
    return branches


def merged_pr_branch(number):
    if not isinstance(number, int) or isinstance(number, bool) or number <= 0:
        raise Refusal("Invalid merged pull request number")
    try:
        data = json.loads(command([
            "gh", "api", "--hostname", "github.com", f"repos/{REPOSITORY}/pulls/{number}",
        ]).stdout)
    except json.JSONDecodeError as exc:
        raise Refusal("Unparseable pull request response") from exc
    if not isinstance(data, dict):
        raise Refusal("Unexpected pull request response")
    base, head = data.get("base"), data.get("head")
    if (data.get("merged") is not True or not isinstance(base, dict)
            or base.get("ref") != MAIN or not isinstance(head, dict)
            or head.get("ref") != CONSOLIDATION_BRANCH
            or not isinstance(head.get("repo"), dict)
            or head["repo"].get("full_name") != REPOSITORY
            or not isinstance(base.get("repo"), dict)
            or base["repo"].get("full_name") != REPOSITORY
            or not isinstance(head.get("sha"), str) or not SHA.fullmatch(head["sha"])):
        raise Refusal("Pull request is not the merged same-repository consolidation")
    return {"name": CONSOLIDATION_BRANCH, "head": head["sha"], "merged_pr": number}


def repair_lease_state(row, *, now=None):
    """Read a bounded owner repair lease from this existing receipt row.

    Invalid data protects only this row's branch. A reviewed owner event is
    required; terminal workflow status never creates or releases a lease.
    """
    if "active_repair_lease" not in row:
        return "absent", None
    lease = row["active_repair_lease"]
    if not isinstance(lease, dict):
        return "invalid", "Repair lease must be an object"
    head, owner, event = lease.get("head"), lease.get("owner"), lease.get("event")
    state = lease.get("state")
    if (not isinstance(head, str) or not SHA.fullmatch(head)
            or not isinstance(owner, int) or isinstance(owner, bool) or owner <= 0
            or not isinstance(event, int) or isinstance(event, bool) or event <= 0
            or not isinstance(state, str) or state not in {"active", "released"}):
        return "invalid", "Repair lease needs an exact head, owner, event and state"
    times = []
    for field in ("issued_at", "expires_at"):
        value = lease.get(field)
        if not isinstance(value, str) or not value.endswith("Z"):
            return "invalid", "Repair lease times must use explicit UTC"
        try:
            parsed = datetime.fromisoformat(value[:-1] + "+00:00")
        except ValueError:
            return "invalid", "Invalid repair lease time"
        if parsed.tzinfo is None or parsed.utcoffset() != timezone.utc.utcoffset(None):
            return "invalid", "Repair lease times must use explicit UTC"
        times.append(parsed)
    issued, expires = times
    if not 0 < (expires - issued).total_seconds() <= MAX_REPAIR_LEASE_SECONDS:
        return "invalid", "Repair lease must be positive and at most two hours"
    if state == "released":
        release = lease.get("release_event")
        if not isinstance(release, int) or isinstance(release, bool) or release <= 0:
            return "invalid", "Released repair lease lacks an explicit owner event"
    if head != row["head"]:
        return "mismatched_head", "A moved head requires a newly reviewed matching lease"
    if state == "released":
        return "released", None
    now = datetime.now(timezone.utc) if now is None else now
    if issued > now:
        return "invalid", "Repair lease issuance is in the future"
    if now >= expires:
        return "expired", None
    return "active", None


def disposition(row, heads, busy, main_head, ancestry=None):
    name, expected = row["name"], row["head"]
    if name == MAIN:
        return "retained_main"
    if name not in heads:
        return "already_absent"
    if heads[name] != expected:
        return "skipped_changed_head"
    lease_state, _ = repair_lease_state(row)
    if lease_state == "active":
        return "retained_active_repair"
    if lease_state == "invalid":
        return "retained_invalid_repair_lease"
    if name in busy:
        return "skipped_active_workflow"
    if not (ancestry or ancestor)(expected, main_head):
        return "skipped_not_preserved"
    return "eligible"


def deletion_command(rows):
    if not rows:
        raise Refusal("Empty deletion batch")
    for row in rows:
        if (not safe_branch(row.get("name")) or row["name"] == MAIN
                or not isinstance(row.get("head"), str) or not SHA.fullmatch(row["head"])):
            raise Refusal("Unsafe deletion batch")
    leases = [f"--force-with-lease=refs/heads/{row['name']}:{row['head']}" for row in rows]
    refs = [f":refs/heads/{row['name']}" for row in rows]
    return ["git", "push", "--atomic", "--porcelain", *leases, "origin", *refs]


def execute(data, *, apply=False, merged_pr=None):
    if apply and RETIREMENT_APPLY_PAUSED:
        raise Refusal("Retirement apply is temporarily paused pending active-research ownership protection")
    rows = list(validate_receipt(data))
    check_repository()
    if merged_pr is not None:
        extra = merged_pr_branch(merged_pr)
        if any(row["name"] == extra["name"] for row in rows):
            raise Refusal("Consolidation branch is duplicated in the original receipt")
        rows.append(extra)
    command(["git", "fetch", "--no-tags", "origin", "refs/heads/main:refs/remotes/origin/main"])
    main_head = command(["git", "rev-parse", "refs/remotes/origin/main"]).stdout.strip()
    checkout_head = command(["git", "rev-parse", "HEAD"]).stdout.strip()
    if not SHA.fullmatch(main_head) or checkout_head != main_head:
        raise Refusal("Main moved; refresh the main checkout before retrying")
    if not ancestor(data["snapshot_main"], main_head):
        raise Refusal("Original main is not preserved in current main")
    ref_independent_runs = data.get("ref_independent_runs", [])
    heads = remote_heads()
    busy = active_branches(ref_independent_runs=ref_independent_runs, main_head=main_head)
    if heads.get(MAIN) != main_head:
        raise Refusal("Main moved during preparation; retry with a fresh checkout")
    result = {
        "schema_version": 1, "repository": REPOSITORY,
        "mode": "apply" if apply else "dry_run", "main_head": main_head,
        "merged_pr": merged_pr,
        "branches": [{"name": row["name"], "head": row["head"],
                      "status": disposition(row, heads, busy, main_head)} for row in rows],
    }
    for source, recorded in zip(rows, result["branches"]):
        if "active_repair_lease" in source:
            recorded["active_repair_lease"] = source["active_repair_lease"]
            state, diagnostic = repair_lease_state(source)
            recorded["repair_lease_state"] = state
            if diagnostic is not None:
                recorded["repair_lease_diagnostic"] = diagnostic
    candidates = [row for row in result["branches"] if row["status"] == "eligible"]
    if not apply:
        for row in candidates:
            row["status"] = "would_delete"
    else:
        for start in range(0, len(candidates), BATCH_SIZE):
            batch = candidates[start:start + BATCH_SIZE]
            # Refresh busy jobs and advertised tips immediately before each
            # atomic batch. Explicit leases still protect the final push race.
            heads = remote_heads()
            busy = active_branches(ref_independent_runs=ref_independent_runs, main_head=main_head)
            live_main = heads.get(MAIN)
            if live_main != main_head:
                for row in candidates[start:]:
                    row["status"] = "skipped_main_moved"
                break
            selected = []
            for row in batch:
                row["status"] = disposition(row, heads, busy, main_head)
                if row["status"] == "eligible":
                    selected.append(row)
            if not selected:
                continue
            pushed = command(deletion_command(selected), check=False)
            observed = remote_heads()
            for row in selected:
                if row["name"] not in observed:
                    row["status"] = "deleted"
                else:
                    row["status"] = ("skipped_changed_head" if observed[row["name"]] != row["head"]
                                     else "not_deleted_push_rejected")
            if pushed.returncode:
                # Do not retry a rejected lease or an uncertain push. A fresh
                # invocation will first read and classify the exact live tips.
                for row in candidates[start + BATCH_SIZE:]:
                    row["status"] = "not_attempted_after_push_failure"
                break
    final_heads = remote_heads() if apply else heads
    known = {row["name"] for row in result["branches"]}
    for name, head in sorted(final_heads.items()):
        if name != MAIN and name not in known:
            result["branches"].append({"name": name, "head": head, "status": "skipped_unrecorded_branch"})
    if apply:
        for row in result["branches"]:
            if row["status"] in {"deleted", "already_absent"} and row["name"] in final_heads:
                row["status"] = ("skipped_reappeared_branch" if final_heads[row["name"]] == row["head"]
                                 else "skipped_changed_head")
    result["remaining_branches"] = sorted(name for name in final_heads if name != MAIN)
    result["final_main_head"] = final_heads.get(MAIN)
    result["counts"] = dict(sorted(Counter(row["status"] for row in result["branches"]).items()))
    complete = {"retained_main", "already_absent", "deleted"} if apply else {
        "retained_main", "already_absent", "would_delete",
    }
    done = all(row["status"] in complete for row in result["branches"])
    if apply:
        done = done and final_heads == {MAIN: main_head}
    result["status"] = "complete" if done else "partial"
    # A valid short repair lease ends this cleanup pass successfully without
    # claiming the main-only policy is complete or spinning the retry loop.
    held = {row["name"] for row in result["branches"]
            if row["status"] == "retained_active_repair"}
    if (not done and held and all(row["status"] in complete | {"retained_active_repair"}
                                 for row in result["branches"])):
        expected = {MAIN: main_head, **{row["name"]: row["head"]
                                     for row in result["branches"] if row["name"] in held}}
        if not apply or final_heads == expected:
            result["status"] = "deferred_active_repairs"
    return result


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", default="docs/history/repository/branch-consolidation-2026-12-24.json")
    parser.add_argument("--output", type=Path, required=True, help="JSON receipt outside the Git checkout")
    parser.add_argument("--apply", action="store_true", help="Perform exact leased deletions")
    parser.add_argument("--merged-pr", type=int, help="Merged consolidation PR whose temporary branch may also be retired")
    args = parser.parse_args(argv)
    output = args.output.resolve()
    if output == ROOT or ROOT in output.parents:
        parser.error("--output must be outside the Git checkout")
    try:
        receipt_path = (ROOT / args.receipt).resolve()
        if ROOT not in receipt_path.parents:
            raise Refusal("The consolidation receipt must be inside this repository")
        data_bytes = receipt_path.read_bytes()
        relative = receipt_path.relative_to(ROOT).as_posix()
        committed = command(["git", "show", f"HEAD:{relative}"]).stdout.encode("utf-8")
        if data_bytes != committed:
            raise Refusal("The consolidation receipt differs from the committed version")
        result = execute(json.loads(data_bytes), apply=args.apply, merged_pr=args.merged_pr)
    except (Refusal, OSError, ValueError) as exc:
        message = str(exc) if isinstance(exc, Refusal) else "Cannot read or validate the consolidation receipt"
        result = {"schema_version": 1, "repository": REPOSITORY, "status": "refused", "error": message}
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_name(output.name + ".tmp")
    temporary.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(temporary, output)
    print(json.dumps({key: result[key] for key in ("status", "mode", "counts", "error") if key in result}, sort_keys=True))
    return 0 if result["status"] in {"complete", "deferred_active_repairs"} else 2


if __name__ == "__main__":
    raise SystemExit(main())
