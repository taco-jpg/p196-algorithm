#!/usr/bin/env python3
"""Preserve late branch tips using main's tree. Dry-run is the default.

Only the dated consolidation records, canonical catalog outputs and their
physical-migration preservation accounting may change.
The caller runs guarded retirement after refreshing main to the published commit.
"""
from __future__ import annotations

import argparse
import copy
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import research_catalog
import maintenance_history_accounting as accounting
import retire_consolidated_branches as retirement

ROOT = Path(__file__).resolve().parents[1]
RECEIPT = "docs/history/repository/branch-consolidation-2026-12-24.json"
HISTORY = "docs/history/repository/branch-consolidation-2026-12-24.md"
ALLOWED_PATHS = frozenset((RECEIPT, HISTORY, accounting.MAP, *research_catalog.OUTPUTS))
Refusal = retirement.Refusal


def command(args, *, cwd=None, input=None, check=True):
    result = subprocess.run(list(args), cwd=cwd or ROOT, input=input,
                            capture_output=True, text=True, shell=False)
    if check and result.returncode:
        raise Refusal(f"{args[0]} operation failed (exit {result.returncode})")
    return result


def git(*args, cwd=None, input=None, check=True):
    return command(["git", *args], cwd=cwd, input=input, check=check)


def write_result(path, result):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    os.replace(temporary, path)


def valid_sha(value):
    if not isinstance(value, str) or not retirement.SHA.fullmatch(value):
        raise Refusal("Invalid preserved commit identity")
    return value


def receipt_heads(receipt):
    retirement.validate_receipt(receipt)
    if receipt.get("repository") != retirement.REPOSITORY:
        raise Refusal("Receipt is not for the authorized repository")
    heads = {valid_sha(receipt["snapshot_main"])}
    if "initial_main" in receipt:
        heads.add(valid_sha(receipt["initial_main"]))
    for field in ("preserved_heads", "previous_snapshot_mains", "integration_observed_heads",
                  "history_union_parent_heads"):
        values = receipt.get(field, [])
        if not isinstance(values, list):
            raise Refusal("Invalid preserved commit list")
        heads.update(valid_sha(value) for value in values)
    for row in receipt["branches"]:
        heads.add(row["head"])
        values = row.get("observed_heads", [])
        if not isinstance(values, list):
            raise Refusal("Invalid observed branch history")
        heads.update(valid_sha(value) for value in values)
    heads.update(run["head_sha"] for run in receipt.get("ref_independent_runs", []))
    return heads


def reachable(commit, *, cwd=None):
    return set(git("rev-list", valid_sha(commit), cwd=cwd).stdout.splitlines())


def check_clean_main():
    retirement.check_repository()
    if git("status", "--porcelain", "--untracked-files=all").stdout:
        raise Refusal("A clean main checkout is required")
    return valid_sha(git("rev-parse", "HEAD").stdout.strip())


def require_no_open_main_prs():
    """Do not absorb review heads into ancestry before their trees are merged."""
    output = command([
        "gh", "api", "--hostname", "github.com", "--paginate",
        f"repos/{retirement.REPOSITORY}/pulls?state=open&base=main&per_page=100",
        "--jq", 'if type != "array" then error("Expected a pull request array") '
        'else .[] | [.number, .state, .base.ref, .base.repo.full_name, .head.repo.full_name] | @json end',
    ]).stdout
    pending = []
    for line in output.splitlines():
        try:
            row = json.loads(line)
        except json.JSONDecodeError as exc:
            raise Refusal("Unparseable open pull request response") from exc
        if (not isinstance(row, list) or len(row) != 5
                or not isinstance(row[0], int) or isinstance(row[0], bool) or row[0] <= 0
                or not isinstance(row[1], str) or row[1] not in {"open", "closed"}
                or row[2] != retirement.MAIN
                or row[3] != retirement.REPOSITORY or not isinstance(row[4], str) or not row[4]):
            raise Refusal("Unexpected open pull request response")
        if row[1] == "open" and row[4] == retirement.REPOSITORY:
            pending.append(row[0])
    if pending:
        numbers = ", ".join(f"#{number}" for number in sorted(set(pending)))
        raise Refusal("Open same-repository pull requests target main: " + numbers
                      + "; merge or resolve them before consolidating history")


def snapshot_changes(receipt, heads, merged_head):
    if retirement.MAIN not in heads:
        raise Refusal("Remote main is missing")
    for name, head in heads.items():
        if not retirement.safe_branch(name):
            raise Refusal("Unsafe remote branch name")
        valid_sha(head)
    old = {row["name"]: row["head"] for row in receipt["branches"]}
    temporary = retirement.CONSOLIDATION_BRANCH
    if temporary in old:
        raise Refusal("Temporary PR branch must not duplicate the retirement receipt")
    if temporary in heads and heads[temporary] != merged_head:
        raise Refusal("Temporary consolidation branch advanced beyond its merged PR")
    return sorted(name for name, head in heads.items()
                  if name not in {retirement.MAIN, temporary} and old.get(name) != head)


def updated_receipt(old, heads, main_head, parents, frozen, *, cwd=None):
    result = copy.deepcopy(old)
    rows = {row["name"]: row for row in result["branches"]}
    existing = reachable(main_head, cwd=cwd)
    for name, head in heads.items():
        if name not in {retirement.MAIN, retirement.CONSOLIDATION_BRANCH}:
            rows.setdefault(name, {"name": name, "head": head})
    for name, row in rows.items():
        observed = set(row.get("observed_heads", [])) | {row["head"]}
        if name in heads:
            row["head"] = heads[name]
            observed.add(heads[name])
        head = row["head"]
        row.update(observed_heads=sorted(observed), present_at_observation=name in heads,
                   tree=git("rev-parse", f"{head}^{{tree}}", cwd=cwd).stdout.strip(),
                   ancestor_of_snapshot_main=head in existing,
                   disposition="already-in-main" if head in existing else "preserved-through-history-union",
                   unique_commits_before=int(git("rev-list", "--count", f"{main_head}..{head}", cwd=cwd).stdout),
                   snapshot_url=f"https://github.com/{retirement.REPOSITORY}/tree/{head}")
    prior_mains = set(old.get("previous_snapshot_mains", [])) | {old["snapshot_main"]}
    integration = set(old.get("integration_observed_heads", []))
    if retirement.CONSOLIDATION_BRANCH in heads:
        integration.add(heads[retirement.CONSOLIDATION_BRANCH])
    result.update(snapshot_main=main_head,
                  snapshot_main_tree=git("rev-parse", f"{main_head}^{{tree}}", cwd=cwd).stdout.strip(),
                  observed_at=datetime.now(timezone.utc).isoformat(),
                  branches=[rows[name] for name in sorted(rows)],
                  previous_snapshot_mains=sorted(prior_mains),
                  integration_observed_heads=sorted(integration), preserved_heads=sorted(frozen),
                  history_union_parent_heads=parents,
                  branch_count_including_main=len(rows) + (retirement.MAIN not in rows),
                  live_branch_count_including_main=len(heads),
                  already_in_main_count_including_main=1 + sum(row["head"] in existing
                      for name, row in rows.items() if name != retirement.MAIN))
    if not receipt_heads(old) <= receipt_heads(result):
        raise Refusal("A previously recorded commit would be lost")
    return result


def history_document(receipt):
    lines = ["# Branch consolidation — 2026-12-24", "",
             f"The receipt retains **{receipt['branch_count_including_main']} observed branch names**, including `main`, and **{receipt['live_branch_count_including_main']} live refs** at this observation.", "",
             "All recorded branch tips remain reachable through Git history. The active source tree comes from main; historical candidate acceptance is not inferred.", "",
             f"Snapshot main: `{receipt['snapshot_main']}`.", "",
             "The exact receipt is [branch-consolidation-2026-12-24.json](branch-consolidation-2026-12-24.json). It retains earlier observed tips, including retired and moved refs. Reviewed workflow exceptions are unchanged.", "",
             "Recover a preserved snapshot with `git worktree add --detach <directory> <commit>` or inspect a file with `git show <commit>:<path>`.", "",
             "| Former branch | Immutable source snapshot | Present at snapshot |", "| --- | --- | --- |"]
    lines.extend(f"| branch `{row['name']}` | [{row['head'][:12]}]({row['snapshot_url']}) | {'yes' if row['present_at_observation'] else 'no'} |"
                 for row in receipt["branches"])
    return "\n".join(lines) + "\n"


def assert_allowed_changes(base, *, cwd=None):
    changed = set(git("diff", "--name-only", base, cwd=cwd).stdout.splitlines())
    changed.update(git("ls-files", "--others", "--exclude-standard", cwd=cwd).stdout.splitlines())
    if changed - ALLOWED_PATHS:
        raise Refusal("Changes extend beyond consolidation records and canonical catalog outputs")


def create_history_commit(base, frozen, *, cwd=None):
    assert_allowed_changes(base, cwd=cwd)
    git("add", "--", *sorted(ALLOWED_PATHS), cwd=cwd)
    tree = git("write-tree", cwd=cwd).stdout.strip()
    changed = set(git("diff", "--name-only", f"{base}^{{tree}}", tree, cwd=cwd).stdout.splitlines())
    if changed - ALLOWED_PATHS:
        raise Refusal("Candidate tree contains an unapproved change")
    parents = [base, *sorted(set(frozen) - reachable(base, cwd=cwd))]
    args = ["-c", "user.name=github-actions[bot]", "-c",
            "user.email=41898282+github-actions[bot]@users.noreply.github.com", "commit-tree", tree]
    for parent in parents:
        args.extend(("-p", parent))
    candidate = valid_sha(git(*args, input="Preserve late branch history without changing active sources\n", cwd=cwd).stdout.strip())
    if not set(frozen) <= reachable(candidate, cwd=cwd):
        raise Refusal("Candidate does not preserve every frozen commit")
    if git("rev-parse", f"{candidate}^1", cwd=cwd).stdout.strip() != base:
        raise Refusal("Candidate first parent is not the frozen main")
    return candidate, parents, sorted(changed)


def run_gates(worktree, evidence, base, *, custody=None):
    catalog = accounting.capture_catalog(
        worktree, evidence / "catalog-accounting", base, custody=custody)
    commands = [
        [sys.executable, "-B", "tools/research_catalog.py", "--write"],
        [sys.executable, "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"],
        *[[sys.executable, "-B", f"tools/{name}.py", "--check"] for name in
          ("research_catalog", "check_references", "audit_checkpoints", "audit_preservation")],
        [sys.executable, "-B", "tools/verify.py", "--changed", base],
    ]
    results = []
    for index, args in enumerate(commands):
        log = evidence / f"gate-{index + 1}.log"
        if index == 0:
            completed = accounting.run_catalog(catalog, args, log, timeout=1500)
        else:
            with log.open("w", encoding="utf-8") as stream:
                completed = subprocess.run(args, cwd=worktree, stdout=stream, stderr=subprocess.STDOUT,
                                           text=True, shell=False, timeout=1500)
        results.append({"command": args, "returncode": completed.returncode, "log": log.name})
        write_result(evidence / "gates.json", {"gates": results})
        if completed.returncode:
            raise Refusal(f"Required maintenance gate {index + 1} failed")
        if index == 0:
            accounting.account_catalog(catalog)


def expected_main_hook(directory, base):
    """Check Git's push advertisement, closing the preflight/read-to-push race."""
    directory.mkdir()
    hook = directory / "pre-push"
    hook.write_text("#!/usr/bin/env python3\nimport sys\n"
                    "rows = [line.split() for line in sys.stdin]\n"
                    f"expected = {base!r}\n"
                    "valid = len(rows) == 1 and len(rows[0]) == 4 and rows[0][2] == 'refs/heads/main' and rows[0][3] == expected\n"
                    "sys.exit(0 if valid else 1)\n", encoding="utf-8")
    hook.chmod(0o700)
    return directory


def clear_nonfastforward_rejection(stdout):
    return any(line.startswith("!\t") and "\t[rejected] (" in line
               and ":refs/heads/main\t" in line
               and line.endswith(("[rejected] (fetch first)", "[rejected] (non-fast-forward)"))
               for line in stdout.splitlines())


def publish_candidate(base, candidate, result, output, hooks):
    if retirement.remote_heads().get(retirement.MAIN) != base:
        result.update(status="main_changed_before_push", safe_retry=True)
        return
    require_no_open_main_prs()
    result.update(status="push_in_flight", publication_outcome="unknown", safe_retry=False)
    write_result(output, result)
    pushed = git("-c", f"core.hooksPath={hooks}", "push", "--porcelain", "origin",
                 f"{candidate}:refs/heads/main", check=False)
    observed = retirement.remote_heads().get(retirement.MAIN)
    if observed == candidate:
        result.update(status="published", publication_outcome="confirmed", published_head=candidate)
        return
    if observed and observed != base:
        valid_sha(observed)
        git("fetch", "--no-tags", "--filter=blob:none", "origin", observed)
        if candidate in reachable(observed):
            result.update(status="published", publication_outcome="confirmed", published_head=candidate,
                          observed_main=observed)
            return
    if (pushed.returncode and observed != base and clear_nonfastforward_rejection(pushed.stdout)):
        result.update(status="main_changed_push_rejected", publication_outcome="not_published", safe_retry=True)
    else:
        result.update(status="publication_unknown", safe_retry=False)


def reconcile(*, apply, merged_pr, output, result):
    # Older queued retirement definitions still check out current main.
    workflow_ref = os.environ.get("GITHUB_WORKFLOW_REF", "")
    retirement_workflow = (
        f"{retirement.REPOSITORY}/.github/workflows/retire-consolidated-branches.yml@refs/")
    if (apply and retirement.RETIREMENT_APPLY_PAUSED
            and os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == retirement.REPOSITORY
            and workflow_ref.startswith(retirement_workflow)
            and workflow_ref != retirement_workflow):
        raise Refusal(
            "Retirement workflow reconciliation apply is temporarily paused pending active-research ownership protection")
    base = check_clean_main()
    require_no_open_main_prs()
    old = json.loads(git("show", f"{base}:{RECEIPT}").stdout)
    previous = receipt_heads(old)
    merged = retirement.merged_pr_branch(merged_pr)
    heads = retirement.remote_heads()
    updates = snapshot_changes(old, heads, merged["head"])
    result.update(snapshot_main=base, remote_heads=heads, changed_branch_names=updates)
    if heads[retirement.MAIN] != base:
        result.update(status="main_changed_before_snapshot", safe_retry=True)
        return
    frozen = previous | set(heads.values()) | {merged["head"]}
    missing = frozen - reachable(base)
    result.update(frozen_heads=sorted(frozen), new_ancestry_heads=sorted(missing))
    if not updates and not missing:
        result.update(status="unchanged")
        return
    if not apply:
        result.update(status="dry_run")
        return
    if missing:
        git("fetch", "--no-tags", "--filter=blob:none", "origin", *sorted(missing))
    if retirement.remote_heads().get(retirement.MAIN) != base:
        result.update(status="main_changed_before_preparation", safe_retry=True)
        return
    parents = [base, *sorted(missing)]
    revised = updated_receipt(old, heads, base, parents, frozen)
    evidence = output.parent / (output.stem + "-evidence")
    evidence.mkdir(parents=True, exist_ok=False)
    result["evidence_directory"] = str(evidence)
    hooks = expected_main_hook(evidence / "push-hooks", base)
    temporary = Path(tempfile.mkdtemp(prefix="p196-catchup-", dir=evidence))
    worktree = temporary / "checkout"
    added = False
    custody = accounting.Custody(worktree, evidence, base)
    try:
        git("worktree", "add", "--detach", str(worktree), base)
        added = True
        accounting.update_history(worktree, evidence / "history-accounting", base, {
            RECEIPT: (json.dumps(revised, indent=2) + "\n").encode("utf-8"),
            HISTORY: history_document(revised).encode("utf-8"),
        }, custody=custody)
        run_gates(worktree, evidence, base, custody=custody)
        candidate, actual_parents, changed = create_history_commit(base, frozen, cwd=worktree)
        if actual_parents != parents:
            raise Refusal("Recorded history parents disagree with the candidate")
        result.update(candidate=candidate, parents=actual_parents, changed_files=changed)
        (evidence / "candidate.patch").write_text(git("diff", base, candidate, cwd=worktree).stdout, encoding="utf-8")
        write_result(evidence / "branch-receipt.json", revised)
        publish_candidate(base, candidate, result, output, hooks)
    finally:
        if added:
            original_error = sys.exc_info()[1]
            try:
                cleanup = accounting.cleanup_decision(custody)
            except BaseException as custody_error:
                cleanup = {
                    "complete": False, "status": "INCOMPLETE_RETAIN_WORKTREE",
                    "worktree": str(worktree),
                    "failures": [{"phase": "cleanup-decision",
                                  "error_type": type(custody_error).__name__,
                                  "error": str(custody_error)}],
                }
            result["worktree_custody"] = cleanup
            removal_failure = None
            if cleanup.get("complete") is True:
                try:
                    removed = git("worktree", "remove", "--force", str(worktree), check=False)
                    if removed.returncode:
                        removal_failure = {
                            "phase": "worktree-remove", "kind": "nonzero-exit",
                            "returncode": removed.returncode,
                        }
                except BaseException as removal_error:
                    removal_failure = {
                        "phase": "worktree-remove", "kind": "exception",
                        "error_type": type(removal_error).__name__,
                        "error": str(removal_error),
                    }
            if cleanup.get("complete") is not True or removal_failure is not None:
                result.update(retained_worktree=str(worktree), safe_retry=False,
                              custody_failure=cleanup.get("failures", []))
                if removal_failure is not None:
                    result["worktree_cleanup_failure"] = removal_failure
                if original_error is not None:
                    result["custody_original_error"] = {
                        "error_type": type(original_error).__name__,
                        "error": str(original_error),
                    }
                try:
                    print(json.dumps({
                        "retained_worktree": str(worktree),
                        "worktree_custody": cleanup,
                        "worktree_cleanup_failure": removal_failure,
                        "original_error": result.get("custody_original_error"),
                    }, sort_keys=True), file=sys.stderr)
                except BaseException as diagnostic_error:
                    result["custody_diagnostic_error"] = {
                        "error_type": type(diagnostic_error).__name__,
                        "error": str(diagnostic_error),
                    }
        try:
            temporary.rmdir()
        except OSError:
            pass


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true")
    parser.add_argument("--merged-pr", type=int, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    output = args.output.resolve()
    if output == ROOT or ROOT in output.parents:
        parser.error("--output must be outside the Git checkout")
    result = {"schema_version": 1, "repository": retirement.REPOSITORY,
              "mode": "apply" if args.apply else "dry_run", "status": "started", "safe_retry": False}
    try:
        write_result(output, result)
        reconcile(apply=args.apply, merged_pr=args.merged_pr, output=output, result=result)
    except (Refusal, OSError, ValueError, subprocess.TimeoutExpired) as exc:
        result.update(status="refused", safe_retry=False,
                      error=str(exc) if isinstance(exc, Refusal) else "Cannot complete verified history preservation")
    write_result(output, result)
    print(json.dumps({key: result[key] for key in ("status", "mode", "safe_retry", "error") if key in result}, sort_keys=True))
    return 0 if result["status"] in {"published", "unchanged", "dry_run"} else 2


if __name__ == "__main__":
    raise SystemExit(main())
