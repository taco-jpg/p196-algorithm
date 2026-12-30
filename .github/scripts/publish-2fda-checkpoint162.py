"""Publish frozen checkpoint162 after the unchanged whole-repository gates.

The existing owned continuation branch is retained for ongoing research.
No native proof acceptance is repeated here.
"""
from pathlib import Path
import hashlib
import json
import os
import re
import runpy
import shutil
import subprocess
import sys
import time
import urllib.error
import urllib.request

ROOT = Path.cwd()
OUT = Path(os.environ["RUNNER_TEMP"]) / "p196-2fda-checkpoint162"
OUT.mkdir(parents=True, exist_ok=True)
BRANCH = "research/2fda-checkpoint162-native"
ORIGINAL_BASE = "9b8209e865bf78c5108dc6fa548de3c27adde983"
FROZEN_PREPARATION = "2d86be75cdda22aaa3e6b467639cca55aac23e5d"
PREFIX = "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation"
WORKFLOW = ".github/workflows/research-2fda-checkpoint162-publication.yml"
DRIVER = ".github/scripts/publish-2fda-checkpoint162.py"
STATE = {
    "schema": "p196.checkpoint162.hosted-publication.v1",
    "status": "RUNNING",
    "run_id": os.environ["GITHUB_RUN_ID"],
    "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
    "workflow_head": os.environ["GITHUB_SHA"],
    "branch": BRANCH,
    "original_base": ORIGINAL_BASE,
    "frozen_preparation": FROZEN_PREPARATION,
    "native_pairs": 215,
    "native_public_endpoints": 936,
    "finite_checkpoint_blocks": 12,
    "finite_certified_through": 6144,
    "endpoint_scope": "Counts are checked artifact interfaces, including attributed historical compatibility interfaces, arithmetic helpers, history projections and finite checkpoints; they are not counts of new mathematical results.",
    "historical_compatibility_modules_zero_novelty": 2,
    "additional_historical_interfaces_zero_novelty": 11,
    "legacy_duplicate011_disclosed": True,
    "legacy_duplicate011_new_credit": 0,
    "new_public_endpoints": 932,
    "computation_support_modules_zero_novelty": 3,
    "computation_support_interfaces_zero_novelty": 26,
    "historical_cache_pairs": 1,
    "historical_cache_endpoints": 4,
    "new_canonical_admissions": 0,
    "native_proof_invocations": 0,
    "raw_object_decodes": 0,
    "actual196_resolved": False,
    "gates": [],
}


def save():
    (OUT / "publication.json").write_text(json.dumps(STATE, indent=2) + "\n")


def git(*args, check=True):
    result = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True)
    if check and result.returncode:
        raise RuntimeError(f"git {args}: {result.stderr[-8000:]}")
    return result


def remote_tip(branch):
    rows = git("ls-remote", "--heads", "origin", "refs/heads/" + branch).stdout.splitlines()
    assert len(rows) == 1, (branch, rows)
    return rows[0].split()[0]


def pin(path):
    data = path.read_bytes()
    return {
        "blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "sha256": hashlib.sha256(data).hexdigest(),
        "bytes": len(data),
    }



def read_runtime_aliases(directory):
    manifest_path = directory / "runtime-restoration.json"
    if not manifest_path.exists():
        return {}
    manifest = json.loads(manifest_path.read_text())
    assert manifest["schema"] == 1 and manifest["root"] == PREFIX
    aliases = {row["path"]: row for row in manifest["files"]}
    assert len(aliases) == manifest["removed_paths"] == len(manifest["files"])
    for key, row in aliases.items():
        canonical = row["canonical_path"]
        for name in (key, canonical):
            relative = Path(name)
            assert not relative.is_absolute() and ".." not in relative.parts, name
        assert canonical not in aliases and row["git_mode"] == "100644", key
    return aliases


def pin_frozen_input(directory, relative, expected, aliases):
    path = directory / relative
    if path.is_file() or relative not in aliases:
        return pin(path)
    row = aliases[relative]
    assert {"blob": row["git_blob"], "sha256": row["sha256"], "bytes": row["bytes"]} == expected, relative
    canonical = directory / row["canonical_path"]
    assert canonical.is_file() and not canonical.is_symlink(), str(canonical)
    return pin(canonical)


def gate(name, command):
    row = {"name": name, "command": command, "status": "RUNNING"}
    STATE["gates"].append(row)
    save()
    start = time.monotonic()
    log = OUT / (name + ".log")
    with log.open("wb") as stream:
        result = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    row.update(exit_code=result.returncode, elapsed_seconds=time.monotonic() - start,
               log=log.name, log_pin=pin(log), status="PASS" if result.returncode == 0 else "FAILED")
    save()
    print(json.dumps(row), flush=True)
    if result.returncode:
        raise RuntimeError(f"Required gate failed: {name}; see the complete retained log")


def recover_historical_inputs():
    # Reuse the pinned source universe from the existing verification workflow.
    commits = {
        "4d4dd7f7a6b7310187c28fd19a79ecd81b584b27", "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476",
        "39e7ef50f24e0034472ea72c41fae81991c9eba7", "3f9c7b11fd03445bef34094afc33fdd6512778e1",
        "8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7", "9ff57c54751da220f1d2b1bac9e7774ccca7d0e6",
        "c479ac69d22ef7313c70b64769ce94ab1021c59f", "e879d8e8ca113534f8f0ad56649d1719d42c3b74",
        "ea713112f7766907e748751b1c599da42edd0c15", "f53d96cfc8711d27bf2c3088667bcd0af26a66ed",
    }
    for path in ROOT.rglob("source_manifest.json"):
        value = json.loads(path.read_text())
        source = value.get("verified_source_commit") or value.get("source_commit")
        if source is None:
            continue
        assert isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source), str(path)
        commits.add(source)
    for source in sorted(commits):
        if git("cat-file", "-e", source + "^{commit}", check=False).returncode:
            git("fetch", "--no-tags", "--depth=1", "origin", source)
    STATE["historical_source_commits"] = sorted(commits)
    save()



def api(method, route, value=None):
    assert os.environ["GITHUB_REPOSITORY"] == "taco-jpg/p196-algorithm"
    token = os.environ["GH_TOKEN"]
    data = None if value is None else json.dumps(value).encode()
    request = urllib.request.Request(
        os.environ.get("GITHUB_API_URL", "https://api.github.com") +
        "/repos/taco-jpg/p196-algorithm/" + route,
        data=data, method=method,
        headers={"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                 "Content-Type": "application/json", "X-GitHub-Api-Version": "2022-11-28"})
    with urllib.request.urlopen(request, timeout=60) as response:
        body = response.read()
        return json.loads(body) if body else None


def publish_checked_branch(final):
    assert remote_tip(BRANCH) == STATE["workflow_head"], "Owned continuation branch advanced"
    attempted = git("push", "origin", "HEAD:refs/heads/" + BRANCH, check=False)
    (OUT / "branch-push.log").write_text(attempted.stdout + attempted.stderr)
    STATE["git_branch_push"] = {"exit_code": attempted.returncode,
                                "log_pin": pin(OUT / "branch-push.log")}
    save()
    if attempted.returncode == 0:
        return "PUBLISHED_NORMAL_GIT_PUSH"
    # A rejected ref transaction can still leave the exact uploaded objects.
    # Use only the ordinary authorized API, with no force or rule changes.
    remote = api("GET", "git/commits/" + final)
    assert remote["sha"] == final and remote["tree"]["sha"] == STATE["checked_tree"]
    assert remote_tip(BRANCH) == STATE["workflow_head"], "Owned continuation branch advanced"
    api("PATCH", "git/refs/heads/" + BRANCH, {"sha": final, "force": False})
    assert remote_tip(BRANCH) == final
    return "PUBLISHED_NORMAL_API_AFTER_EXACT_COMMIT_CHECK"


def retire_exact_owned_branch(branch, expected_tip, current_main):
    rows = git("ls-remote", "--heads", "origin", "refs/heads/" + branch).stdout.splitlines()
    if not rows:
        return {"branch": branch, "status": "ALREADY_ABSENT"}
    observed = rows[0].split()[0]
    if len(rows) != 1 or observed != expected_tip:
        return {"branch": branch, "status": "RETAINED_CHANGED_TIP", "observed": observed}
    git("merge-base", "--is-ancestor", expected_tip, current_main)
    if remote_tip("main") != current_main:
        return {"branch": branch, "status": "RETAINED_MAIN_ADVANCED"}
    result = git("push", "--force-with-lease=refs/heads/" + branch + ":" + expected_tip,
                 "origin", ":refs/heads/" + branch, check=False)
    log = OUT / ("retirement-" + branch.rsplit("/", 1)[-1] + ".log")
    log.write_text(result.stdout + result.stderr)
    absent = not git("ls-remote", "--heads", "origin", "refs/heads/" + branch).stdout.strip()
    return {"branch": branch, "expected_tip": expected_tip, "reachable_from_main": current_main,
            "exit_code": result.returncode, "remote_ref_absent": absent, "log_pin": pin(log),
            "status": "RETIRED_WITH_EXACT_SHA_LEASE" if result.returncode == 0 and absent
                      else "RETAINED_DELETE_REJECTED"}


def main():
    assert os.environ["GITHUB_REF_NAME"] == BRANCH
    git("config", "user.name", "github-actions[bot]")
    git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    assert git("rev-parse", "HEAD").stdout.strip() == STATE["workflow_head"]
    assert not git("status", "--porcelain=v1").stdout.strip()
    git("merge-base", "--is-ancestor", FROZEN_PREPARATION, "HEAD")
    sys.path.insert(0, str(ROOT / "tools"))
    outputs = {str(path) for path in runpy.run_path(str(ROOT / "tools/research_catalog.py"))["OUTPUTS"]}
    STATE["generated_outputs_source"] = "tools/research_catalog.py:OUTPUTS"
    STATE["declared_generated_outputs"] = sorted(outputs)
    main_before = remote_tip("main")
    STATE["main_before"] = main_before
    git("fetch", "--no-tags", "origin", main_before)
    git("merge-base", "--is-ancestor", ORIGINAL_BASE, main_before)
    if main_before != ORIGINAL_BASE:
        merge = git("merge", "--no-commit", "--no-ff", main_before, check=False)
        (OUT / "merge.log").write_text(merge.stdout + merge.stderr)
        conflicts = set(filter(None, git("diff", "--name-only", "--diff-filter=U", "-z").stdout.split("\0")))
        if merge.returncode and (not conflicts or not conflicts <= outputs):
            raise RuntimeError("Concurrent source conflict; preserve the branch and reconcile explicitly")
        if conflicts:
            git("checkout", "--ours", "--", *sorted(conflicts))
            git("add", "--", *sorted(conflicts))
        STATE["concurrent_main_merge"] = {"commit": main_before, "catalog_conflicts": sorted(conflicts)}
    STATE["prior_owned_branch_retirement"] = {
        "branch": "research/2fda-checkpoint161-publication",
        "status": "NO_ACTION_PREVIOUS_REF_ALREADY_RETIRED",
        "authority": "39f87f3d990c59ea980e17d9dc6780f6803f957c"}
    save()
    manifest_path = ROOT / PREFIX / "MANIFEST.json"
    manifest = json.loads(manifest_path.read_text())
    aliases = read_runtime_aliases(manifest_path.parent)
    checked = []
    assert isinstance(manifest["files"], dict), "Expected canonical relative file hash map"
    for relative, expected in manifest["files"].items():
        target = Path(relative)
        assert not target.is_absolute() and ".." not in target.parts, relative
        path = manifest_path.parent / target
        assert pin_frozen_input(manifest_path.parent, relative, expected, aliases) == expected, relative
        checked.append({"path": path.relative_to(ROOT).as_posix(), "pin": expected})
    assert len(checked) == manifest["file_count"]
    assert sum(row["pin"]["bytes"] for row in checked) == manifest["total_bytes"]
    for row in manifest["reused_physical_artifacts"]:
        assert pin(ROOT / row["path"]) == row["pin"], row["path"]
        checked.append(row)
    STATE["frozen_manifest_pin"] = pin(manifest_path)
    STATE["frozen_materialization"] = {"checked_files": len(checked), "all_full_bytes_exact": True}
    save()
    recover_historical_inputs()
    for name, command in [
        ("catalog_write", ["python3", "tools/research_catalog.py", "--write"]),
        ("catalog_check", ["python3", "tools/research_catalog.py", "--check"]),
        ("references", ["python3", "tools/check_references.py", "--check"]),
        ("checkpoints", ["python3", "tools/audit_checkpoints.py", "--check"]),
        ("preservation", ["python3", "tools/audit_preservation.py", "--check"]),
        ("language", ["python3", "tools/check_documentation_language.py", "--check"]),
        ("changed_verification", ["python3", "tools/verify.py", "--changed", main_before]),
    ]:
        gate(name, command)
    untracked = set(filter(None, git("ls-files", "--others", "--exclude-standard", "-z").stdout.split("\0")))
    assert not untracked, sorted(untracked)
    unstaged = set(filter(None, git("diff", "--name-only", "-z").stdout.split("\0")))
    assert unstaged <= outputs, sorted(unstaged - outputs)
    if unstaged:
        git("add", "--", *sorted(unstaged))
    changed = set(filter(None, git("diff", "--cached", "--name-only", "-z", main_before).stdout.split("\0")))
    allowed = outputs | {WORKFLOW, DRIVER} | {row["path"] for row in manifest["reused_physical_artifacts"]}
    assert all(path in allowed or path.startswith(PREFIX + "/") for path in changed), sorted(changed - allowed)
    STATE["final_changed_files"] = [{"path": path, "pin": pin(ROOT / path)} for path in sorted(changed)]
    for name in sorted(outputs):
        target = OUT / "generated" / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, target)
    STATE["checked_tree"] = git("write-tree").stdout.strip()
    STATE["status"] = "ALL_REQUIRED_GATES_PASSED"
    save()
    git("config", "user.name", "github-actions[bot]")
    git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    message = OUT / "commit-message.txt"
    message.write_text(
        "Archive checkpoint162 native evidence and regenerate the canonical research catalog\n\n"
        "Preserve 215 checked pairs including one historical cache, 932 newly checked export entries, and exact failed variants.\n"
        "Scope: actual-orbit restrictions, exact history maps, generic arithmetic support and 12 finite checkpoint blocks.\n"
        "Owned registry count remains 261; Decimal196 is open.\n"
        "The unexpected legacy duplicate011 is disclosed with zero additional mathematical credit.\n"
        "All seven repository publication gates passed on the hosted runner. No native proof or\n"
        "opaque object decoding was repeated. All source and transport identities preserve original bytes.\n\n"
        + json.dumps({"run_id": STATE["run_id"], "checked_tree": STATE["checked_tree"],
                      "verified_base": main_before, "frozen_preparation": FROZEN_PREPARATION}, sort_keys=True) + "\n"
    )
    git("commit", "--file", str(message))
    final = git("rev-parse", "HEAD").stdout.strip()
    assert git("rev-parse", "HEAD^{tree}").stdout.strip() == STATE["checked_tree"]
    STATE["published_commit"] = final
    save()
    STATE["branch_publication"] = publish_checked_branch(final)
    save()
    observed = remote_tip("main")
    STATE["main_pre_push"] = observed
    if observed != main_before:
        STATE["status"] = "CHECKED_BRANCH_PUBLISHED_MAIN_ADVANCED"
        save()
        print("CP162_CHECKED_MAIN_ADVANCED", final, observed, flush=True)
        return
    git("merge-base", "--is-ancestor", main_before, final)
    api("PATCH", "git/refs/heads/main", {"sha": final, "force": False})
    current = remote_tip("main")
    git("fetch", "--no-tags", "origin", current)
    git("merge-base", "--is-ancestor", final, current)
    STATE["main_after"] = current
    STATE["status"] = "PUBLISHED_MAIN"
    STATE["continuation_branch"] = {"branch": BRANCH, "status": "RETAINED_ACTIVE_SINGLE_OWNED_BRANCH",
                                     "exact_tip": final, "reachable_from_main": current,
                                     "reason": "Continue authorized mathematical work without creating another branch."}
    save()
    print("CP162_PUBLISHED_MAIN", final, STATE["checked_tree"], flush=True)


try:
    save()
    main()
except BaseException as error:
    STATE["terminal_error"] = repr(error)
    if STATE["status"] != "PUBLISHED_MAIN":
        STATE["status"] = "FAILED_OR_DEFERRED"
    save()
    raise
finally:
    (OUT / "worktree-status.txt").write_text(git("status", "--short", check=False).stdout)
    patch = subprocess.run(["git", "diff", "--binary", "HEAD"], cwd=ROOT, capture_output=True)
    (OUT / "uncommitted.patch").write_bytes(patch.stdout)
    for path in [Path(__file__), ROOT / WORKFLOW]:
        if path.is_file():
            shutil.copyfile(path, OUT / path.name)

    print("CP162_FINAL_RECEIPT_BEGIN", flush=True)
    print(json.dumps(STATE, indent=2), flush=True)
    print("CP162_FINAL_RECEIPT_END", flush=True)
