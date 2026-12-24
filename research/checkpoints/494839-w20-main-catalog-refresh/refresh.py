#!/usr/bin/env python3
"""Refresh current history catalogs; publish only the already checked W20 payload.

No Lean, tests of repository mathematics, cache restoration, or ledger writes.
The normal nonforce push is guarded by its advertised old SHA in pre-push.
"""
import csv
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

SHA = re.compile(r"[0-9a-f]{40}")
ROOT = "research/checkpoints/494839-w20-main-catalog-refresh"
COMMANDS = [
    ["python3", "tools/research_catalog.py", "--write"],
    ["python3", "tools/research_catalog.py", "--check"],
    ["python3", "tools/check_references.py", "--check"],
    ["python3", "tools/audit_checkpoints.py", "--check"],
    ["python3", "tools/audit_preservation.py", "--check"],
]
HOOK = """#!/usr/bin/env python3
import os, sys
rows = [line.split() for line in sys.stdin if line.strip()]
expected = os.environ["W20_EXPECTED_MAIN"]
proposed = os.environ["W20_PROPOSED_MAIN"]
if len(rows) != 1 or len(rows[0]) != 4:
    raise SystemExit("CAS refused: exactly one ref update required")
_, local_sha, remote_ref, remote_sha = rows[0]
if remote_ref != "refs/heads/main" or remote_sha != expected or local_sha != proposed:
    raise SystemExit("CAS refused: advertised main or proposed commit changed")
"""

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def pin(data):
    return {"bytes": len(data), "sha256": sha256(data), "git_blob": blob(data)}

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def git(repo, *args, data=None, env=None, check=True):
    merged = os.environ.copy()
    if env:
        merged.update(env)
    p = subprocess.run(["git", *args], cwd=repo, input=data, capture_output=True,
                       env=merged, timeout=300)
    if check and p.returncode:
        raise RuntimeError("git command failed: " + repr(args) + "\n" +
                           p.stderr.decode("utf-8", "replace"))
    return p

def textgit(repo, *args, **kwargs):
    return git(repo, *args, **kwargs).stdout.decode().strip()

def tree(repo, rev):
    found = {}
    for row in git(repo, "ls-tree", "-r", "-z", "--full-tree", rev).stdout.split(b"\0"):
        if row:
            meta, name = row.split(b"\t", 1)
            mode, kind, oid = meta.decode().split()
            found[name.decode("utf-8")] = {"mode": mode, "type": kind, "sha": oid}
    return found

def changes(a, b):
    return {p for p in set(a) | set(b) if a.get(p) != b.get(p)}

def regular(record, oid):
    return record == {"mode": "100644", "type": "blob", "sha": oid}

def check_scope(base, current, allowed):
    bad = changes(base, current) - set(allowed)
    need(not bad, "current main has unreviewed changes: " + repr(sorted(bad)))
    need(set(base) <= set(current), "current main deleted a baseline path")

def check_pins(entries, cfg, payload, refreshed=()):
    for item in payload:
        if item["path"] not in refreshed:
            need(entries.get(item["path"]) == {k: item[k] for k in ("mode", "type", "sha")},
                 "payload identity changed: " + item["path"])
    for group in ("source_files", "registry_files", "import_sources", "protected_files"):
        for path, oid in cfg[group].items():
            need(regular(entries.get(path), oid), group + " mismatch: " + path)

def remote_main(repo):
    lines = git(repo, "ls-remote", "--refs", "origin", "refs/heads/main").stdout.decode().splitlines()
    need(len(lines) == 1, "main ref missing or ambiguous")
    oid, ref = lines[0].split()
    need(SHA.fullmatch(oid) and ref == "refs/heads/main", "invalid main ref")
    return oid

def create_commit(repo, oid, parents, message):
    need(all(SHA.fullmatch(p) for p in parents), "invalid commit parent")
    args = ["commit-tree", oid]
    for p in parents:
        args += ["-p", p]
    result = textgit(repo, *args, data=(message + "\n").encode(), env={
        "GIT_AUTHOR_NAME": "W20 metadata publication",
        "GIT_AUTHOR_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
        "GIT_COMMITTER_NAME": "W20 metadata publication",
        "GIT_COMMITTER_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
    })
    need(SHA.fullmatch(result), "invalid created commit")
    return result

def command(repo, argv, evidence, number):
    start = time.monotonic()
    try:
        p = subprocess.run(argv, cwd=repo, capture_output=True, timeout=300,
                           env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
    except subprocess.TimeoutExpired as exc:
        p = subprocess.CompletedProcess(argv, 124, exc.stdout or b"",
                                        (exc.stderr or b"") + b"\nmetadata command timeout\n")
    out = evidence / f"{number:02d}.stdout.log"
    err = evidence / f"{number:02d}.stderr.log"
    out.write_bytes(p.stdout)
    err.write_bytes(p.stderr)
    row = {"argv": argv, "returncode": p.returncode, "seconds": time.monotonic() - start,
           "stdout": out.name, "stdout_sha256": sha256(p.stdout),
           "stderr": err.name, "stderr_sha256": sha256(p.stderr)}
    return row

def catalog_outputs(worktree):
    sys.path.insert(0, str(worktree / "tools"))
    spec = importlib.util.spec_from_file_location("research_catalog", worktree / "tools/research_catalog.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    try:
        spec.loader.exec_module(mod)
        return set(mod.OUTPUTS)
    finally:
        sys.path.pop(0)
        del sys.modules[spec.name]

def history_rows(worktree, paths):
    with (worktree / "docs/catalog/files.csv").open(newline="", encoding="utf-8") as f:
        rows = {r["path"]: r for r in csv.DictReader(f)}
    answer = {}
    for path in paths:
        data = (worktree / path).read_bytes()
        row = rows.get(path)
        need(row is not None, "history missing from actual catalog: " + path)
        need(row["sha256"] == sha256(data) and int(row["bytes"]) == len(data),
             "stale history catalog row: " + path)
        answer[path] = {"source": pin(data), "catalog_row": row}
    return answer

def main():
    repo = Path.cwd().resolve()
    config_path = repo / ROOT / "INPUTS.json"
    raw = config_path.read_bytes()
    need(sha256(raw) == os.environ["INPUTS_SHA256"], "INPUTS hash mismatch")
    cfg = json.loads(raw)
    source = textgit(repo, "rev-parse", "HEAD")
    need(source == os.environ["GITHUB_SHA"], "source/HEAD mismatch")
    need(os.environ["GITHUB_REPOSITORY"] == cfg["repository"], "repository mismatch")
    need(os.environ["GITHUB_REF_NAME"] == cfg["branch"], "temporary CI branch mismatch")
    need(cfg["max_attempts"] == 3 and cfg["commands"] == COMMANDS, "unexpected execution scope")
    need(len(cfg["source_files"]) == 50 and len(cfg["registry_files"]) == 19 and
         len(cfg["import_sources"]) == 87, "mathematical identity counts changed")
    initial_tree = tree(repo, source)
    need(regular(initial_tree.get(ROOT + "/INPUTS.json"), blob(raw)), "dirty INPUTS")
    for name, expected in cfg["support_files"].items():
        data = (repo / ROOT / name).read_bytes()
        need(pin(data) == expected and regular(initial_tree.get(ROOT + "/" + name), blob(data)),
             "support file mismatch: " + name)
    payload = json.loads((repo / ROOT / "PAYLOAD.json").read_text())
    need(len(payload) == 887 and len({x["path"] for x in payload}) == 887, "payload count/duplicates")
    need(all(x["mode"] == "100644" and x["type"] == "blob" and SHA.fullmatch(x["sha"])
             and not Path(x["path"]).is_absolute() and ".." not in Path(x["path"]).parts
             for x in payload), "unsafe payload")
    temporary = Path(os.environ["RUNNER_TEMP"])
    need(temporary.is_absolute() and temporary.resolve() == temporary, "unsafe RUNNER_TEMP")
    destination = temporary / "w20-main-catalog-refresh"
    need(not destination.exists() and not destination.is_symlink(), "evidence destination exists")
    destination.mkdir(mode=0o700)
    need(not destination.is_relative_to(repo), "evidence must be outside checkout")
    workspaces = temporary / "w20-main-catalog-worktrees"
    need(not workspaces.exists() and not workspaces.is_symlink(), "worktree destination exists")
    workspaces.mkdir(mode=0o700)
    report = {"schema": "w20-current-main-catalog-refresh-v1", "status": "running",
              "source_commit": source, "inputs_sha256": sha256(raw),
              "run_id": int(os.environ["GITHUB_RUN_ID"]),
              "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
              "prior_metadata_run_id": 51656330207, "new_lean_invocations": [],
              "cache_or_ledger_writes": [], "repository_test_reruns": [],
              "attempts": [], "publication": None}
    (destination / "configuration.json").write_bytes(raw)
    (destination / "payload.json").write_bytes((repo / ROOT / "PAYLOAD.json").read_bytes())
    try:
        for ref in cfg["fetch_commits"]:
            need(SHA.fullmatch(ref), "invalid immutable fetch")
            git(repo, "fetch", "--no-tags", "--depth=1", "origin", ref)
        base = tree(repo, cfg["base_main"])
        candidate = tree(repo, cfg["candidate"])
        need(textgit(repo, "rev-parse", cfg["candidate"] + "^{tree}") == cfg["candidate_tree"],
             "candidate tree mismatch")
        check_pins(candidate, cfg, payload)
        expected_candidate = dict(base)
        expected_candidate.update({x["path"]: {k: x[k] for k in ("mode", "type", "sha")} for x in payload})
        need(candidate == expected_candidate, "candidate is not the exact 873+14 overlay")
        receipt_data = git(repo, "show", cfg["metadata_publication"] + ":" + cfg["metadata_receipt_path"]).stdout
        need(pin(receipt_data) == cfg["metadata_receipt"], "prior successful metadata receipt mismatch")
        receipt = json.loads(receipt_data)
        need(receipt["run_id"] == 51656330207 and receipt["status"] ==
             "maintenance-passed-historical-mathematics-preserved" and
             receipt["new_lean_invocations"] == [] and receipt["source_registry_unchanged"],
             "prior metadata status mismatch")
        hooks = destination / "hooks"
        hooks.mkdir()
        hook = hooks / "pre-push"
        hook.write_text(HOOK)
        hook.chmod(0o700)
        for attempt in range(1, cfg["max_attempts"] + 1):
            folder = destination / f"attempt-{attempt}"
            folder.mkdir()
            expected = remote_main(repo)
            git(repo, "fetch", "--no-tags", "--depth=1", "origin", expected)
            current = tree(repo, expected)
            check_scope(base, current, cfg["allowed_main_changes"])
            check_pins(candidate, cfg, payload)
            index = folder / "index"
            environment = {"GIT_INDEX_FILE": str(index)}
            git(repo, "read-tree", expected, env=environment)
            updates = "".join(f'{x["mode"]} {x["sha"]}\t{x["path"]}\n' for x in payload)
            git(repo, "update-index", "--index-info", data=updates.encode(), env=environment)
            prepared_tree = textgit(repo, "write-tree", env=environment)
            prepared = create_commit(repo, prepared_tree, [expected, cfg["candidate"]],
                                     "[skip ci] Prepare exact accepted W20 payload for catalog refresh")
            worktree = workspaces / f"attempt-{attempt}"
            git(repo, "-c", "core.hooksPath=" + str(hooks), "worktree", "add", "--detach", str(worktree), prepared)
            before = tree(worktree, "HEAD")
            expected_before = dict(current)
            expected_before.update({x["path"]: {k: x[k] for k in ("mode", "type", "sha")} for x in payload})
            need(before == expected_before, "prepared tree differs from exact scoped overlay")
            check_pins(before, cfg, payload)
            outputs = catalog_outputs(worktree)
            refresh = set(cfg["refresh_paths"])
            need(len(refresh) == 5 and refresh <= outputs, "refresh scope not in canonical OUTPUTS")
            need(set(cfg["history_paths"]).isdisjoint(outputs), "history must remain ordinary input")
            row = {"attempt": attempt, "expected_main": expected, "prepared_tree": prepared_tree,
                   "commands": [], "status": "running"}
            report["attempts"].append(row)
            for number, argv in enumerate(COMMANDS, 1):
                result = command(worktree, argv, folder, number)
                row["commands"].append(result)
                write_json(destination / "receipt.json", report)
                need(result["returncode"] == 0, "metadata command failed: " + repr(argv))
            changed = set(textgit(worktree, "diff", "--name-only", "--no-renames").splitlines())
            untracked = git(worktree, "ls-files", "--others", "--exclude-standard", "-z").stdout
            need(not untracked, "unexpected untracked files")
            need(changed <= refresh, "unexpected generated delta: " + repr(sorted(changed - refresh)))
            row["history_rows"] = history_rows(worktree, cfg["history_paths"])
            if changed:
                git(worktree, "add", "--", *sorted(changed & outputs))
            final_tree = textgit(worktree, "write-tree")
            final_entries = tree(worktree, final_tree)
            need(changes(before, final_entries) == changed, "index/source mismatch")
            check_pins(final_entries, cfg, payload, refreshed=refresh)
            for path in cfg["history_paths"]:
                need(final_entries[path] == current[path], "current history changed")
            row["refreshed_paths"] = {p: final_entries[p] for p in sorted(changed)}
            for path in sorted(refresh):
                retained = folder / "refreshed" / path
                retained.parent.mkdir(parents=True, exist_ok=True)
                retained.write_bytes((worktree / path).read_bytes())
            proposed = create_commit(repo, final_tree, [expected, source, cfg["retention_commit"]],
                                     "[skip ci] Publish accepted W20 sources with current history catalogs")
            parents = textgit(repo, "show", "-s", "--format=%P", proposed).split()
            need(parents == [expected, source, cfg["retention_commit"]], "publication parent mismatch")
            git(repo, "merge-base", "--is-ancestor", expected, proposed)
            row.update({"proposed_commit": proposed, "proposed_tree": final_tree})
            if remote_main(repo) != expected:
                row["status"] = "main-advanced-before-push"
                write_json(destination / "receipt.json", report)
                continue
            pushed = git(repo, "-c", "core.hooksPath=" + str(hooks), "push", "--porcelain",
                         "origin", proposed + ":refs/heads/main", check=False, env={
                             "W20_EXPECTED_MAIN": expected, "W20_PROPOSED_MAIN": proposed})
            (folder / "push.stdout.log").write_bytes(pushed.stdout)
            (folder / "push.stderr.log").write_bytes(pushed.stderr)
            row["push_returncode"] = pushed.returncode
            observed = remote_main(repo)
            if pushed.returncode:
                row["status"] = "push-rejected"
                row["observed_main"] = observed
                write_json(destination / "receipt.json", report)
                need(observed != expected, "non-race publication failure")
                continue
            git(repo, "fetch", "--no-tags", "--depth=1", "origin", proposed)
            need(textgit(repo, "rev-parse", proposed + "^{tree}") == final_tree, "published tree mismatch")
            row["status"] = "published"
            report["status"] = "published-current-history-catalogs"
            report["publication"] = {"commit": proposed, "tree": final_tree, "expected_main": expected,
                                     "observed_main_after_push": observed, "nonforce": True,
                                     "advertised_old_sha_checked": True}
            write_json(destination / "receipt.json", report)
            print(json.dumps(report["publication"], sort_keys=True))
            return
        raise RuntimeError("all three bounded main leases were lost; no unreviewed merge attempted")
    except Exception as exc:
        report["status"] = "failed"
        report["error"] = str(exc)
        raise
    finally:
        write_json(destination / "receipt.json", report)

if __name__ == "__main__":
    main()

