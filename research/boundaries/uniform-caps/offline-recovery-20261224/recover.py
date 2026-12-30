#!/usr/bin/env python3
"""Recover the reviewed P196 merge without changing mathematical sources or gates."""
import hashlib, json, os, subprocess, sys
from pathlib import Path

BASE = "292d14199e9a60ab09cc84352945e3e558b1d746"
UPSTREAM = "7ecde82274b2655effdda373f6751d84b83120c6"
BRANCH = "research/f86-offline-recovery-20261224"
ROOT = "research/checkpoints/f86-offline-20261224"
BOOTSTRAP = {".github/workflows/research-f86-offline-recovery.yml",
             ROOT + "/recover.py", ROOT + "/continuation.json"}
GENERATED = {"docs/FILE_INDEX.md", "docs/FORMALIZATION_BACKLOG.md", "docs/RESEARCH_INDEX.md",
             "docs/catalog/files.csv", "docs/catalog/projects.json", "docs/catalog/sources.json",
             "docs/catalog/summary.json", "docs/catalog/duplicates.json",
             "docs/catalog/archives.csv.gz", "docs/DRAFT_INDEX.md",
             "docs/ARCHIVE_CONTENTS.md", "docs/COMPUTATION_INDEX.md"}
TOOLS = {"tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
         "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"}
OUT = Path(os.environ["RUNNER_TEMP"]) / "f86-recovery"
OUT.mkdir(exist_ok=True)
def run(*args):
    return subprocess.check_output(args, text=True).strip()
def git(*args):
    return run("git", *args)
def write(name, data):
    (OUT / name).write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
def paths(*args):
    return set(filter(None, subprocess.check_output(["git", *args]).decode().split("\0")))
def tree(ref):
    result = {}
    for row in subprocess.check_output(["git", "ls-tree", "-rz", ref]).split(b"\0"):
        if not row: continue
        meta, path = row.split(b"\t", 1)
        result[path.decode()] = meta.decode()
    return result
def same(expected, actual, names, label):
    bad = [p for p in sorted(names) if expected.get(p) != actual.get(p)]
    if bad: raise RuntimeError(label + ": " + repr(bad[:30]))
def clean():
    subprocess.run(["git", "diff", "--exit-code"], check=True)
    subprocess.run(["git", "diff", "--cached", "--exit-code"], check=True)
def tools_pinned():
    for p, h in TOOLS.items():
        assert hashlib.sha256(Path(p).read_bytes()).hexdigest() == h, p
def remote_head(branch):
    return git("ls-remote", "origin", "refs/heads/" + branch).split()[0]

assert os.environ["GITHUB_REF_NAME"] == BRANCH
if sys.argv[1] == "prepare":
    initial = git("rev-parse", "HEAD")
    assert initial == os.environ["GITHUB_SHA"]
    assert git("show", "-s", "--format=%P", initial) == BASE
    assert paths("diff", "--name-only", "-z", BASE, initial) == BOOTSTRAP
    clean()
    assert remote_head("main") == UPSTREAM, "Reviewed main has advanced."
    subprocess.run(["git", "fetch", "origin", UPSTREAM], check=True)
    common = git("merge-base", BASE, UPSTREAM)
    changed_upstream = paths("diff", "--name-only", "-z", common, UPSTREAM)
    initial_tree, upstream_tree = tree(initial), tree(UPSTREAM)
    # No silently accepted source/control edits: reviewed upstream additions
    # may extend the source tree, but all existing Lean/tooling bytes remain.
    protected = {p for p in initial_tree if p.startswith(("lean/", "tools/")) or p.endswith("AGENTS.md")}
    overlap = protected & changed_upstream
    assert not overlap, "Existing protected source changed: " + repr(sorted(overlap))
    assert not BOOTSTRAP & changed_upstream
    tools_pinned()
    subprocess.run(["git", "config", "user.name", "github-actions[bot]"], check=True)
    subprocess.run(["git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"], check=True)
    merge = subprocess.run(["git", "merge", "--no-ff", "--no-commit", UPSTREAM])
    conflicts = paths("diff", "--name-only", "--diff-filter=U", "-z")
    assert merge.returncode in (0, 1)
    assert conflicts <= GENERATED, "Non-generated merge conflicts: " + repr(sorted(conflicts))
    if merge.returncode: assert conflicts, "Merge failed without expected catalog conflicts."
    for p in sorted(conflicts):
        subprocess.run(["git", "checkout", "--ours", "--", p], check=True)
        subprocess.run(["git", "add", "--", p], check=True)
    assert git("rev-parse", "MERGE_HEAD") == UPSTREAM
    subprocess.run(["python3", "tools/research_catalog.py", "--write"], check=True)
    subprocess.run(["git", "add", "--", *sorted(GENERATED)], check=True)
    assert not paths("diff", "--name-only", "--diff-filter=U", "-z")
    subprocess.run(["git", "diff", "--check"], check=True)
    staged = tree(git("write-tree"))
    same(initial_tree, staged, set(initial_tree) - changed_upstream - GENERATED, "Research bytes changed")
    same(initial_tree, staged, protected, "Protected bytes changed")
    same(upstream_tree, staged, changed_upstream - GENERATED, "Reviewed upstream bytes changed")
    subprocess.run(["python3", "tools/research_catalog.py", "--check"], check=True)
    subprocess.run(["python3", "tools/check_references.py", "--check"], check=True)
    subprocess.run(["git", "commit", "-m", "Integrate reviewed main for source-bound P196 verification"], check=True)
    head = git("rev-parse", "HEAD")
    assert git("show", "-s", "--format=%P", head).split() == [initial, UPSTREAM]
    clean()
    receipt = {"status": "MERGE_PREPARED_GATE_NOT_YET_RUN", "bootstrap": initial,
               "base": BASE, "reviewed_main": UPSTREAM, "common": common, "commit": head,
               "tree": git("rev-parse", "HEAD^{tree}"), "parents": [initial, UPSTREAM],
               "protected_paths_preserved": len(protected),
               "research_paths_preserved": len(set(initial_tree) - changed_upstream - GENERATED),
               "upstream_paths_preserved": len(changed_upstream - GENERATED),
               "resolved_generated_conflicts": sorted(conflicts),
               "P196_resolved": False}
    write("merge_receipt.json", receipt)
    subprocess.run(["git", "update-ref", "refs/heads/f86-checked-recovery", head], check=True)
    subprocess.run(["git", "bundle", "create", str(OUT / "checked_merge.bundle"),
                    "refs/heads/f86-checked-recovery", "^" + BASE], check=True)
    bundle = OUT / "checked_merge.bundle"
    write("bundle_receipt.json", {"sha256": hashlib.sha256(bundle.read_bytes()).hexdigest(),
                                 "bytes": bundle.stat().st_size, "prerequisite": BASE, "head": head})
    print(json.dumps(receipt, sort_keys=True))
elif sys.argv[1] == "publish":
    clean()
    tools_pinned()
    receipt = json.loads((OUT / "merge_receipt.json").read_text())
    head = git("rev-parse", "HEAD")
    assert receipt["commit"] == head
    assert receipt["tree"] == git("rev-parse", "HEAD^{tree}")
    p = OUT / "verification.json"
    report = json.loads(p.read_text())
    assert report["status"] == "passed"
    assert report["mode"] == "changed" and report["base"] == BASE
    assert report["source_commit"] == head and report["errors"] == []
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        assert report["phases"][phase]["status"] == "passed", phase
    assert report["phases"]["kernel_replay"]["incomplete_count"] == 0
    subprocess.run(["git", "merge-base", "--is-ancestor", UPSTREAM, head], check=True)
    before = remote_head("main")
    assert before == UPSTREAM, "Main advanced; preserve the checked artifact and reconcile."
    write("publication_attempt.json", {"status": "ABOUT_TO_PUSH", "head": head,
                                      "expected_main": UPSTREAM, "force": False})
    subprocess.run(["git", "push", "origin", "HEAD:refs/heads/main"], check=True)
    write("publication_receipt.json", {"status": "PUSH_SUCCEEDED_READBACK_PENDING",
                                      "commit": head, "expected_previous": before, "force": False,
                                      "report_sha256": hashlib.sha256(p.read_bytes()).hexdigest()})
    after = remote_head("main")
    result = {"status": "PUSH_SUCCEEDED_READBACK_MATCH" if after == head else "PUSH_SUCCEEDED_READBACK_ADVANCED",
              "commit": head, "readback": after, "expected_previous": before, "force": False,
              "report_sha256": hashlib.sha256(p.read_bytes()).hexdigest(), "P196_resolved": False}
    write("publication_receipt.json", result)
    print(json.dumps(result, sort_keys=True))
    assert after == head, "Push succeeded; reconcile the later main before any retry."
else:
    raise ValueError(sys.argv[1])
