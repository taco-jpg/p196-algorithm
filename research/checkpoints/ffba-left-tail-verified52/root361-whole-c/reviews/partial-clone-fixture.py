#!/usr/bin/env python3
"""Isolated local-file Git fixture; never opens a project repository or network."""
import hashlib
import json
import os
import pathlib
import subprocess
import tempfile
import time

BASE = pathlib.Path(__file__).resolve().parent
ROOT = pathlib.Path(tempfile.mkdtemp(prefix="isolated-", dir=BASE))
ENV = {
    "PATH": os.environ["PATH"], "LC_ALL": "C",
    "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null",
    "GIT_ALLOW_PROTOCOL": "file", "GIT_TERMINAL_PROMPT": "0",
    "GIT_AUTHOR_NAME": "isolated-fixture", "GIT_AUTHOR_EMAIL": "fixture@example.invalid",
    "GIT_COMMITTER_NAME": "isolated-fixture", "GIT_COMMITTER_EMAIL": "fixture@example.invalid",
    "GIT_AUTHOR_DATE": "2026-01-01T00:00:00Z", "GIT_COMMITTER_DATE": "2026-01-01T00:00:00Z",
}
CALLS = []

def ident(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def git(repo, args, data=None, index=None, trace=None):
    env = dict(ENV)
    if index is not None:
        env["GIT_INDEX_FILE"] = str(index)
    if trace is not None:
        env["GIT_TRACE2_EVENT"] = str(trace)
    argv = ["git"] + (["--git-dir", str(repo)] if repo is not None else []) + list(args)
    start = time.monotonic()
    p = subprocess.run(argv, input=data, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       env=env, cwd=ROOT, timeout=20)
    CALLS.append({"argv": argv, "exit_code": p.returncode,
                  "elapsed_seconds": time.monotonic() - start,
                  "stdout": p.stdout.decode(errors="replace"),
                  "stderr": p.stderr.decode(errors="replace")})
    if p.returncode:
        raise RuntimeError(CALLS[-1])
    return p.stdout

def blob(repo, data):
    oid = git(repo, ["hash-object", "-w", "--stdin"], data).decode().strip()
    assert oid == ident(data)["git_blob"]
    assert git(repo, ["cat-file", "blob", oid]) == data
    return oid

def tree(repo, entries):
    text = "".join(f"{mode} {kind} {oid}\t{name}\n" for mode, kind, oid, name in entries)
    return git(repo, ["mktree"], text.encode()).decode().strip()

def local_objects(repo):
    text = git(repo, ["cat-file", "--batch-all-objects", "--batch-check=%(objectname) %(objecttype)"]).decode()
    return dict(line.split() for line in text.splitlines())

def leaves(repo, oid):
    data = git(repo, ["ls-tree", "-r", "-z", oid])
    out = {}
    for row in data.split(b"\0"):
        if row:
            header, path = row.split(b"\t", 1)
            mode, kind, obj = header.decode().split()
            out[path.decode()] = {"mode": mode, "type": kind, "oid": obj}
    return out

source = ROOT / "source.git"
git(None, ["init", "--bare", str(source)])
git(source, ["config", "uploadpack.allowFilter", "true"])
stable = blob(source, b"inherited executable bytes\n")
link = blob(source, b"stable")
old = blob(source, b"old owned state\n")
outside = tree(source, [("120000", "blob", link, "link"), ("100755", "blob", stable, "stable")])
owned = tree(source, [("100644", "blob", old, "state.json")])
base_tree = tree(source, [("040000", "tree", outside, "outside"), ("040000", "tree", owned, "owned")])
head = git(source, ["commit-tree", base_tree], b"isolated base\n").decode().strip()
git(source, ["update-ref", "refs/heads/fixture", head])
expected_base = leaves(source, head)
report = {"schema": "FFBA_LOCAL_PARTIAL_CLONE_WRITE_TREE_FIXTURE_V1",
          "git_version": git(None, ["--version"]).decode().strip(),
          "local_fixture_root": str(ROOT), "network_protocols_allowed": ["file"],
          "project_repository_access": False, "lean_invocations": 0, "cases": []}

for label, missing_ok in [("ordinary", False), ("checked_missing_ok", True)]:
    client = ROOT / (label + ".git")
    git(None, ["init", "--bare", str(client)])
    git(client, ["fetch", "--no-tags", "--filter=blob:none", "--depth", "1", source.as_uri(), head])
    before = local_objects(client)
    assert stable not in before and link not in before and old not in before
    parent_map = leaves(client, head)
    assert parent_map == expected_base
    index = ROOT / (label + ".index")
    git(client, ["read-tree", head + "^{tree}"], index=index)
    expected = dict(parent_map)
    changes = {"owned/state.json": b"new owned state\n", "owned/new.json": b"new leaf\n"}
    new_oids = []
    for path, data in changes.items():
        oid = blob(client, data)
        new_oids.append(oid)
        git(client, ["update-index", "--add", "--cacheinfo", "100644", oid, path], index=index)
        expected[path] = {"mode": "100644", "type": "blob", "oid": oid}
    trace = ROOT / (label + ".trace.jsonl")
    args = ["write-tree"] + (["--missing-ok"] if missing_ok else [])
    result_tree = git(client, args, index=index, trace=trace).decode().strip()
    actual = leaves(client, result_tree)
    assert actual == expected
    after = local_objects(client)
    for oid in new_oids:
        assert after.get(oid) == "blob"
    events = [json.loads(line) for line in trace.read_text().splitlines()]
    children = [e.get("argv") for e in events if e.get("event") == "child_start"]
    inherited_present = {"stable": stable in after, "symlink": link in after}
    if missing_ok:
        assert not any(inherited_present.values())
        assert not children
    else:
        assert all(inherited_present.values())
        assert any("fetch" in argv for argv in children)
    report["cases"].append({"case": label, "result_tree": result_tree,
        "full_leaf_map_exact": True, "parent_map": parent_map, "expected_map": expected,
        "result_map": actual, "inherited_present_before": False,
        "inherited_present_after": inherited_present, "new_blobs_verified": new_oids,
        "write_tree_child_commands": children, "trace_identity": ident(trace.read_bytes())})

assert report["cases"][0]["result_tree"] == report["cases"][1]["result_tree"]
report["identical_tree_with_and_without_hydration"] = True
report["calls"] = CALLS
report["source_identity"] = ident(pathlib.Path(__file__).read_bytes())
payload = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
output = BASE / "partial_clone_fixture_result.json"
with output.open("xb") as f:
    f.write(payload)
print(json.dumps({"report": str(output), "identity": ident(payload),
                  "case_count": len(report["cases"]), "tree_equal": True}))
