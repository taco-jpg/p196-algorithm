"""Validate the exact current source and both additive Python unit results."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess

def need(value, message):
    if not value:
        raise ValueError(message)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def plain(path, bound=16777216):
    path = Path(path)
    need(path.is_absolute() and path.resolve(strict=True) == path, "Canonical ordinary path")
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= bound,
         "Bounded ordinary file")
    raw = path.read_bytes()
    after = path.lstat()
    need((before.st_dev, before.st_ino, before.st_mode, before.st_size, before.st_mtime_ns)
         == (after.st_dev, after.st_ino, after.st_mode, after.st_size, after.st_mtime_ns)
         and len(raw) == before.st_size, "Complete unchanged file")
    return raw

def git(repo, *args):
    value = subprocess.run(["git", "-C", str(repo), *args], stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=60, check=False)
    need(value.returncode == 0 and not value.stderr and len(value.stdout) <= 67108864,
         "Complete bounded Git observation")
    return value.stdout

def observe(repo, selected):
    need(git(repo, "rev-parse", "HEAD").decode().strip() == selected["commit"], "Exact commit")
    need(git(repo, "rev-parse", "HEAD^{tree}").decode().strip() == selected["tree"], "Exact tree")
    need(not git(repo, "status", "--porcelain=v1", "-z", "--untracked-files=all"), "Clean source")
    names = git(repo, "ls-files", "-z").split(b"\0")
    need(names[-1] == b"" and len(names) - 1 == selected["files"], "Exact tracked file count")

def main():
    p = argparse.ArgumentParser()
    p.add_argument("mode", choices=["authenticate", "finalize"])
    p.add_argument("--controls", required=True, type=Path)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--evidence", required=True, type=Path)
    a = p.parse_args()
    controls, repo = a.controls.resolve(strict=True), a.repo.resolve(strict=True)
    rootraw = plain(controls / "Root-binding.json")
    need(hashlib.sha256(rootraw).hexdigest() == os.environ["P196_CURRENT_UNIT_ROOT_SHA256"],
         "Exact external Root binding")
    root = json.loads(rootraw)
    need(root["schema"] == "p196.Root.current-unit-gate.v1" and root["issuer"] == "Root"
         and root["native_acceptance"] is None and root["full39_acceptance"] is None
         and root["original_owner_profile"] is None, "Additive unit scope only")
    for name, identity in root["controls"].items():
        need("/" not in name and pin(plain(controls / name)) == identity, "Exact control source")
    for path, identity in root["source_pins"].items():
        need(path.startswith("tools/") and ".." not in path.split("/")
             and pin(plain(repo / path)) == identity, "Exact selected source body")
    observe(repo, root["source"])
    if a.mode == "authenticate":
        need(not a.evidence.exists() and a.evidence.is_absolute(), "New external evidence directory")
        parent = a.evidence.parent.resolve(strict=True)
        need(repo != parent and repo not in parent.parents, "Evidence outside repository")
        a.evidence.mkdir(mode=0o700)
        print("P196_CURRENT_UNIT_AUTHENTICATED " + json.dumps(root["source"], sort_keys=True), flush=True)
        return 0
    evidence = a.evidence.resolve(strict=True)
    fixedraw = plain(evidence / "fixed127.json")
    allraw = plain(evidence / "unfiltered.json")
    fixed, alltests = json.loads(fixedraw), json.loads(allraw)
    need(fixed["schema"] == "p196.fixed127-manifest-tests.v1" and fixed["status"] == "PASS"
         and fixed["methods"] == root["fixed127_methods"]
         and fixed["tests_expected"] == fixed["tests_run"] == 40
         and fixed["expected_ids"] == fixed["started_ids"] == fixed["passed_ids"]
         and len(fixed["expected_ids"]) == 40
         and len(set(fixed["expected_ids"])) == 40
         and fixed["inputs_before"] == fixed["inputs_after"]
         and fixed["post_input_error"] is None, "Complete exact standalone40 result")
    need(alltests["schema"] == "p196.repository.unfiltered-unittest.v1"
         and alltests["status"] == "PASS"
         and alltests["discovery"] == {"start": "tools", "pattern": "test*.py",
                                       "top_level": "tools", "filters": []}
         and alltests["target"] == alltests["after_target"]
         == {k: root["source"][k] for k in ("commit", "tree")}
         and alltests["before_sources"] == alltests["after_sources"]
         and alltests["tests_expected"] == alltests["tests_run"] == root["expected_unfiltered_cases"]
         and alltests["expected_ids"] == alltests["started_ids"] == alltests["passed_ids"]
         and len(alltests["expected_ids"]) == root["expected_unfiltered_cases"]
         and len(set(alltests["expected_ids"])) == root["expected_unfiltered_cases"]
         and not alltests["loader_errors"], "Complete unfiltered result")
    suffix = "tests.test_audit_fixed127_manifests.Fixed127ManifestTests."
    fixed_ids = [x for x in alltests["expected_ids"] if x.startswith(suffix)]
    need(fixed_ids == [suffix + name for name in root["fixed127_methods"]],
         "All40 new cases are included in full discovery")
    for report in (fixed, alltests):
        for name in ("failures", "errors", "skipped", "expected_failures", "unexpected_successes"):
            need(report[name] == [], "No failure, skip, expected failure or unexpected success")
    result = {"schema": "p196.current-unit-gate.result.v1", "status": "PASS",
              "source": root["source"], "standalone_cases": 40,
              "unfiltered_cases": root["expected_unfiltered_cases"],
              "reports": {"fixed127.json": pin(fixedraw), "unfiltered.json": pin(allraw)},
              "source_unchanged": True, "original_Actions_endpoint_requests": 0,
              "native_acceptance": None, "full39_acceptance": None,
              "original_owner_profile": None, "main_publication": False}
    raw = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
    path = evidence / "result.json"
    with path.open("xb") as out:
        out.write(raw)
    need(plain(path) == raw, "Exact result readback")
    print("P196_CURRENT_UNIT_RESULT " + json.dumps(result, sort_keys=True), flush=True)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
