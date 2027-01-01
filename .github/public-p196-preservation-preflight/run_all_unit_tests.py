#!/usr/bin/env python3
"""Run complete repository unittest discovery with exact source and case accounting."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import unittest

MAX_FILE = 100663296
MAX_REPORT = 16777216

def need(value, message):
    if not value:
        raise ValueError(message)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def plain(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, "canonical source path")
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
         and before.st_size <= MAX_FILE, "bounded ordinary source file")
    raw = path.read_bytes()
    after = path.lstat()
    need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns)
         == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
         and len(raw) == before.st_size, "unchanged complete source")
    return raw

def git(repo, *args):
    result = subprocess.run(["git", *args], cwd=repo, check=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    need(len(result.stdout) <= MAX_REPORT and not result.stderr, "bounded clean Git observation")
    return result.stdout

def source_inventory(repo):
    raw = git(repo, "ls-tree", "-r", "-z", "--full-tree", "HEAD", "--", "tools")
    records = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        prefix, name = record.split(b"\t", 1)
        mode, kind, sha = prefix.decode("ascii").split(" ")
        path = name.decode("utf-8")
        if not path.endswith(".py"):
            continue
        need(path.startswith("tools/") and "\\" not in path
             and all(p not in ("", ".", "..") for p in path.split("/"))
             and path not in records and mode in ("100644", "100755") and kind == "blob",
             "exact regular tracked Python source")
        source = repo / path
        fs_before = source.lstat()
        need(stat.S_ISREG(fs_before.st_mode)
             and bool(fs_before.st_mode & 0o111) == (mode == "100755"),
             "tracked Python executable-mode correspondence")
        identity = pin(plain(source))
        fs_after = source.lstat()
        need((fs_before.st_dev, fs_before.st_ino, fs_before.st_mode, fs_before.st_size,
              fs_before.st_mtime_ns, fs_before.st_ctime_ns)
             == (fs_after.st_dev, fs_after.st_ino, fs_after.st_mode, fs_after.st_size,
                 fs_after.st_mtime_ns, fs_after.st_ctime_ns),
             "unchanged tracked Python identity and mode")
        need(identity["git_blob"] == sha, "working source matches exact Git tree")
        records[path] = identity
    actual = {path.relative_to(repo).as_posix() for path in (repo / "tools").rglob("*.py")}
    need(records and actual == set(records), "complete unfiltered Python file domain")
    return dict(sorted(records.items()))

def cases(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from cases(item)
        else:
            yield item

class AccountingResult(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.started_ids = []
        self.passed_ids = []
    def startTest(self, test):
        self.started_ids.append(test.id())
        super().startTest(test)
    def addSuccess(self, test):
        self.passed_ids.append(test.id())
        super().addSuccess(test)

def failed(rows):
    return [{"case": case.id(), "detail": detail} for case, detail in rows]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--evidence", required=True, type=Path)
    args = parser.parse_args()
    repo = args.repo.resolve(strict=True)
    destination = args.evidence
    parent = destination.parent.resolve(strict=True)
    need(destination.is_absolute() and str(destination) == str(parent / destination.name)
         and not destination.exists() and not destination.is_symlink()
         and repo != parent and repo not in parent.parents, "new external report")
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(repo / "tools")]
    os.chdir(repo)
    before = source_inventory(repo)
    head = git(repo, "rev-parse", "HEAD").decode("ascii").strip()
    tree = git(repo, "rev-parse", "HEAD^{tree}").decode("ascii").strip()
    loader = unittest.TestLoader()
    suite = loader.discover(str(repo / "tools"), pattern="test*.py",
                            top_level_dir=str(repo / "tools"))
    expected_ids = [test.id() for test in cases(suite)]
    need(1 <= len(expected_ids) <= 10000 and len(set(expected_ids)) == len(expected_ids),
         "bounded unique complete discovery")
    result = unittest.TextTestRunner(verbosity=2, resultclass=AccountingResult).run(suite)
    after = source_inventory(repo)
    after_head = git(repo, "rev-parse", "HEAD").decode("ascii").strip()
    after_tree = git(repo, "rev-parse", "HEAD^{tree}").decode("ascii").strip()
    fixed210 = [name for name in expected_ids
                if name.startswith("tests.test_audit_fixed210_manifests.Fixed210ManifestTests.")]
    fixed132 = [name for name in expected_ids
                if name.startswith("tests.test_audit_fixed132_manifests.Fixed132ManifestTests.")]
    complete = (result.wasSuccessful() and not loader.errors and not result.failures
                and not result.errors and not result.skipped and not result.expectedFailures
                and not result.unexpectedSuccesses and expected_ids == result.started_ids
                == result.passed_ids and result.testsRun == len(expected_ids)
                and len(expected_ids) >= 354 and len(fixed210) == 48 and len(fixed132) == 40
                and before == after and head == after_head and tree == after_tree)
    report = {"schema": "p196.repository.unfiltered-unittest.v1",
              "status": "PASS" if complete else "FAIL",
              "discovery": {"start": "tools", "pattern": "test*.py",
                            "top_level": "tools", "filters": []},
              "target": {"commit": head, "tree": tree},
              "after_target": {"commit": after_head, "tree": after_tree},
              "tests_expected": len(expected_ids), "tests_run": result.testsRun,
              "expected_ids": expected_ids, "started_ids": result.started_ids,
              "passed_ids": result.passed_ids, "failures": failed(result.failures),
              "errors": failed(result.errors),
              "skipped": [{"case": test.id(), "reason": reason} for test, reason in result.skipped],
              "expected_failures": failed(result.expectedFailures),
              "unexpected_successes": [test.id() for test in result.unexpectedSuccesses],
              "loader_errors": loader.errors, "fixed210_ids": fixed210, "fixed132_ids": fixed132,
              "before_sources": before, "after_sources": after,
              "native_acceptance": None, "main_publication": False}
    raw = (json.dumps(report, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode("utf-8")
    need(len(raw) <= MAX_REPORT, "complete bounded unit report")
    descriptor = os.open(destination, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(descriptor, "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    need(plain(destination) == raw, "complete report readback")
    print("P196_UNFILTERED_UNITTEST_REPORT " + json.dumps({
        "status": report["status"], "report": pin(raw), "target": report["target"],
        "tests_expected": len(expected_ids), "tests_run": result.testsRun,
        "native_acceptance": None, "main_publication": False}, sort_keys=True))
    return 0 if complete else 1

if __name__ == "__main__":
    raise SystemExit(main())
