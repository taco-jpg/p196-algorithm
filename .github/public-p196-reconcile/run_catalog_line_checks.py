"""Verify the exact catalog-line regression set and unfiltered repository suite."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import unittest


def need(condition, message):
    if not condition:
        raise ValueError(message)


def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def flatten(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from flatten(item)
        else:
            yield item.id()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", required=True)
    parser.add_argument("--config", required=True)
    parser.add_argument("--mode", required=True, choices=("owned", "full"))
    args = parser.parse_args()
    root = Path(args.repo).resolve(strict=True)
    config_path = Path(args.config).resolve(strict=True)
    need(config_path.stat().st_size <= 16384, "configuration size")
    config = json.loads(config_path.read_bytes())
    need(config["schema"] == "p196.catalog-line-regression.v1", "configuration schema")

    def git(*argv):
        return subprocess.run(
            ["git", "-C", str(root), *argv], check=True, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, timeout=30
        ).stdout

    need(git("rev-parse", "HEAD").decode().strip() == config["target"]["commit"], "selected commit")
    need(git("rev-parse", "HEAD^{tree}").decode().strip() == config["target"]["tree"], "selected tree")
    need(git("status", "--porcelain", "--untracked-files=no") == b"", "initial tracked changes")
    before = {}
    for path, pin in config["source_pins"].items():
        target = root / path
        need(not target.is_symlink() and target.is_file(), "ordinary selected source")
        need(target.stat().st_size <= 150000, "source bound")
        raw = target.read_bytes()
        need(identity(raw) == pin, "selected source identity: " + path)
        before[path] = raw

    sys.path.insert(0, str(root / "tools"))
    loader = unittest.TestLoader()
    if args.mode == "owned":
        suite = loader.loadTestsFromName("test_catalog_documentation_language")
    else:
        suite = loader.discover(str(root / "tools"), pattern="test_*.py")
    cases = sorted(flatten(suite))
    need(not loader.errors and len(cases) == len(set(cases)), "test collection")
    expected = config["required_case_ids"]
    need(len(expected) == 21 and len(set(expected)) == 21, "exact21 required identities")
    need(cases == expected if args.mode == "owned" else set(expected).issubset(cases),
         "required catalog cases")
    if args.mode == "full":
        need(len(cases) > len(expected), "unfiltered discovery contains the complete suite")

    result = unittest.TextTestRunner(verbosity=2).run(suite)
    status = git("status", "--porcelain", "--untracked-files=no")
    source_unchanged = all((root / p).read_bytes() == raw for p, raw in before.items())
    passed = (result.wasSuccessful() and result.testsRun == len(cases)
              and not result.skipped and not result.expectedFailures
              and not result.unexpectedSuccesses and status == b"" and source_unchanged)
    summary = {
        "schema": "p196.catalog-line-regression.actual-result.v1",
        "status": "PASS" if passed else "FAIL",
        "mode": args.mode, "target": config["target"],
        "source_pins": config["source_pins"],
        "case_ids": cases, "tests_run": result.testsRun,
        "failures": len(result.failures), "errors": len(result.errors),
        "skips": len(result.skipped),
        "expected_failures": len(result.expectedFailures),
        "unexpected_successes": len(result.unexpectedSuccesses),
        "selected_source_bytes_unchanged": source_unchanged,
        "tracked_changes": status.decode("utf-8", errors="replace"),
        "native_acceptance": None, "ref_writes": 0,
    }
    print("P196_CATALOG_LINE_TEST_RESULT " + json.dumps(summary, sort_keys=True), flush=True)
    return 0 if passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
