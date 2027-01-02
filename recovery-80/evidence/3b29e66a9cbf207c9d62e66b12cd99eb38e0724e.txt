#!/usr/bin/env python3
"""Execute exact finite cases on an authenticated external candidate stage."""
from __future__ import annotations
import argparse, hashlib, importlib, json, os, resource, stat, sys, time, unittest
from pathlib import Path

def need(ok, message):
    if not ok:
        raise ValueError(message)

def pin(raw):
    sha = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0")
    sha.update(raw)
    return {"bytes": len(raw), "git_blob": sha.hexdigest(),
            "sha256": hashlib.sha256(raw).hexdigest()}

def checked(root, name, expected):
    need(type(name) is str and name and not name.startswith("/")
         and all(part not in ("", ".", "..") for part in name.split("/")), "Safe staged path")
    path = root
    for part in name.split("/"):
        path = path / part
        need(not path.is_symlink(), "No staged symlink")
    need(path.is_file() and stat.S_ISREG(path.stat().st_mode), "Regular staged source")
    need(path.stat().st_size <= 100663296, "Unchanged staged object bound")
    raw = path.read_bytes()
    need(pin(raw) == expected, "Complete staged source pin: " + name)
    return raw

def flatten(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from flatten(item)
        else:
            yield item

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--mode", choices=("legacy158", "encoding50"), required=True)
    args = parser.parse_args()
    stage = args.stage.resolve(strict=True)
    output = args.out.absolute()
    need(not output.exists() and not output.is_relative_to(stage), "Fresh external case report")
    specification = json.loads((stage / "candidate-stage.json").read_bytes())
    need(specification["schema"] == "p196.manifest-record-encoding.stage.v1"
         and specification["production_selection"] is None, "Explicit source-only stage")
    before = {name: pin(checked(stage, name, expected))
              for name, expected in specification["files"].items()}
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(stage))
    if args.mode == "legacy158":
        modules = [importlib.import_module("test_public_manifest_rebinding"),
                   importlib.import_module("test_optional_row_formatting")]
        profile = json.loads(checked(stage, "row_format_case_profile.json",
                                     before["row_format_case_profile.json"]))
        expected = profile["legacy_case_domain"] + profile["new_case_domain"]
        need(expected == profile["case_domain"]
             and profile["counts"] == {"legacy": 138, "new": 20, "total": 158},
             "All literal predecessor case identities")
        discovered = sum((sorted(test.id() for test in flatten(
            unittest.defaultTestLoader.loadTestsFromModule(module))) for module in modules), [])
    else:
        module = importlib.import_module("test_manifest_record_encoding")
        expected = specification["encoding_case_domain"]
        need(len(expected) == 50 and len(set(expected)) == 50, "Exact separate fifty-case domain")
        discovered = sorted(test.id() for test in flatten(
            unittest.defaultTestLoader.loadTestsFromModule(module)))
    need(discovered == expected, "Unfiltered exact case discovery")
    class Recorded(unittest.TextTestResult):
        def __init__(self, *a, **k):
            super().__init__(*a, **k)
            self.started, self.passed = [], []
        def startTest(self, test):
            self.started.append(test.id())
            super().startTest(test)
        def addSuccess(self, test):
            self.passed.append(test.id())
            super().addSuccess(test)
    suite = unittest.defaultTestLoader.loadTestsFromNames(expected)
    need([test.id() for test in flatten(suite)] == expected, "Exact actual test instances")
    started = time.monotonic()
    result = unittest.TextTestRunner(verbosity=2, resultclass=Recorded).run(suite)
    after = {name: pin(checked(stage, name, expected_pin))
             for name, expected_pin in specification["files"].items()}
    good = (result.wasSuccessful() and type(result.testsRun) is int
            and result.testsRun == len(expected) and result.started == expected == result.passed
            and not result.skipped and not result.expectedFailures
            and not result.unexpectedSuccesses and before == after)
    report = {"schema": "p196.manifest-record-encoding.actual-cases.v1",
              "status": "PASS" if good else "FAILED", "mode": args.mode,
              "expected": expected, "started": result.started, "passed": result.passed,
              "testsRun": result.testsRun,
              "failures": [[x.id(), detail] for x, detail in result.failures],
              "errors": [[x.id(), detail] for x, detail in result.errors],
              "skipped": [[x.id(), reason] for x, reason in result.skipped],
              "expectedFailures": [[x.id(), detail] for x, detail in result.expectedFailures],
              "unexpectedSuccesses": [x.id() for x in result.unexpectedSuccesses],
              "source_before": before, "source_after": after,
              "elapsed_seconds": time.monotonic() - started,
              "max_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
              "current_physical_source_executed": False, "production_encoding_selection": None,
              "full39_acceptance": False, "native_acceptance": False,
              "original_endpoint_requests": 0, "ref_updates": 0}
    raw = (json.dumps(report, sort_keys=True, ensure_ascii=False, indent=2,
                      allow_nan=False) + "\n").encode()
    need(len(raw) <= 100663296, "Unchanged complete case report bound")
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("xb") as stream:
        need(stream.write(raw) == len(raw), "Complete case report")
        stream.flush()
        os.fsync(stream.fileno())
    need(output.read_bytes() == raw, "Whole actual case report readback")
    print(json.dumps({"status": report["status"], "testsRun": result.testsRun,
                      "report": pin(raw), "native_acceptance": False}, sort_keys=True), flush=True)
    return 0 if good else 1

if __name__ == "__main__":
    raise SystemExit(main())
