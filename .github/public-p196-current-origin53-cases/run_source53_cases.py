#!/usr/bin/env python3
"""Unfiltered isolated source53 fixtures; no native or production authority."""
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


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate stage JSON key")
        result[key] = value
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stage", type=Path, required=True)
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--domain", choices=("native32", "original48", "current52", "measurement20"),
                        required=True)
    args = parser.parse_args()
    stage = args.stage.resolve(strict=True)
    output = args.out.absolute()
    need(not output.exists() and not output.is_symlink()
         and not output.is_relative_to(stage), "Fresh external case report")
    manifest_path = stage / "STAGE.json"
    need(not manifest_path.is_symlink() and manifest_path.stat().st_size <= 100663296,
         "Complete bounded fixture manifest")
    manifest_raw = manifest_path.read_bytes()
    need(hashlib.sha256(manifest_raw).hexdigest() == args.manifest_sha256,
         "Externally authenticated exact fixture manifest")
    specification = json.loads(manifest_raw, object_pairs_hook=unique)
    need(specification["schema"] == "p196.current-origin53.actual-stage.v1"
         and specification["production_selection"] is None,
         "Explicit isolated fixture stage")
    before = {name: pin(checked(stage, name, expected))
              for name, expected in specification["files"].items()}
    domain = specification["domains"][args.domain]
    expected = domain["ids"]
    counts = {"native32":32, "original48":48, "current52":52, "measurement20":20}
    need(domain["count"] == counts[args.domain] and len(expected) == len(set(expected))
         == counts[args.domain] and expected == sorted(expected),
         "Exact complete fixed case domain")
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(stage / "controls"), str(stage / "source100-tools/tools"),
                   str(stage / "origin-derivation")]
    need(not any(key in os.environ for key in
                 ("GITHUB_TOKEN", "GH_TOKEN", "ACTIONS_RUNTIME_TOKEN",
                  "P196_ORIGIN_GIT_READ_TOKEN", "GITHUB_EVENT_PATH")),
         "No actual credentials or producer event in fixture child")
    module = importlib.import_module(domain["module"])
    discovered = sorted(test.id() for test in flatten(
        unittest.defaultTestLoader.loadTestsFromModule(module)))
    need(discovered == expected, "Complete unfiltered discovery without selected-case filtering")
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
    need(manifest_path.read_bytes() == manifest_raw, "Fixture manifest remains literal")
    good = (result.wasSuccessful() and type(result.testsRun) is int
            and result.testsRun == counts[args.domain]
            and result.started == expected == result.passed
            and not result.skipped and not result.expectedFailures
            and not result.unexpectedSuccesses and before == after)
    report = {"schema":"p196.current-origin53.actual-fixture-cases.v1",
              "status":"PASS" if good else "FAILED", "domain":args.domain,
              "expected":expected, "started":result.started, "passed":result.passed,
              "testsRun":result.testsRun,
              "failures":[[x.id(), detail] for x, detail in result.failures],
              "errors":[[x.id(), detail] for x, detail in result.errors],
              "skipped":[[x.id(), reason] for x, reason in result.skipped],
              "expectedFailures":[[x.id(), detail] for x, detail in result.expectedFailures],
              "unexpectedSuccesses":[x.id() for x in result.unexpectedSuccesses],
              "source_before":before, "source_after":after,
              "fixture_manifest":pin(manifest_raw),
              "elapsed_seconds":time.monotonic()-started,
              "max_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
              "literal_native_test_main_executed":False,
              "qualification":"All concrete unittest methods run in an isolated process. Modeled receipt claims are fixture inputs only. The separate native producer must still run its literal main and complete acquisition/offline checks under a genuine new Root.",
              "current_physical_source_executed":False,
              "native_origin_result":None, "current_measurement":None,
              "production_encoding_selection":None, "format_grant":None,
              "full39_acceptance":False, "native_acceptance":False,
              "original_endpoint_requests":0, "ref_updates":0}
    raw = (json.dumps(report, sort_keys=True, ensure_ascii=False, indent=2,
                      allow_nan=False)+"\n").encode()
    need(len(raw) <= 100663296, "Unchanged complete case report bound")
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("xb") as stream:
        need(stream.write(raw) == len(raw), "Complete case report")
        stream.flush()
        os.fsync(stream.fileno())
    need(output.read_bytes() == raw, "Whole actual case report readback")
    print(json.dumps({"status":report["status"],"testsRun":result.testsRun,
                      "report":pin(raw),"native_acceptance":False},sort_keys=True),flush=True)
    return 0 if good else 1

if __name__ == "__main__":
    raise SystemExit(main())
