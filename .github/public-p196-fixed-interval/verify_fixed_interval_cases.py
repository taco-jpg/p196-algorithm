"""Validate the complete actual historical-adapter case receipt."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import stat

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def need(value, code):
    if not value:
        raise ValueError(code)

def read_regular(path, maximum):
    info = path.lstat()
    need(stat.S_ISREG(info.st_mode) and 0 <= info.st_size <= maximum, "REGULAR_BOUNDED_FILE")
    raw = path.read_bytes()
    need(len(raw) == info.st_size and len(raw) <= maximum, "COMPLETE_READ")
    return raw

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--result", required=True, type=Path)
    parser.add_argument("--test-source", required=True, type=Path)
    args = parser.parse_args()
    raw = read_regular(args.result, 262144)
    source = read_regular(args.test_source, 131072)
    classes = [node for node in ast.parse(source).body
               if isinstance(node, ast.ClassDef) and node.name == "FixedIntervalManifestTests"]
    need(len(classes) == 1, "OWNED_TEST_CLASS")
    names = sorted(node.name for node in classes[0].body
                   if isinstance(node, ast.FunctionDef) and node.name.startswith("test"))
    need(len(names) == len(set(names)) == 66, "EXACT_66_SOURCE_METHODS")
    report = json.loads(raw)
    need(report["schema"] == "p196.fixed-interval-manifest-tests.v1" and
         report["status"] == "PASS" and type(report["tests_expected"]) is int and
         type(report["tests_run"]) is int and
         report["tests_expected"] == report["tests_run"] == 66, "ACTUAL_66_CASES")
    need(report["methods"] == names and report["failures"] == [] and
         report["errors"] == [] and report["skipped"] == [] and
         report["native_execution"] is False and
         report["external_payload_acquisition"] is False, "COMPLETE_CASE_RESULT")
    print("P196_FIXED_INTERVAL_CASES_RESULT " + json.dumps(
        {"status": "PASS", "result": pin(raw), "source": pin(source),
         "complete_report": report}, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
