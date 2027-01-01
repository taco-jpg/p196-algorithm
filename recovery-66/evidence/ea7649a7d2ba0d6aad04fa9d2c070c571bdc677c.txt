#!/usr/bin/env python3
"""Run the exact twelve finite selector cases under the outer owned controller."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
import stat
import sys
import unittest
from pathlib import Path

FILES = {"select_all_eligible_format_rows.py":{"bytes":10816,"sha256":"01d7bea5ef6c930dd1f3fc60f6ce0d0ca47bfad0fa8ce3b2aef530fdc2d7e6f4","git_blob":"c444421d6ea89ea6f463220cf8509814972e139f"},"test_all_eligible_format_rows.py":{"bytes":13036,"sha256":"93a3f64f2b7b7470724b3c4107d658f59708bbb8d89ecaf7076525c5c404b3ff","git_blob":"b67506381fc0c6c724b7ea56e37203ecbcccf69c"},"public_manifest_rebind_core.py":{"bytes":58251,"sha256":"6e384d20c4945a34c5ee9f23ac27fca18ab183de919cd44df55c4a0d8ab263ed","git_blob":"2952bc321b5785c087de1dc670eee30b10670e32"},"maintenance_preservation_map.py":{"bytes":8473,"sha256":"7d6a0f1240ab0be21964a226bbe1824615708d9bdfab77cd19f1db70a530b9da","git_blob":"057a7f2af7706d6976e18b1e8ed83caa102fb576"},"maintenance_preservation_edits.py":{"bytes":9662,"sha256":"e1a118013e376e125211ba67c8e03902dcce1e34ac471bab3b17b4ecd503c139","git_blob":"8e70af9ab584a690c4db7f83d793d59d25fde22c"}}
METHODS = ["test01_all_rows_in_exact_physical_order_remain_unselected","test02_changed_complete_inspection_without_receipt_pin_refuses","test03_changed_complete_plan_without_receipt_pin_refuses","test04_wrong_target_or_current_scope_refuses","test05_wrong_raw_map_or_semantic_identity_refuses","test06_duplicate_json_keys_and_malformed_exact_rows_refuse","test07_duplicate_or_reordered_physical_rows_refuse","test08_failed_or_mutating_inspection_cannot_supply_selectors","test09_empty_eligible_domain_refuses_without_invented_rows","test10_inexact_counts_hashes_or_savings_refuse","test11_real_file_reads_new_outputs_and_symlink_overwrite_refusals","test12_over_cap_projection_stays_reported_without_authority"]
MAX_FILE = 100663296


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii")
                                     + b"\0" + raw).hexdigest()}


def read(path, expected):
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(descriptor)
        if (not stat.S_ISREG(before.st_mode) or before.st_nlink != 1
                or before.st_size != expected["bytes"] or before.st_size > MAX_FILE):
            raise ValueError("EXACT_SELECTOR_CASE_INPUT")
        with os.fdopen(descriptor, "rb", closefd=False) as stream:
            raw = stream.read(before.st_size + 1)
        after = os.fstat(descriptor)
        if ((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
                != (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns)
                or identity(raw) != expected):
            raise ValueError("COMPLETE_UNCHANGED_SELECTOR_CASE_INPUT")
        return raw
    finally:
        os.close(descriptor)


class Recorded(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.started = []
        self.passed = []
    def startTest(self, test):
        self.started.append(test._testMethodName)
        super().startTest(test)
    def addSuccess(self, test):
        self.passed.append(test._testMethodName)
        super().addSuccess(test)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    controls = Path(__file__).resolve(strict=True).parent
    before = {name: identity(read(controls / name, pin)) for name, pin in FILES.items()}
    sys.path.insert(0, str(controls))
    spec = importlib.util.spec_from_file_location(
        "all_eligible_format_owned_cases", controls / "test_all_eligible_format_rows.py")
    if spec is None or spec.loader is None:
        raise ValueError("EXACT_SELECTOR_CASE_MODULE")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    names = unittest.defaultTestLoader.getTestCaseNames(module.AllEligibleSelectorTests)
    if names != METHODS or len(names) != 12:
        raise ValueError("EXACT_TWELVE_METHOD_DOMAIN")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(module.AllEligibleSelectorTests)
    result = unittest.TextTestRunner(verbosity=2, resultclass=Recorded).run(suite)
    after = {name: identity(read(controls / name, pin)) for name, pin in FILES.items()}
    good = (result.wasSuccessful() and type(result.testsRun) is int and result.testsRun == 12
            and result.started == names and result.passed == names
            and not result.skipped and not result.expectedFailures
            and not result.unexpectedSuccesses and before == after == FILES)
    report = {"schema": "p196.all-eligible-row-format-cases.v1",
              "status": "PASS" if good else "FAILED", "testsRun": result.testsRun,
              "case_names": names, "started": result.started, "passed": result.passed,
              "failures": [[str(test), trace] for test, trace in result.failures],
              "errors": [[str(test), trace] for test, trace in result.errors],
              "skipped": [[str(test), reason] for test, reason in result.skipped],
              "expectedFailures": [[str(test), trace] for test, trace in result.expectedFailures],
              "unexpectedSuccesses": [str(test) for test in result.unexpectedSuccesses],
              "source_files_before": before, "source_files_after": after,
              "actual_row_selection": None, "native_acceptance": False,
              "production_activation": None}
    raw = (json.dumps(report, ensure_ascii=False, sort_keys=True,
                      indent=2, allow_nan=False) + "\n").encode("utf-8")
    if len(raw) > MAX_FILE or args.out.is_symlink() or args.out.exists():
        raise ValueError("NEW_BOUNDED_SELECTOR_CASE_OUTPUT")
    out = args.out.parent.resolve(strict=True) / args.out.name
    out.mkdir(mode=0o700, exist_ok=False)
    destination = out / "cases.json"
    with destination.open("xb") as stream:
        stream.write(raw)
    if read(destination, identity(raw)) != raw:
        raise ValueError("WHOLE_SELECTOR_CASE_REPORT_READBACK")
    print(json.dumps({"status": report["status"], "cases": identity(raw),
                      "testsRun": result.testsRun, "native_acceptance": False},
                     sort_keys=True), flush=True)
    return 0 if good else 1


if __name__ == "__main__":
    raise SystemExit(main())
