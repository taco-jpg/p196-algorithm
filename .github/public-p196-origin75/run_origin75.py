"""Run twelve exact75 profile cases outside the selected repository."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import sys
import unittest

EXPECTED_MAP_PIN = {"bytes":7183,"sha256":"4b2810917d2da822b4a5f9bf44f8559eec4709060643a697d744ea421fed09fd","git_blob":"f0009638894a09d83dfd7f2d54292dc867749edf"}
EXPECTED_IDS = ["test_public_manifest_origin75.Exact75OriginTests.test01_exact75_real_derivation_frozen_reader_and_whole_inverse","test_public_manifest_origin75.Exact75OriginTests.test02_only_the_complete75_domain_is_admitted","test_public_manifest_origin75.Exact75OriginTests.test03_profile_field_types_counts_and_whole_identity_are_strict","test_public_manifest_origin75.Exact75OriginTests.test04_values_and_list_order_bind_while_dictionary_order_is_invariant","test_public_manifest_origin75.Exact75OriginTests.test05_new21_cannot_take_existing_baseline_or_addition_owners","test_public_manifest_origin75.Exact75OriginTests.test06_typed_current_payload_and_complete_bytes_remain_required","test_public_manifest_origin75.Exact75OriginTests.test07_duplicate_or_previously_owned_original_contexts_refuse","test_public_manifest_origin75.Exact75OriginTests.test08_no_authority_promotion_or_malformed_original_role_is_accepted","test_public_manifest_origin75.Exact75OriginTests.test09_all_old_profile_outputs_match_the_literal_formatter_predecessor","test_public_manifest_origin75.Exact75OriginTests.test10_the_unchanged96MiB_cap_and_complete_inverse_still_apply","test_public_manifest_origin75.Exact75OriginTests.test11_exact75_composes_with_reviewed_unchanged_row_formatting","test_public_manifest_origin75.Exact75OriginTests.test12_exact_proposal_coverage_keeps54_and_excludes_all_selection_dependencies"]
MAX_INPUT = 1048576
MAX_REPORT = 4194304

def need(ok, code):
    if not ok:
        raise ValueError(code)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode("utf-8")

def read_exact(root, relative, expected, maximum=MAX_INPUT):
    parts = Path(relative).parts
    need(parts and not Path(relative).is_absolute()
         and all(part not in ("", ".", "..") for part in parts), "SAFE_SELECTED_PATH")
    current = root
    need(stat.S_ISDIR(current.lstat().st_mode), "REGULAR_SELECTED_ROOT")
    for part in parts[:-1]:
        current = current / part
        need(stat.S_ISDIR(current.lstat().st_mode), "REGULAR_SELECTED_PARENT")
    path = root / relative
    before = path.lstat()
    need(type(expected["bytes"]) is int and 0 <= expected["bytes"] <= maximum
         and stat.S_ISREG(before.st_mode) and before.st_size == expected["bytes"],
         "EXACT_REGULAR_INPUT_SIZE:" + relative)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        opened = os.fstat(stream.fileno())
        need((opened.st_dev, opened.st_ino, opened.st_mode, opened.st_size)
             == (before.st_dev, before.st_ino, before.st_mode, before.st_size), "OPENED_INPUT_IDENTITY")
        raw = stream.read(expected["bytes"] + 1)
        after = os.fstat(stream.fileno())
    closed = path.lstat()
    stable = lambda value: (value.st_dev, value.st_ino, value.st_mode, value.st_size,
                            value.st_mtime_ns, value.st_ctime_ns)
    need(stable(before) == stable(opened) == stable(after) == stable(closed),
         "STABLE_COMPLETE_SELECTED_INPUT")
    need(pin(raw) == expected, "EXACT_SELECTED_INPUT_IDENTITY:" + relative)
    return raw

def write_report(path, value):
    raw = encoded(value)
    need(len(raw) <= MAX_REPORT, "BOUNDED_COMPLETE_CASE_REPORT")
    with path.open("xb") as stream:
        need(stream.write(raw) == len(raw), "COMPLETE_CASE_REPORT_WRITE")
        stream.flush()
        os.fsync(stream.fileno())
    read_exact(path.parent, path.name, pin(raw), MAX_REPORT)
    return pin(raw)

def module_at(name, path):
    need(name not in sys.modules, "NEW_OWNED_MODULE_NAME")
    spec = importlib.util.spec_from_file_location(name, path)
    need(spec is not None and spec.loader is not None, "EXACT_MODULE_LOADER")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module

def invoke_main(module, arguments):
    prior = sys.argv
    try:
        sys.argv = [str(module.__file__)] + arguments
        status = module.main()
        need(type(status) is int and status == 0, "LITERAL_FIXTURE_CONTROL_SUCCESS")
    finally:
        sys.argv = prior

def flatten(suite):
    for item in suite:
        if isinstance(item, unittest.TestSuite):
            yield from flatten(item)
        else:
            yield item

class RecordedResult(unittest.TextTestResult):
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

need(len(sys.argv) == 3, "EXACT_ORIGIN75_ARGUMENTS")
output = Path(sys.argv[1]).resolve(strict=True)
controls = Path(sys.argv[2]).resolve(strict=True)
repo = Path.cwd().resolve(strict=True)
need(output.is_dir() and not output.is_relative_to(repo)
     and controls.name in ("public-p196-maintenance", "public-p196-format-inspection")
     and controls.parent.name == ".github",
     "EXTERNAL_EVIDENCE_AND_FIXED_CONTROLS")
fixture_controls = controls.parent / "public-p196-origin75"
map_raw = read_exact(fixture_controls, "test-map.json", EXPECTED_MAP_PIN)
selected = json.loads(map_raw)
need(selected["schema"] == "p196.exact75-origin.test-map.v1"
     and type(selected["file_count"]) is int and selected["file_count"] == 18
     and len(selected["files"]) == 18
     and type(selected["total_bytes"]) is int and selected["total_bytes"] == 642843
     and type(selected["expected_cases"]) is int and selected["expected_cases"] == 12
     and type(selected["literal_predecessor_cases"]) is int
     and selected["literal_predecessor_cases"] == 0
     and type(selected["new_cases"]) is int and selected["new_cases"] == 12
     and sorted(selected["exact_case_methods"]) == sorted(name.rsplit(".", 1)[1] for name in EXPECTED_IDS),
     "EXACT_LITERAL_18_FILE_12_METHOD_SELECTION")
expected_inputs = {row["path"]: row["identity"] for row in selected["files"]}
need(len(expected_inputs) == 18
     and sum(identity["bytes"] for identity in expected_inputs.values()) == 642843,
     "EXACT_UNIQUE_ORIGIN75_INPUTS")

def inputs(root):
    result = {}
    for row in selected["files"]:
        need(row["mode"] == "100644", "EXACT_FIXTURE_MODE")
        result[row["path"]] = pin(read_exact(root, row["path"], row["identity"]))
    need(result == expected_inputs, "ALL_EIGHTEEN_WHOLE_ORIGIN75_INPUTS")
    return result

before = inputs(fixture_controls)
stage = output / "origin75-literal-fixtures"
stage.mkdir(mode=0o700)
need(stage.is_dir() and not stage.is_relative_to(repo), "FRESH_EXTERNAL_FIXTURE_DIRECTORY")
for row in selected["files"]:
    raw = read_exact(fixture_controls, row["path"], row["identity"])
    destination = stage / row["path"]
    destination.parent.mkdir(parents=True, exist_ok=True)
    with destination.open("xb") as stream:
        need(stream.write(raw) == len(raw), "COMPLETE_LITERAL_FIXTURE_WRITE")
        stream.flush()
        os.fsync(stream.fileno())
    read_exact(stage, row["path"], row["identity"])
staged_before = inputs(stage)
sys.dont_write_bytecode = True
os.chdir(stage)
sys.path[:0] = [str(stage), str(stage / "tools")]
try:
    module = module_at("test_public_manifest_origin75",
                       stage / "test_public_manifest_origin75.py")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(module.Exact75OriginTests)
    actual_ids = [test.id() for test in flatten(suite)]
    need(actual_ids == EXPECTED_IDS and suite.countTestCases() == 12,
         "EXACT_NAMED_12_TEST_DOMAIN")
    result = unittest.TextTestRunner(verbosity=2, resultclass=RecordedResult).run(suite)
finally:
    os.chdir(repo)
counts = {"errors": len(result.errors), "failures": len(result.failures),
          "skipped": len(result.skipped), "expected_failures": len(result.expectedFailures),
          "unexpected_successes": len(result.unexpectedSuccesses)}
after = inputs(fixture_controls)
staged_after = inputs(stage)
need(read_exact(fixture_controls, "test-map.json", EXPECTED_MAP_PIN) == map_raw,
     "UNCHANGED_WHOLE_ORIGIN75_MAP")
complete = (result.wasSuccessful() and result.testsRun == 12
            and result.started_ids == EXPECTED_IDS and result.passed_ids == EXPECTED_IDS
            and not any(counts.values())
            and before == after == staged_before == staged_after == expected_inputs)
details = {
    "failures": [{"case": str(test), "detail": detail} for test, detail in result.failures],
    "errors": [{"case": str(test), "detail": detail} for test, detail in result.errors],
    "skipped": [{"case": str(test), "reason": reason} for test, reason in result.skipped],
    "expected_failures": [{"case": str(test), "detail": detail}
                          for test, detail in result.expectedFailures],
    "unexpected_successes": [str(test) for test in result.unexpectedSuccesses]}
report = {"schema": "p196.exact75-origin.actual12.v1",
          "status": "PASS" if complete else "FAILED", "testsRun": result.testsRun,
          "expected_ids": EXPECTED_IDS, "started_ids": result.started_ids,
          "passed_ids": result.passed_ids, **counts, "details": details,
          "test_map": EXPECTED_MAP_PIN, "complete_input_count": 18,
          "inputs_before": before, "inputs_after": after,
          "staged_inputs_before": staged_before, "staged_inputs_after": staged_after,
          "literal_predecessor_cases": 0, "new_cases": 12,
          "current_origin_selection": None, "native_execution": None,
          "scope": "Owned offline fixtures; no physical map composition or origin admission."}
receipt = write_report(output / "origin75-12.json", report)
print("P196_ORIGIN75_12_RESULT " + json.dumps(
    {"status": report["status"], "testsRun": result.testsRun,
     "receipt": receipt, "literal_predecessor_cases": 0, "new_cases": 12,
     "complete_input_count": 18, **counts},
    sort_keys=True, separators=(",", ":"), allow_nan=False), flush=True)
raise SystemExit(0 if complete else 1)
