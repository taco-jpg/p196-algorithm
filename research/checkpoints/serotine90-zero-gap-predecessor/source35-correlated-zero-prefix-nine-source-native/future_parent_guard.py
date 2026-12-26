#!/usr/bin/env python3
"""Inactive next9 parent binding and pure raw-evidence comparison primitives.

This module never grants a live admission token. The archive reader must first
authenticate the complete future carrier and binding. NULL optional projections
mean that the value must be derived from authenticated raw bytes; they never mean
an empty ledger, zero acquisitions or an accepted product.
"""
import hashlib
import importlib.util
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
INPUTS_BLOB = "8c6d600ce30f54608c1a2b3af48bc13d39bec432"
SPEC_BLOB = "fdaef52c8af271f0ea51bc875c224e7d86dfef47"
_path = _PACKET / "input_primitives.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode("ascii") + b"\0" + _raw).hexdigest() == INPUTS_BLOB
_loader = importlib.util.spec_from_file_location("next9_future_parent_primitives", _path)
assert _loader is not None and _loader.loader is not None
c = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(c)
t, require = c.t, c.require
record, parse_json = c.record, c.parse_json
SPEC_RAW = c.regular_bytes(_PACKET, "future-parent.json")
require(c.git_blob(SPEC_RAW) == SPEC_BLOB, "Exact future-parent source contract changed")
SPEC = parse_json(SPEC_RAW, "Inactive next9 future parent specification")
BYTE_KEYS = {"bytes", "sha256", "computed_git_blob"}
FINGERPRINT_KEYS = {"bytes", "sha256", "device", "inode", "size", "mtime_ns", "ctime_ns"}


def require_byte_record(value, label):
    require(isinstance(value, dict) and set(value) == BYTE_KEYS
            and type(value["bytes"]) is int and value["bytes"] >= 0
            and isinstance(value["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
            and isinstance(value["computed_git_blob"], str)
            and re.fullmatch(r"[0-9a-f]{40}", value["computed_git_blob"]),
            label + ": malformed exact byte record")
    return value


def require_bound_parent():
    """Must run before any future provider request or archive opening."""
    require(SPEC["schema"] == "p196-next9-future-successful-recovery-parent-unbound-v1"
            and SPEC["status"] == "BOUND_SUCCESSFUL_RECOVERY_PARENT"
            and SPEC["repository"] == "taco-jpg/p196-algorithm",
            "Future successful recovery parent is unbound")
    p = SPEC["parent"]
    require(isinstance(p, dict) and p["conclusion"] == "success",
            "A successful actual parent conclusion is required")
    for name in ("source_commit", "base_commit", "tree"):
        require(isinstance(p[name], str) and re.fullmatch(r"[0-9a-f]{40}", p[name]),
                "Missing actual parent " + name)
    for name in ("run_id", "job_id"):
        require(type(p[name]) is int and p[name] > 0, "Missing actual parent " + name)
    require(type(p["attempt"]) is int and p["attempt"] == 1,
            "Only the actual attempt1 carrier may be selected")
    require_byte_record(p["binding"], "Actual parent binding")
    require(type(p["payload_files"]) is int and p["payload_files"] > 0
            and type(p["zip_files"]) is int and p["zip_files"] == p["payload_files"] + 1
            and p["missing"] == p["custody_errors"] == [],
            "Complete actual parent member/custody facts are missing")
    artifact = p["artifact"]
    require(isinstance(artifact, dict)
            and set(artifact) == {"id", "name", "bytes", "sha256", "api_url", "archive_download_url"}
            and type(artifact["id"]) is int and artifact["id"] > 0
            and isinstance(artifact["name"], str) and artifact["name"] != ""
            and type(artifact["bytes"]) is int and artifact["bytes"] > 0
            and isinstance(artifact["sha256"], str)
            and re.fullmatch(r"[0-9a-f]{64}", artifact["sha256"]),
            "Exact actual future artifact metadata is missing")
    api = "https://api.github.com/repos/" + SPEC["repository"] + "/actions/artifacts/" + str(artifact["id"])
    require(artifact["api_url"] == api and artifact["archive_download_url"] == api + "/zip",
            "Future artifact endpoint differs from the exact repository/id")
    for name in ("provider_metadata", "root_acceptance", "independent_acceptance"):
        require(isinstance(p[name], str) and re.fullmatch(r"[0-9a-f]{40}", p[name]),
                "Missing actual source/acceptance record: " + name)
    for role, row in SPEC["raw_members"].items():
        require(isinstance(row, dict) and set(row) == {"member", "record"},
                "Wrong raw member declaration: " + role)
        c._relative(row["member"])
        if row["record"] is not None:
            require_byte_record(row["record"], "Known raw " + role)
    require(len(SPEC["raw_members"]) == 20
            and SPEC["raw_members"]["ledger"]["member"] == t.LEDGER,
            "Exact raw parent routes changed")
    return p


def require_role_keys(value, role):
    require(isinstance(value, dict), "Historical " + role + " is not a JSON object")
    shape = SPEC["expected_receipt_shapes"][role]
    if "keys" in shape:
        require(set(value) == set(shape["keys"]),
                "Historical " + role + " complete field set differs")
    require(value["schema"] == shape["schema"]
            and value["status"] == shape["successful_status"],
            "Historical " + role + " success schema/status differs")
    return value


def bound_role_record(binding, role):
    """Resolve the fixed path through an already authenticated whole binding."""
    row = SPEC["raw_members"][role]
    require(row["member"] in binding["files"], "Missing required parent raw role: " + role)
    actual = require_byte_record(binding["files"][row["member"]], "Bound raw " + role)
    if row["record"] is not None:
        require(actual == row["record"], "Known raw parent identity differs: " + role)
    return actual


def read_bound_role(view, binding, role):
    expected = bound_role_record(binding, role)
    raw = c.regular_bytes(view, SPEC["raw_members"][role]["member"], expected["bytes"])
    require(record(raw) == expected, "Authenticated raw parent role changed: " + role)
    return raw


def module_key(products, module):
    stem = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
    digest = hashlib.sha256(t.TOOLCHAIN.encode("utf-8"))
    digest.update(products[stem + ".olean"])
    digest.update(products[stem + ".trace"])
    return digest.hexdigest()


def validate_parent_products(binding, products):
    require(isinstance(products, dict) and set(products) == set(t.EXPECTED_PARENT_PRODUCTS)
            and len(products) == 259 and all(isinstance(raw, bytes) for raw in products.values()),
            "Exactly259 actual parent product byte strings are required")
    rows = {name: record(raw) for name, raw in products.items()}
    require(all(binding["files"].get(name) == pin for name, pin in rows.items()),
            "A parent product differs from the authenticated complete binding")
    keys = {module: module_key(products, module) for module in t.EXPECTED_PARENT_MODULES}
    require(len(keys) == 37 and all(keys.get(m) == key for m, key in t.HISTORICAL_ACCEPTED15_KEYS.items()),
            "A known accepted object differs from its original authority")
    measured = SPEC["measured_parent_authority"]
    if measured["accepted_product_records"] is not None:
        require(rows == measured["accepted_product_records"],
                "The observed parent product record projection differs")
    if measured["accepted_module_keys"] is not None:
        require(keys == measured["accepted_module_keys"],
                "The observed parent SAME-object key projection differs")
    return rows, keys


def validate_parent_ledger(binding, ledger_raw, baseline_raw, keys):
    require(record(ledger_raw) == bound_role_record(binding, "ledger"),
            "The entire genuine current ledger byte identity differs")
    baseline_pin = SPEC["expected_producer"]["original279_pre_first_ledger"]
    require(record(baseline_raw) == baseline_pin, "The historical baseline raw ledger differs")
    ledger = parse_json(ledger_raw, "Entire genuine successful parent ledger")
    baseline = parse_json(baseline_raw, "Entire historical original279 baseline")
    producer_modules = SPEC["expected_producer"]["target_modules"]
    require(isinstance(ledger, dict) and isinstance(baseline, dict)
            and len(producer_modules) == 22
            and not set(baseline) & set(producer_modules),
            "A producer FIRST key existed in its genuine baseline")
    current_keys = {module: keys[module] for module in producer_modules}
    require(ledger == {**baseline, **current_keys},
            "The genuine parent ledger is not its entire baseline plus22 measured FIRST keys")
    require(t.FOUNDATION not in baseline and t.FOUNDATION not in ledger
            and not set(ledger) & set(t.APPLICATION_MODULES)
            and all(ledger.get(module) == key for module, key in keys.items()
                    if module != t.FOUNDATION)
            and all(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key)
                    for key in ledger.values()),
            "A genuine key was lost, fabricated or already belongs to the new9")
    measured = SPEC["measured_parent_authority"]
    if measured["ledger_record"] is not None:
        require(record(ledger_raw) == measured["ledger_record"],
                "Known actual current ledger identity differs")
    if measured["ledger_keys"] is not None:
        require(ledger == measured["ledger_keys"], "Known entire parent ledger differs")
    return ledger, baseline, current_keys


def validate_historical_fingerprints(rows, products, label):
    require(isinstance(rows, dict) and set(rows) == set(products), label + ": wrong product set")
    for name, raw in products.items():
        row = rows[name]
        require(isinstance(row, dict) and set(row) == FINGERPRINT_KEYS
                and row["bytes"] == row["size"] == len(raw)
                and row["sha256"] == hashlib.sha256(raw).hexdigest()
                and all(type(row[key]) is int and row[key] >= 0
                        for key in ("bytes", "device", "inode", "size", "mtime_ns", "ctime_ns")),
                label + ": historical byte/stat record differs")
    return rows


def validate_producer_epochs(intake, after, full, acceptance, products, protected_paths):
    require(len(protected_paths) == len(set(protected_paths)) == 252
            and set(protected_paths) <= set(products),
            "Historical producer protected252 paths differ")
    before_products = {name: products[name] for name in protected_paths}
    before = validate_historical_fingerprints(
        intake["installed_dependency_fingerprints"], before_products, "Producer before252")
    final = validate_historical_fingerprints(
        acceptance["all259_product_fingerprints"], products, "Producer final259")
    require(after["all252_product_fingerprints_before"]
                == after["all252_product_fingerprints_after"] == before
            and {name: final[name] for name in before} == before,
            "A producer protected252 historical byte/stat fingerprint changed")
    require(after["all259_product_fingerprints_after"]
                == full["all259_product_fingerprints_before"]
                == full["all259_product_fingerprints_after"] == final,
            "Producer final259/imported epochs differ")
    measured = SPEC["measured_parent_authority"]["all259_product_fingerprints"]
    if measured is not None:
        require(final == measured, "Observed producer final259 projection differs")
    return before, final


if __name__ == "__main__":
    raise RuntimeError("Unbound data-comparison library; no live parent authority is supplied")
