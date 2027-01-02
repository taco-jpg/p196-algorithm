#!/usr/bin/env python3
"""Prepare all exact eligible row selectors from one completed local inspection.

This file grants no formatting authority. The unchanged CLI must construct the
complete proposal and retain all original row bytes; Root must review that exact
proposal before any production map derivation or installation.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import os
import stat
from pathlib import Path

MAX_FILE = 100663296
COLLECTIONS = ("moves", "edits", "new_files")
SCHEMA = "p196.all-eligible-row-format-selector.v1"


def need(condition, message):
    if not condition:
        raise ValueError(message)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii")
                                     + b"\0" + raw).hexdigest()}


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":"), allow_nan=False).encode("utf-8")


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       indent=2, allow_nan=False) + "\n").encode("utf-8")


def strict(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    def reject(value):
        raise ValueError("NONFINITE_JSON_CONSTANT:" + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=reject)


def exact_pin(value):
    need(type(value) is dict and set(value) == {"bytes", "git_blob", "sha256"}
         and type(value["bytes"]) is int and 0 <= value["bytes"] <= MAX_FILE
         and type(value["git_blob"]) is str and len(value["git_blob"]) == 40
         and type(value["sha256"]) is str and len(value["sha256"]) == 64
         and all(c in "0123456789abcdef" for c in value["git_blob"] + value["sha256"]),
         "EXACT_COMPLETE_BOUNDED_IDENTITY")
    return value


def exact_target(value):
    need(type(value) is dict and set(value) == {"commit", "tree"}
         and all(type(value[key]) is str and len(value[key]) == 40
                 and all(c in "0123456789abcdef" for c in value[key])
                 for key in ("commit", "tree")), "EXACT_TARGET")


def read(path):
    need(not path.is_symlink(), "NO_SYMLINK_INPUT")
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(descriptor)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
             and 0 <= before.st_size <= MAX_FILE, "BOUNDED_SINGLE_LINK_INPUT")
        with os.fdopen(descriptor, "rb", closefd=False) as stream:
            raw = stream.read(before.st_size + 1)
        after = os.fstat(descriptor)
        need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
             == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns)
             and len(raw) == before.st_size, "COMPLETE_UNCHANGED_INPUT")
        return raw
    finally:
        os.close(descriptor)


def measured_scope_keys(plan, scope):
    """Join the prior validated CLI scope; grant no formatting authority."""
    keys = {"inspected_commit", "target_commit", "current_inventory"}
    if "historical_origin_selection" not in plan["context"]:
        return keys
    selected = plan["context"]["historical_origin_selection"]
    need(type(selected) is dict and set(selected) == {
        "schema", "selection_status", "Root_review", "producer_driver", "producer_tests",
        "helper", "source", "map_before", "inputs"}, "EXACT_MEASURED_SELECTION_FIELDS")
    need(selected["schema"] == "p196.public-map.measured-historical-origin-selection.v1"
         and selected["selection_status"] == "ROOT_SELECTED_NATIVE_MEASURED_HISTORICAL_ORIGINS",
         "SEPARATELY_SELECTED_NATIVE_MEASUREMENT")
    for field in ("Root_review", "producer_driver", "producer_tests", "helper"):
        need(exact_pin(selected[field])["bytes"] > 0, "POSITIVE_SELECTED_SOURCE_IDENTITY")
    need(selected["map_before"] == plan["context"]["map_before"], "LITERAL_SELECTED_MAP_BEFORE")
    source = selected["source"]
    need(type(source) is dict and set(source) == {"commit", "tree", "files"}
         and type(source["files"]) is int and source["files"] == plan["limits"]["tracked_paths"]
         and {key: source[key] for key in ("commit", "tree")} == plan["target"],
         "EXACT_SELECTED_CURRENT_SOURCE")
    inputs = selected["inputs"]
    roles = {"contract", "root_binding", "plan", "journal", "events", "receipt", "table",
             "insertion", "inverse", "request"}
    roles.update("fetch-%03d.%s.log" % (i, stream)
                 for i in range(18) for stream in ("stdout", "stderr"))
    need(type(inputs) is dict and set(inputs) == roles, "EXACT_FORTY_SIX_NATIVE_INPUT_ROLES")
    files = set()
    for row in inputs.values():
        need(type(row) is dict and set(row) == {"file", "identity"}, "EXACT_NATIVE_INPUT_DESCRIPTOR")
        path = row["file"]
        need(type(path) is str and path and not path.startswith("/") and "\\" not in path
             and all(part not in ("", ".", "..", ".git") for part in path.split("/"))
             and all(ord(c) >= 32 and ord(c) != 127 for c in path)
             and path not in files, "UNIQUE_SAFE_NATIVE_INPUT_FILE")
        files.add(path)
        exact_pin(row["identity"])
    expected = {"selection": identity(canonical(selected)), "Root_review": selected["Root_review"],
                "source": source, "table": inputs["table"]["identity"],
                "inserted": inputs["insertion"]["identity"],
                "native_receipt": inputs["receipt"]["identity"],
                "native_inverse": inputs["inverse"]["identity"],
                "native_plan": inputs["plan"]["identity"],
                "native_journal": inputs["journal"]["identity"]}
    observed = scope.get("historical_origins")
    need(type(observed) is dict, "EXACT_MEASURED_SCOPE_OBJECT")
    for field in set(expected) - {"source"}:
        need(exact_pin(observed.get(field))["bytes"] > 0, "POSITIVE_MEASURED_SCOPE_IDENTITY")
    need(observed == expected, "EXACT_COMPLETE_MEASURED_SCOPE_CORRESPONDENCE")
    return keys | {"historical_origins"}


def make_selectors(inspection_raw, cli_raw, plan_raw):
    need(all(type(raw) is bytes and len(raw) <= MAX_FILE
             for raw in (inspection_raw, cli_raw, plan_raw)), "THREE_BOUNDED_WHOLE_INPUTS")
    inspection, cli, plan = (strict(raw) for raw in (inspection_raw, cli_raw, plan_raw))
    need(all(type(value) is dict for value in (inspection, cli, plan)), "THREE_JSON_OBJECTS")
    target = plan["target"]
    exact_target(target)
    source_map = exact_pin(plan["context"]["map_before"])
    need(plan["schema"] == "p196.public-manifest-binding-cli.v1.plan"
         and plan["limits"]["manifest_bytes"] == MAX_FILE
         and type(plan["limits"]["tracked_paths"]) is int
         and plan["limits"]["tracked_paths"] > 0
         and plan["limits"]["evidence_bytes"] == 2147483648,
         "EXACT_PUBLIC_PLAN_AND_UNCHANGED_BYTE_LIMITS")
    need(cli["schema"] == "p196.public-manifest-binding-cli.v1.result"
         and cli["status"] == "PASS" and cli["operation"] == "inspect-format"
         and cli["target"] == target and exact_pin(cli["plan"]) == identity(plan_raw)
         and exact_pin(cli["inspection"]["identity"]) == identity(inspection_raw)
         and exact_pin(cli["entry_manifest"]) == source_map
         and exact_pin(cli["before_manifest"]) == source_map
         and exact_pin(cli["after_manifest"]) == source_map
         and cli["map_written"] is False and cli["candidate_map_emitted"] is False
         and cli["production_derivation_complete"] is False
         and cli["public_validator"] is None and cli["native_acceptance"] is False
         and type(cli["remote_writes"]) is int and cli["remote_writes"] == 0
         and type(cli["private_operations"]) is int and cli["private_operations"] == 0,
         "EXACT_SAME_RUN_UNSELECTED_INSPECTION_RECEIPT")
    scope = inspection["scope"]
    need(type(scope) is dict and set(scope) ==
         measured_scope_keys(plan, scope)
         and scope["inspected_commit"] == plan["inspected"]["commit"]
         and scope["target_commit"] == target["commit"],
         "EXACT_CURRENT_DERIVATION_SCOPE")
    exact_pin(scope["current_inventory"])
    need(inspection["schema"] == "p196.public-map.row-format-inspection.v1"
         and inspection["status"] == "MEASURED_UPSTREAM_DERIVATION_ONLY"
         and inspection["selection_status"] == "UNSELECTED"
         and exact_pin(inspection["source_map"]) == source_map
         and inspection["maximum_manifest_bytes"] == MAX_FILE
         and inspection["map_written"] is False and inspection["candidate_map_emitted"] is False
         and inspection["production_derivation_complete"] is False
         and inspection["public_validator_result"] is None
         and inspection["native_acceptance"] is False,
         "ONLY_COMPLETE_UNSELECTED_INSPECTION")
    exact_pin(inspection["semantic_projection"])
    counts = inspection["original_row_counts"]
    need(type(counts) is dict and set(counts) == set(COLLECTIONS)
         and all(type(n) is int and n >= 0 for n in counts.values()),
         "EXACT_ORIGINAL_ROW_COUNTS")
    rows = inspection["eligible_rows"]
    need(type(rows) is list and rows
         and type(inspection["eligible_count"]) is int
         and inspection["eligible_count"] == len(rows) <= sum(counts.values())
         and exact_pin(inspection["eligible_identity"]) == identity(canonical(rows)),
         "COMPLETE_NONEMPTY_ELIGIBLE_ROW_DOMAIN")
    selectors, seen, last_offset, saving = [], set(), -1, 0
    for row in rows:
        need(type(row) is dict and set(row) ==
             {"collection", "index", "offset", "before", "after", "saving"},
             "EXACT_ELIGIBLE_ROW_FIELDS")
        collection, index, offset = row["collection"], row["index"], row["offset"]
        need(type(collection) is str and collection in COLLECTIONS
             and type(index) is int and 0 <= index < counts[collection]
             and type(offset) is int and offset > last_offset,
             "PHYSICALLY_ORDERED_TYPED_ROW_SELECTOR")
        key = (collection, index)
        need(key not in seen, "UNIQUE_COMPLETE_ROW_SELECTOR")
        before, after = exact_pin(row["before"]), exact_pin(row["after"])
        need(type(row["saving"]) is int and row["saving"] > 0
             and before["bytes"] - after["bytes"] == row["saving"]
             and offset + before["bytes"] <= source_map["bytes"],
             "EXACT_POSITIVE_ROW_BYTE_SAVING")
        seen.add(key)
        last_offset = offset
        saving += row["saving"]
        selectors.append({"collection": collection, "index": index})
    need(type(inspection["eligible_total_saving"]) is int
         and inspection["eligible_total_saving"] == saving
         and type(inspection["unformatted_result_bytes"]) is int
         and inspection["unformatted_result_bytes"] >= saving,
         "EXACT_TOTAL_FORMATTING_MEASUREMENT")
    selector_raw = encoded(selectors)
    need(len(selector_raw) <= MAX_FILE, "BOUNDED_COMPLETE_SELECTOR_OUTPUT")
    receipt = {
        "schema": SCHEMA, "status": "PASS_COMPLETE_UNSELECTED_SELECTOR_REQUEST",
        "target": target, "plan": identity(plan_raw),
        "inspection": identity(inspection_raw), "inspection_result": identity(cli_raw),
        "source_map": source_map, "scope": scope,
        "semantic_projection": inspection["semantic_projection"],
        "eligible_rows": inspection["eligible_identity"],
        "selectors": identity(selector_raw), "row_count": len(selectors),
        "selection_policy": "ALL_MEASURED_ELIGIBLE_UNCHANGED_LEGACY_ROWS_IN_PHYSICAL_ORDER",
        "saving": saving, "projected_result_bytes": inspection["unformatted_result_bytes"] - saving,
        "projected_within_cap": inspection["unformatted_result_bytes"] - saving <= MAX_FILE,
        "maximum_manifest_bytes": MAX_FILE,
        "Root_review": None, "formatting_authority": None, "production_activation": None,
        "candidate_map_emitted": False, "map_written": False, "native_acceptance": False,
        "qualification": "This local selector request is unselected. The literal CLI must reconstruct the complete proposal pairs from the original raw map; Root must separately review the exact finite proposal before production formatting."
    }
    return selector_raw, encoded(receipt)


def write_new(path, raw):
    need(type(raw) is bytes and len(raw) <= MAX_FILE, "BOUNDED_NEW_OUTPUT")
    with path.open("xb") as stream:
        stream.write(raw)
    need(read(path) == raw, "WHOLE_NEW_OUTPUT_READBACK")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inspection", required=True, type=Path)
    parser.add_argument("--inspection-result", required=True, type=Path)
    parser.add_argument("--plan", required=True, type=Path)
    parser.add_argument("--out", required=True, type=Path)
    args = parser.parse_args()
    inputs = [read(path) for path in (args.inspection, args.inspection_result, args.plan)]
    selectors, receipt = make_selectors(*inputs)
    parent = args.out.parent.resolve(strict=True)
    need(not args.out.is_symlink() and not args.out.exists(), "NEW_OUTPUT_DIRECTORY_ONLY")
    out = parent / args.out.name
    out.mkdir(mode=0o700, exist_ok=False)
    write_new(out / "selectors.json", selectors)
    write_new(out / "selector-result.json", receipt)
    print(json.dumps({"schema": SCHEMA, "status": "PASS_COMPLETE_UNSELECTED_SELECTOR_REQUEST",
                      "selectors": identity(selectors), "receipt": identity(receipt),
                      "Root_review": None, "production_activation": None}, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
