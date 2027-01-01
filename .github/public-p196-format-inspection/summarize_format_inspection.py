#!/usr/bin/env python3
"""Summarize a completed exact-current read-only formatting inspection.

This collector reads complete local evidence only. It does not run Git,
native verification, a publisher, a formatter, or an artifact request.
"""
from __future__ import annotations
import argparse, hashlib, json, os, resource, signal, stat
from pathlib import Path

CONTRACT = {"bytes":8583,"sha256":"059da3fc5ce07bac16e6fef0c963c8ad1498078698d107e4d83f88934dd6e443","git_blob":"37ee3e8e5fb0c80a801ee60581f3fb77c26e2147"}
MAX_FILE = 100663296
MAX_SUMMARY = 32768

def need(condition, label):
    if not condition:
        raise ValueError(label)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def read(path, maximum=MAX_FILE):
    need(not path.is_symlink(), "NO_SYMLINK_INPUT")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
             and 0 <= before.st_size <= maximum, "BOUNDED_REGULAR_INPUT")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            raw = stream.read(before.st_size + 1)
        after = os.fstat(fd)
        need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns)
             == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns)
             and len(raw) == before.st_size, "COMPLETE_UNCHANGED_INPUT")
        return raw
    finally:
        os.close(fd)

def parsed(path, expected=None, maximum=MAX_FILE):
    raw = read(path, maximum)
    if expected is not None:
        need(identity(raw) == expected, "EXACT_COMPLETE_INPUT_PIN")
    return raw, json.loads(raw)

def phase_pass(phase):
    return (phase["status"] == "PASS" and type(phase["exit_code"]) is int
            and phase["exit_code"] == 0 and phase["failure"] is None
            and phase["overflow"] is False and phase["stream_complete"] is True
            and phase["cleanup"]["complete"] is True
            and phase["cleanup"]["survivors"] == [] and phase["cleanup"]["errors"] == [])

def main():
    for key, value in ((resource.RLIMIT_AS, 8589934592), (resource.RLIMIT_CPU, 1200),
                       (resource.RLIMIT_STACK, 67108864), (resource.RLIMIT_FSIZE, 100663296)):
        resource.setrlimit(key, (value, value))
    def expire(signum, frame):
        raise ValueError("BOUNDED_RECEIPT_COLLECTION_WALL")
    signal.signal(signal.SIGALRM, expire)
    signal.alarm(120)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    controls = args.controls.resolve(strict=True)
    root = args.evidence.resolve(strict=True)
    _, contract = parsed(controls / "receipt-contract.json", CONTRACT, 131072)
    _, configuration = parsed(controls / "configuration.json", contract["configuration"])
    _, plan = parsed(controls / "public_binding_plan.json", contract["plan"])
    cap_profile_raw, cap_profile = parsed(controls / "capacity_profile.json", contract["capacity_profile"])
    fmt_profile_raw, fmt_profile = parsed(controls / "row_format_case_profile.json", contract["format_profile"])
    controller_raw, controller = parsed(root / "result.json")
    need(controller["schema"] == "p196.public.repository-maintenance.v1"
         and controller["status"] == "PASS_SELECTED_PUBLIC_COMMANDS"
         and controller["mode"] == "inspect"
         and controller["configuration"] == contract["configuration"]
         and controller["target"] == contract["target"]
         and controller["checked_tree"] == contract["target"]["tree"]
         and controller["driver"] == contract["driver"] and controller["runtime"] == contract["runtime"]
         and controller["failures"] == [] and controller["changed_paths"] == []
         and controller["before_generated"] == [] and controller["after_generated"] == []
         and controller["before_inventory"] == controller["after_inventory"]
         and controller["direct_native_commands"] == 0 and controller["private_operations"] == 0
         and controller["remote_writes"] == 0 and controller["native_acceptance"] is None
         and controller["main_publication"] is False, "EXACT_COMPLETE_READ_ONLY_CONTROLLER")
    phases = controller["commands"]
    need([p["label"] for p in phases] == contract["expected_outer_labels"]
         and all(phase_pass(p) for p in phases), "ALL_TWELVE_OUTER_PHASES_COMPLETE")
    need(configuration["commands"] == contract["selected_runtime_commands"]
         and configuration["mode"] == "inspect" and configuration["remote_writes"] is False,
         "EXACT_THREE_SELECTED_READ_ONLY_COMMANDS")
    case_records = {}
    for directory, result_name, count, status, profile, profile_pin, expected_files in (
        ("capacity", "capacity-case-result.json", 8, "PASS_REAL_GIT_CAPACITY_CASES",
         cap_profile, contract["capacity_profile"], contract["capacity_input_files"]),
        ("format-cases", "row-format-case-result.json", 158, "PASS_158_ROW_FORMAT_CASES",
         fmt_profile, contract["format_profile"], contract["format_input_files"]),
    ):
        state_raw, state = parsed(root / directory / result_name)
        report_raw, report = parsed(root / directory / "cases.json")
        need(state["status"] == status and state["expected_cases"] == count
             and state["profile"] == profile_pin and state["case_report"] == identity(report_raw)
             and state["source_files_before"] == expected_files
             and state["source_files_after"] == expected_files
             and phase_pass(state["phase"]), "EXACT_COMPLETE_CASE_CHILD")
        need(report["status"] == "PASS" and type(report["testsRun"]) is int
             and report["testsRun"] == count and report["profile"] == profile_pin
             and report["case_names"] == profile["case_domain"]
             and report["started"] == report["case_names"] == report["passed"]
             and all(report[key] == [] for key in
                     ("failures", "errors", "skipped", "expectedFailures", "unexpectedSuccesses")),
             "COMPLETE_CASE_DOMAIN_WITHOUT_SKIPS")
        case_records[directory] = {"result": identity(state_raw), "cases": identity(report_raw)}
    cli_raw, cli = parsed(root / "inspection" / "result.json")
    inspection_raw, inspection = parsed(root / "inspection" / "row-format-inspection.json")
    need(cli["schema"] == "p196.public-manifest-binding-cli.v1.result"
         and cli["status"] == "PASS" and cli["operation"] == "inspect-format"
         and cli["target"] == contract["target"] and cli["plan"] == contract["plan"]
         and cli["entry_manifest"] == contract["source_map"]
         and cli["before_manifest"] == contract["source_map"] == cli["after_manifest"]
         and cli["map_written"] is False and cli["candidate_map_emitted"] is False
         and cli["production_derivation_complete"] is False
         and cli["public_validator"] is None and cli["native_acceptance"] is False
         and cli["remote_writes"] == 0 and cli["private_operations"] == 0
         and cli["inspection"]["identity"] == identity(inspection_raw),
         "EXACT_READ_ONLY_CLI_AND_WHOLE_INSPECTION")
    need(inspection["schema"] == "p196.public-map.row-format-inspection.v1"
         and inspection["status"] == "MEASURED_UPSTREAM_DERIVATION_ONLY"
         and inspection["source_map"] == contract["source_map"]
         and inspection["scope"]["target_commit"] == contract["target"]["commit"]
         and inspection["scope"]["inspected_commit"] == plan["inspected"]["commit"]
         and inspection["selection_status"] == "UNSELECTED"
         and inspection["maximum_manifest_bytes"] == 100663296
         and inspection["candidate_map_emitted"] is False and inspection["map_written"] is False
         and inspection["production_derivation_complete"] is False
         and inspection["public_validator_result"] is None
         and inspection["native_acceptance"] is False
         and inspection["eligible_count"] == len(inspection["eligible_rows"]),
         "NO_PRODUCTION_OR_SELECTED_FORMATTING_CREDIT")
    before_raw = read(root / "inspection" / "before-map.json")
    need(identity(before_raw) == contract["source_map"], "ORIGINAL_RAW_MAP_RETAINED")
    inventory = read(root / "inspection" / "trees" / "target.ls-tree")
    need(inventory.endswith(b"\0")
         and inventory.count(b"\0") == contract["tracked_paths"], "EXACT_CURRENT_TYPED_LEAF_COUNT")
    entries = {r["file"]: r for r in cli["evidence_records"]}
    need(len(entries) == len(cli["evidence_records"])
         and entries["trees/target.ls-tree"]["identity"] == identity(inventory)
         and entries["before-map.json"]["identity"] == contract["source_map"],
         "EXACT_RETAINED_INVENTORY_AND_RAW_MAP_EVIDENCE")
    report = {
        "schema": "p196.current-row-format-inspection.observation.v1",
        "status": "PASS_READ_ONLY_INSPECTION", "target": contract["target"],
        "checked_tree": controller["checked_tree"], "tracked_paths": contract["tracked_paths"],
        "configuration": contract["configuration"], "plan": contract["plan"],
        "controller": identity(controller_raw), "CLI_result": identity(cli_raw),
        "inspection": identity(inspection_raw), "source_map": contract["source_map"],
        "typed_target_inventory": identity(inventory),
        "scope": inspection["scope"], "semantic_projection": inspection["semantic_projection"],
        "actual_cases": {"capacity": 8, "formatter": 158}, "case_records": case_records,
        "changed_paths": [], "unformatted_result_bytes": inspection["unformatted_result_bytes"],
        "unformatted_result_within_cap": inspection["unformatted_result_within_cap"],
        "maximum_manifest_bytes": 100663296, "eligible_count": inspection["eligible_count"],
        "eligible_identity": inspection["eligible_identity"],
        "eligible_total_saving": inspection["eligible_total_saving"],
        "semantic_replacements": inspection["semantic_replacements"],
        "appended_rows": inspection["appended_rows"], "map_written": False,
        "candidate_map_emitted": False, "production_derivation_complete": False,
        "public_validator_result": None, "selected_rows": None, "Root_format_review": None,
        "native_acceptance": False, "full39_acceptance": False,
        "extra_six_origin_requests": "UNSELECTED", "pending_fixed176_allowance": 0,
        "qualification": "The complete original raw map and complete upstream evidence remain in the artifact. This is a size/eligible-row inspection, not a completed preservation derivation or authority to format rows."
    }
    raw = (json.dumps(report, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")
    need(len(raw) <= MAX_SUMMARY, "COMPACT_SUMMARY_32_KIB")
    destination = root / "inspection-observation.json"
    with destination.open("xb") as stream:
        stream.write(raw)
    need(read(destination, MAX_SUMMARY) == raw, "EXACT_SUMMARY_READBACK")
    print("P196_READ_ONLY_FORMAT_INSPECTION " + json.dumps(
        {"identity": identity(raw), "report": report}, sort_keys=True, separators=(",", ":"),
        allow_nan=False), flush=True)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
