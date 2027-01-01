#!/usr/bin/env python3
"""Summarize a completed exact-current read-only inspection and finite proposal.

This collector reads complete local evidence only. It does not run Git,
native verification, a publisher, a formatter, or an artifact request.
"""
from __future__ import annotations
import argparse, hashlib, json, os, resource, signal, stat
from pathlib import Path

CONTRACT = {"bytes":30972,"sha256":"d4bb603fbdf13345c5133f1f62dfad1610aff5d8ef0a735f7db3fba96096c947","git_blob":"909a1b611d2486c45da8c6bd794587f2db97e7cb"}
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


def retained_payload(root, record, expected_name, evidence):
    """Hash every retained payload part without allocating a whole multipart proof."""
    need(type(record) is dict and set(record) == {"file", "identity", "mode"}
         and record["file"] == expected_name and record["mode"] == "100644",
         "EXACT_RETAINED_PAIR_PAYLOAD_RECORD")
    raw, value = parsed(root / expected_name, record["identity"])
    need(evidence.get(expected_name) == record, "PAIR_PAYLOAD_IN_COMPLETE_CLI_EVIDENCE")
    if value.get("schema") != "p196.public-manifest-binding-cli.v1.multipart-json":
        need(value["schema"] == "p196.public-map.unselected-format-pairs.v1"
             and value["selection_status"] == "UNSELECTED_EXACT_FORMAT_PROPOSAL"
             and value["Root_review"] is None
             and value["original_row_bytes_retained"] is True
             and value["candidate_map_emitted"] is False and value["map_written"] is False,
             "UNSELECTED_COMPLETE_INLINE_PAIR_ENVELOPE")
        return {"descriptor": identity(raw), "whole": identity(raw), "parts": 0,
                "inline_envelope": value, "complete_byte_inverse": True}
    need(value["original_name"] == expected_name and value["encoding"] == "utf-8"
         and value["part_byte_limit"] == 4194304 and value["complete_byte_inverse"] is True,
         "EXACT_MULTIPART_PAIR_ENVELOPE")
    whole, parts = value["whole"], value["parts"]
    need(type(whole) is dict and set(whole) == {"bytes", "sha256", "git_blob"}
         and type(whole["bytes"]) is int and MAX_FILE < whole["bytes"] <= 2147483648
         and type(parts) is list and 0 < len(parts) <= 512, "BOUNDED_COMPLETE_MULTIPART_PAIRS")
    sha256 = hashlib.sha256()
    git_sha1 = hashlib.sha1(b"blob " + str(whole["bytes"]).encode("ascii") + b"\0")
    position = 0
    for number, part in enumerate(parts):
        name = expected_name + ".parts/%04d.bin" % number
        need(type(part) is dict and set(part) == {"file", "offset", "identity", "mode"}
             and part["file"] == name and type(part["offset"]) is int
             and part["offset"] == position and part["mode"] == "100644",
             "EXACT_ORDERED_PAIR_PART")
        body = read(root / name, 4194304)
        need(identity(body) == part["identity"] and len(body) ==
             min(4194304, whole["bytes"] - position)
             and evidence.get(name) == {key: part[key] for key in ("file", "identity", "mode")},
             "WHOLE_PAIR_PART_IDENTITY_AND_EVIDENCE")
        position += len(body)
        sha256.update(body)
        git_sha1.update(body)
    need({"bytes": position, "sha256": sha256.hexdigest(), "git_blob": git_sha1.hexdigest()}
         == whole, "WHOLE_MULTIPART_PAIR_BYTE_INVERSE")
    return {"descriptor": identity(raw), "whole": whole, "parts": len(parts),
            "inline_envelope": None, "complete_byte_inverse": True}

def origin75_record(root, contract):
    """Join the separately executed exact75 fixture domain without admission credit."""
    selected = contract["origin75"]
    expected = selected["input_files"]
    need(type(expected) is dict and len(expected) == 18
         and sum(item["bytes"] for item in expected.values()) == 642843
         and expected["public_manifest_rebind_core.py"] == selected["core"]
         and type(selected["case_ids"]) is list and len(selected["case_ids"]) == 12
         and len(set(selected["case_ids"])) == 12,
         "EXACT_ORIGIN75_CONTRACT_INPUT_DOMAIN")
    raw, report = parsed(root / "origin75-12.json", maximum=4194304)
    need(report["schema"] == "p196.exact75-origin.actual12.v1"
         and report["status"] == "PASS" and type(report["testsRun"]) is int
         and report["testsRun"] == 12
         and report["expected_ids"] == selected["case_ids"]
         == report["started_ids"] == report["passed_ids"]
         and all(type(report[key]) is int and report[key] == 0 for key in
                 ("errors", "failures", "skipped", "expected_failures",
                  "unexpected_successes"))
         and all(report["details"][key] == [] for key in
                 ("errors", "failures", "skipped", "expected_failures",
                  "unexpected_successes")),
         "EXACT_TWELVE_SUCCESSFUL_ORIGIN75_CASES")
    need(report["test_map"] == selected["test_map"]
         and type(report["complete_input_count"]) is int
         and report["complete_input_count"] == 18
         and report["inputs_before"] == expected == report["inputs_after"]
             == report["staged_inputs_before"] == report["staged_inputs_after"]
         and type(report["literal_predecessor_cases"]) is int
         and report["literal_predecessor_cases"] == 0
         and type(report["new_cases"]) is int and report["new_cases"] == 12
         and report["current_origin_selection"] is None
         and report["native_execution"] is None,
         "WHOLE_ORIGIN75_INPUTS_AND_NO_ADMISSION_TRANSFER")
    return {"cases": identity(raw), "test_map": selected["test_map"],
            "input_count": 18, "input_bytes": 642843, "current_origin_selection": None}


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
         and all(phase_pass(p) for p in phases), "ALL_SIXTEEN_OUTER_PHASES_COMPLETE")
    need(configuration["commands"] == contract["selected_runtime_commands"]
         and configuration["mode"] == "inspect" and configuration["remote_writes"] is False,
         "EXACT_SEVEN_SELECTED_READ_ONLY_COMMANDS")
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

    selector_cases_raw, selector_cases = parsed(root / "selector-cases" / "cases.json")
    need(selector_cases["schema"] == "p196.all-eligible-row-format-cases.v1"
         and selector_cases["status"] == "PASS" and type(selector_cases["testsRun"]) is int
         and selector_cases["testsRun"] == 12
         and selector_cases["case_names"] == contract["selector_case_domain"]
         and selector_cases["started"] == selector_cases["case_names"] == selector_cases["passed"]
         and all(selector_cases[key] == [] for key in
                 ("failures", "errors", "skipped", "expectedFailures", "unexpectedSuccesses"))
         and selector_cases["source_files_before"] == contract["selector_input_files"]
         == selector_cases["source_files_after"]
         and selector_cases["actual_row_selection"] is None
         and selector_cases["production_activation"] is None
         and selector_cases["native_acceptance"] is False,
         "TWELVE_COMPLETE_SELECTOR_CASES_WITH_LITERAL_INPUTS")
    case_records["selector-cases"] = {"cases": identity(selector_cases_raw)}
    case_records["origin75-profile12"] = origin75_record(root, contract)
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

    selectors_raw, selectors = parsed(root / "selectors" / "selectors.json")
    selector_raw, selector = parsed(root / "selectors" / "selector-result.json")
    need(selectors == [{"collection": row["collection"], "index": row["index"]}
                       for row in inspection["eligible_rows"]]
         and len(selectors) == inspection["eligible_count"] > 0,
         "ALL_ELIGIBLE_ROWS_EXACT_PHYSICAL_ORDER_NO_OMISSIONS")
    need(selector["schema"] == "p196.all-eligible-row-format-selector.v1"
         and selector["status"] == "PASS_COMPLETE_UNSELECTED_SELECTOR_REQUEST"
         and selector["target"] == contract["target"] and selector["plan"] == contract["plan"]
         and selector["inspection"] == identity(inspection_raw)
         and selector["inspection_result"] == identity(cli_raw)
         and selector["source_map"] == contract["source_map"]
         and selector["scope"] == inspection["scope"]
         and selector["semantic_projection"] == inspection["semantic_projection"]
         and selector["eligible_rows"] == inspection["eligible_identity"]
         and selector["selectors"] == identity(selectors_raw)
         and selector["row_count"] == len(selectors)
         and selector["selection_policy"] ==
             "ALL_MEASURED_ELIGIBLE_UNCHANGED_LEGACY_ROWS_IN_PHYSICAL_ORDER"
         and selector["saving"] == inspection["eligible_total_saving"]
         and selector["projected_result_bytes"] ==
             inspection["unformatted_result_bytes"] - selector["saving"]
         and selector["projected_within_cap"] is
             (selector["projected_result_bytes"] <= MAX_FILE)
         and selector["maximum_manifest_bytes"] == MAX_FILE
         and all(selector[key] is None for key in
                 ("Root_review", "formatting_authority", "production_activation"))
         and all(selector[key] is False for key in
                 ("candidate_map_emitted", "map_written", "native_acceptance")),
         "EXACT_UNSELECTED_SELECTOR_MEASUREMENT")
    proposal_cli_raw, proposal_cli = parsed(root / "proposal" / "result.json")
    proposal_raw, proposal = parsed(root / "proposal" / "row-format-proposal.json")
    need(proposal_cli["schema"] == "p196.public-manifest-binding-cli.v1.result"
         and proposal_cli["status"] == "PASS" and proposal_cli["operation"] == "propose-format"
         and proposal_cli["target"] == contract["target"]
         and proposal_cli["plan"] == contract["plan"]
         and proposal_cli["entry_manifest"] == proposal_cli["before_manifest"]
             == proposal_cli["after_manifest"] == contract["source_map"]
         and all(proposal_cli[key] is False for key in
                 ("map_written", "candidate_map_emitted", "production_derivation_complete",
                  "native_acceptance"))
         and proposal_cli["public_validator"] is None and proposal_cli["Root_review"] is None
         and type(proposal_cli["remote_writes"]) is int and proposal_cli["remote_writes"] == 0
         and type(proposal_cli["private_operations"]) is int
             and proposal_cli["private_operations"] == 0
         and proposal_cli["proposal"]["identity"] == identity(proposal_raw),
         "EXACT_COMPLETE_READ_ONLY_PROPOSAL_CLI")
    need(proposal["schema"] == "p196.public-map.exact-row-format-selection.v1"
         and proposal["selection_status"] == "UNSELECTED_EXACT_FORMAT_PROPOSAL"
         and proposal["Root_review"] is None
         and proposal["inspection_identity"] == identity(inspection_raw)
         and proposal["source_map"] == contract["source_map"]
         and proposal["scope"] == inspection["scope"]
         and proposal["semantic_projection"] == inspection["semantic_projection"]
         and proposal["rows"] == inspection["eligible_rows"]
         and proposal["row_count"] == proposal_cli["row_count"] == len(selectors)
         and proposal["rows_identity"] == inspection["eligible_identity"]
         and proposal["saving"] == proposal_cli["saving"] == selector["saving"]
         and proposal["projected_result_bytes"] == proposal_cli["projected_result_bytes"]
             == selector["projected_result_bytes"]
         and proposal["maximum_manifest_bytes"] == MAX_FILE,
         "COMPLETE_ALL_ELIGIBLE_UNSELECTED_PROPOSAL")
    proposal_entries = {record["file"]: record for record in proposal_cli["evidence_records"]}
    need(len(proposal_entries) == len(proposal_cli["evidence_records"])
         and proposal_entries["input-inspection.json"]["identity"] == identity(inspection_raw)
         and proposal_entries["input-selectors.json"]["identity"] == identity(selectors_raw),
         "EXACT_SAME_RUN_PROPOSAL_INPUTS")
    payload = retained_payload(root / "proposal", proposal_cli["selected_pairs"],
                               "row-format-selected-pairs.json", proposal_entries)
    inline = payload.pop("inline_envelope")
    if inline is not None:
        need(inline["proposal"] == identity(proposal_raw)
             and inline["source_map"] == contract["source_map"]
             and len(inline["pairs"]) == proposal["row_count"],
             "COMPLETE_INLINE_PROPOSAL_PAIR_DOMAIN")
        for expected, pair in zip(proposal["rows"], inline["pairs"]):
            before_pair, after_pair = pair["before"].encode("utf-8"), pair["after"].encode("utf-8")
            need(pair["collection"] == expected["collection"] and pair["index"] == expected["index"]
                 and pair["offset"] == expected["offset"]
                 and identity(before_pair) == pair["before_identity"] == expected["before"]
                 and identity(after_pair) == pair["after_identity"] == expected["after"]
                 and len(before_pair) - len(after_pair) == pair["saving"] == expected["saving"]
                 and before_raw[pair["offset"]:pair["offset"] + len(before_pair)] == before_pair
                 and json.loads(before_pair) == json.loads(after_pair),
                 "WHOLE_ACTUAL_INLINE_ROW_PAIR_AND_SOURCE_PREIMAGE")
    proposal_records = {"selector_result": identity(selector_raw),
                        "selectors": identity(selectors_raw),
                        "CLI_result": identity(proposal_cli_raw),
                        "proposal": identity(proposal_raw), "pairs": payload,
                        "inline_pair_semantics_rechecked": inline is not None,
                        "multipart_pair_semantics": "Source-bound successful unchanged CLI; complete bytes retained for independent review.",
                        "Root_review": None, "production_activation": None}
    report = {
        "schema": "p196.current-row-format-proposal.observation.v1",
        "status": "PASS_READ_ONLY_INSPECTION_AND_UNSELECTED_PROPOSAL", "target": contract["target"],
        "checked_tree": controller["checked_tree"], "tracked_paths": contract["tracked_paths"],
        "configuration": contract["configuration"], "plan": contract["plan"],
        "controller": identity(controller_raw), "CLI_result": identity(cli_raw),
        "inspection": identity(inspection_raw), "source_map": contract["source_map"],
        "typed_target_inventory": identity(inventory),
        "scope": inspection["scope"], "semantic_projection": inspection["semantic_projection"],
        "actual_cases": {"capacity": 8, "formatter": 158, "selector": 12, "origin75": 12}, "case_records": case_records,
        "proposal_records": proposal_records, "requested_row_count": len(selectors),
        "projected_result_bytes": proposal["projected_result_bytes"],
        "projected_within_cap": selector["projected_within_cap"],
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
        "origin_requests": len(plan["context"]["post_baseline_origins"]),
        "origin_profile_status": contract["origin_profile_status"], "future_path_allowance": 0,
        "qualification": "The complete original raw map, upstream inspection, all-eligible proposal and every original row pair remain in the artifact. The exact finite proposal is unselected. No production map is emitted or installed, and Root must separately review its complete current-context measurements and pairs before formatting authority."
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
