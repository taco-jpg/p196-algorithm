#!/usr/bin/env python3
"""Validate frozen checkpoint bytes, metadata and ASTs without importing its code."""
import ast
import hashlib
import json
import re
import sys
import time
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent
FROZEN = HERE / "frozen"
OUT = HERE / "author_validation"
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
CHECKS = []


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def check(label, passed, detail=None):
    CHECKS.append({"check": label, "passed": bool(passed), "detail": detail})
    if not passed:
        raise AssertionError(label)


def raw(relative):
    path = FROZEN / relative
    if path.suffix in {".zip", ".gz", ".tar", ".olean", ".so"}:
        raise AssertionError("Nonmetadata read requested: " + relative)
    return path.read_bytes()


def obj(relative):
    return json.loads(raw(relative))


def snapshot():
    result = {}
    for path in sorted(FROZEN.rglob("*")):
        if path.is_file():
            relative = path.relative_to(FROZEN).as_posix()
            data = raw(relative)
            result[relative] = {"sha256": sha(data), "bytes": len(data), "git_blob_sha": git_blob(data)}
    return result


def functions(text):
    return {node.name: ast.get_source_segment(text, node)
            for node in ast.parse(text).body if isinstance(node, ast.FunctionDef)}


def ast_body(text):
    return ast.dump(ast.parse(text), include_attributes=False)


def main():
    started = time.monotonic()
    OUT.mkdir(exist_ok=True)
    before = snapshot()
    error = None
    try:
        manifest = obj("control_manifest.json")
        config = obj("cohort_binding.json")
        handoff = obj("handoff.json")
        listed = {row["path"]: row for row in manifest["files"]}
        check("root_manifest_only_excluded", set(listed) == set(before) - {"control_manifest.json"})
        check("inventory_unique_rows", len(listed) == len(manifest["files"]) == 177)
        check("exact_frozen_file_count", len(before) == manifest["file_count"] == handoff["frozen_files_including_manifest"] == 178)
        check("exact_frozen_bytes", sum(row["bytes"] for row in before.values()) == 17169651)
        check("manifest_excluded_bytes", sum(row["bytes"] for key, row in before.items() if key != "control_manifest.json") == manifest["total_bytes_excluding_manifest"])
        for relative, row in sorted(listed.items()):
            check("inventory:" + relative, {key: row[key] for key in before[relative]} == before[relative])
            check("regular_text:" + relative, not (FROZEN / relative).is_symlink() and "\x00" not in raw(relative).decode("utf-8"))
        nested = [name for name in before if name.endswith("/control_manifest.json")]
        check("nested_manifests_retained", bool(nested) and all(name in listed for name in nested), nested)

        excluded = {"cohort_binding.json", "intake_reuse506.py", "handoff.json", "README.md", "control_manifest.json"}
        check("evidence_exact_scope", set(config["evidence_files"]) == set(before) - excluded)
        check("evidence_exact_count", len(config["evidence_files"]) == 173)
        for relative, pin in sorted(config["evidence_files"].items()):
            check("evidence:" + relative, {key: before[relative][key] for key in ("sha256", "bytes")} == pin)

        central_rows = obj("original_custody/central_directory_inventory.json")
        central = {row["path"]: row for row in central_rows}
        check("central_inventory_unique", len(central) == len(central_rows) == 10886)

        def central_binding(member, data, label):
            check(label + ":member_exists", member in central)
            entry = central[member]
            check(label + ":size", entry["bytes"] == len(data))
            check(label + ":crc", entry["crc32"] == f"{zlib.crc32(data) & 0xffffffff:08x}")
            check(label + ":regular", entry["directory"] is False)

        cohort = config["cohort"]
        check("cohort_alias_count", len(cohort["files"]) == 98)
        for alias, pin in sorted(cohort["files"].items()):
            data = raw("original36/" + alias)
            check("alias:" + alias, sha(data) == pin["sha256"] and len(data) == pin["bytes"])
            central_binding(pin["member"], data, "alias_central:" + alias)
        check("direct_checkpoint_count", len(config["prior_history_members"]) == 6)
        for member, pin in sorted(config["prior_history_members"].items()):
            basename = member.removeprefix("published_intake/")
            relative = "accepted501_core.json" if basename == "accepted501_core.json" else "baseline501/" + basename
            data = raw(relative)
            check("prior_checkpoint:" + member, sha(data) == pin["sha256"] and len(data) == pin["bytes"])
            central_binding(member, data, "prior_central:" + member)

        current_text = raw("intake_reuse506.py").decode()
        baseline_text = raw("baseline501/intake_reuse501.py").decode()
        current_functions, baseline_functions = functions(current_text), functions(baseline_text)
        unchanged = ["bootstrap_pin", "json_pin", "history", "file_pin", "copy_prior_history", "verify_prior_history", "check_context", "prepare", "read_intake", "main"]
        for name in unchanged:
            expected = baseline_functions[name]
            if name in {"json_pin", "history", "file_pin", "copy_prior_history", "verify_prior_history"}:
                expected = expected.replace("completion35", "completion36").replace("prior488", "prior501")
            if name in {"check_context", "prepare", "read_intake", "main"}:
                expected = expected.replace("501", "506").replace("completion35", "completion36")
            check("normalized_operational_ast:" + name, ast_body(expected) == ast_body(current_functions[name]))
        check("checkpoint_delta_disclosed", handoff["validation"]["exact_normalized_operational_functions"] == len(unchanged)
              and handoff["validation"]["explicit_checkpoint_function_changes"] == [
                  "verify_prior488_intake replaced by checkpoint_rows", "evidence_pins enumerates compact pinned evidence"])

        historical = functions(raw("helpers/cohort_history.py").decode())
        repaired16 = functions(raw("baseline_helpers/repaired16_runner.py").decode())
        baseline270 = functions(raw("baseline_helpers/intake_reuse270.py").decode())
        check("history_exact_six_functions", set(historical) == {"load_helpers", "history", "json_pin", "validate_zip", "copy_cohort_history", "validate_record"})
        for name, body in historical.items():
            original = repaired16[name] if name == "load_helpers" else baseline270[name]
            check("historical_helper_ast:" + name, ast_body(body) == ast_body(original))
        exact_helpers = {
            "reuse235_runner.py": "e039b05a13438662a131a970459dbde8d1fb7ccade10645a81d668c8f64f09c4",
            "previous_reuse224.py": "5fe991dc7b51ce5e379c4f08fd063677e1e25ebd908dc55f57966f4faffc1d97",
            "original_runner.py": "09f1e888ebbe9944a0f15f5961e22e12b5bcad1da23cf5fd097fd32d100e5221",
            "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
            "build.py": "28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00",
        }
        for name, expected in exact_helpers.items():
            check("exact_helper_bytes:" + name, before["helpers/" + name]["sha256"] == expected)
        for relative in sorted(before):
            if relative.endswith(".py"):
                ast.parse(raw(relative), filename=relative)
                check("python_ast_only:" + relative, True)

        nodes = ast.parse(current_text).body
        constants = {}
        for node in nodes:
            if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
                try:
                    constants[node.targets[0].id] = ast.literal_eval(node.value)
                except (ValueError, TypeError):
                    pass
        expected_constants = {
            "CORE501_SHA": before["accepted501_core.json"]["sha256"],
            "CORE506_SHA": before["accepted506_core.json"]["sha256"],
            "CONFIG_SHA": before["cohort_binding.json"]["sha256"],
            "ORIGINAL_BINDINGS_SHA": before["original_completion36_bindings.json"]["sha256"],
            "GATE_SHA": before["original36/gate_receipt.json"]["sha256"],
            "ARTIFACT_ID": 17860712870,
            "ARTIFACT_BYTES": 153528871,
            "ARTIFACT_SHA": "c4db6749790229c5ad5781f816f1c6cd2e630cf7046b4861e15560def4a7cca1",
            "PARSER_RELATIVE": "helpers/lean_source.py",
            "BUILDER_RELATIVE": "helpers/build.py",
        }
        for key, expected in expected_constants.items():
            check("public_constant:" + key, constants[key] == expected)
        defs = {node.name: node for node in nodes if isinstance(node, ast.FunctionDef)}
        check("prepare_namespace_signature", [arg.arg for arg in defs["prepare"].args.args] == ["args"])
        check("prepare_namespace_fields", {node.attr for node in ast.walk(defs["prepare"]) if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "args"} == {"artifact", "work"})
        check("read_intake_signature", [arg.arg for arg in defs["read_intake"].args.args] == ["work", "intake_sha256"])
        check("public_helpers_assignment", "helpers = history_helpers.helpers\nprior = helpers\noriginal = helpers.original\n" in current_text)
        evidence_names = set(config["evidence_files"]) | {"cohort_binding.json", "intake_reuse506.py"}
        check("materialized_evidence_count", len(evidence_names) == handoff["exact_context"]["evidence_pins"] == 175)
        check("materialized_parser_and_builder", {constants["PARSER_RELATIVE"], constants["BUILDER_RELATIVE"]} <= evidence_names)

        core501, core506 = obj("accepted501_core.json"), obj("accepted506_core.json")
        prior_rows, plan = obj("original36/accepted501.json"), obj("original36/plan.json")
        gate, targets_manifest = obj("original36/gate_receipt.json"), obj("original36/target_manifest.json")
        check("native_manifest_preserved_in_plan", prior_rows == plan["accepted"])
        check("native_manifest_exact_501_core", [{key: row[key] for key in FIELDS} for row in prior_rows] == core501["pairs"])
        check("exact_ordered_501_prefix", core506["pairs"][:501] == core501["pairs"] and len(core506["pairs"]) == 506)
        check("unique_506_modules", len({row["module"] for row in core506["pairs"]}) == 506)
        check("original_target_plan_exact", plan["new_targets"] == targets_manifest["targets"])
        targets = {row["module"]: row for row in targets_manifest["targets"]}
        check("original_target_count", len(targets) == len(gate["targets"]) == 24)
        passed = [row for row in gate["targets"] if row["status"] == "PASSED"]
        failed = [row for row in gate["targets"] if row["status"] == "FAILED_NOT_ACCEPTED"]
        blocked = [row for row in gate["targets"] if row["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS"]
        check("original_partition", (len(passed), len(failed), len(blocked), sum(len(row["endpoints"]) for row in passed)) == (5, 2, 17, 13))
        check("original_gate_remains_failed", gate["status"] == "FAILED_INDIVIDUAL_RESULTS_PRESERVED" and core506["whole_original_gate_passed"] is False)
        check("unaccepted_excluded", not ({row["module"] for row in failed + blocked} & {row["module"] for row in core506["pairs"]}))
        new_pairs = [{"module": row["module"], "source_sha256": row["source_sha256"], "object_sha256": row["object_sha256"], "imports": targets[row["module"]]["imports"]} for row in passed]
        check("exact_five_original_additions", core506["pairs"] == core501["pairs"] + new_pairs)
        check("prior_proof_counts_zero", all(gate[key] == 0 for key in ["accepted_dependency_compilations_in_this_gate", "accepted_dependency_replays"]))

        sources = obj("original36/source_publication/selected_sources.json")["sources"]
        check("selected_source_set", set(sources) == set(targets))
        for module, row in targets.items():
            relative = "selected_sources/" + module.replace(".", "/") + ".lean"
            data = raw(relative)
            check("selected_source:" + module, data.decode() == sources[module] and sha(data) == row["source_sha256"] and len(data) == row["source_utf8_bytes"])
            imports = [part for match in re.finditer(r"^import\s+([^\n]+)", data.decode(), re.MULTILINE) for part in match.group(1).split()]
            check("selected_imports:" + module, imports == row["imports"])

        receipts = {name.removeprefix("original_stdout_receipts/"): raw(name) for name in before if name.startswith("original_stdout_receipts/") and name.endswith(".json")}
        check("original_receipt_count", len(receipts) == 12)
        by_sha = {sha(data): json.loads(data) for data in receipts.values()}
        check("original_receipts_hash_unique", len(by_sha) == 12)
        for member, data in receipts.items():
            central_binding(member, data, "receipt_central:" + member)
        allowed_axioms = {"propext", "Quot.sound", "Classical.choice"}
        for target in passed + failed:
            module = target["module"]
            check("builder_receipt_present:" + module, target["builder_receipt_sha256"] in by_sha)
            receipt = by_sha[target["builder_receipt_sha256"]]
            check("builder_source:" + module, receipt["module"] == module and receipt["source_sha256"] == targets[module]["source_sha256"] and receipt["source_unchanged"] is True)
            check("builder_tools:" + module, receipt["lean_sha256"] == plan["tools"]["lean_sha256"] and receipt["checker_sha256"] == plan["tools"]["checker_sha256"])
            if target["status"] == "PASSED":
                check("builder_pass:" + module, receipt["passed"] is True and receipt["olean_sha256"] == target["object_sha256"] and receipt["axiom_audit_passed"] is True)
                check("builder_two_successful_steps:" + module, [step["name"] for step in receipt["steps"]] == ["compile", "official_kernel_replay"] and all(step["exit_code"] == 0 for step in receipt["steps"]))
                check("imported_audit_success:" + module, target["imported_endpoint_audit"]["exit_code"] == 0 and target["imported_endpoint_audit"]["error_class"] is None)
                check("registered_axiom_names:" + module, set(receipt["axioms"]) == set(target["imported_endpoint_axioms"]) == set(target["endpoints"]))
                for endpoint, axioms in target["imported_endpoint_axioms"].items():
                    check("allowed_axioms:" + endpoint, set(axioms) <= allowed_axioms and set(receipt["axioms"][endpoint]) <= allowed_axioms)
            else:
                check("failed_builder_preserved:" + module, receipt["passed"] is False and receipt["steps"][0]["exit_code"] != 0)

        check("source_assembly_no_runtime_claim", handoff["validation"]["current_adapter_runtime_metadata_validated"] is False and config["current_adapter_runtime_metadata_validated"] is False)
        check("first_runtime_pending", handoff["validation"]["first_runtime"] == "PENDING_ROOT_REVIEWED_BLOCKING_COMPLETION37_INTAKE")
    except Exception as exc:
        error = {"type": type(exc).__name__, "message": str(exc)}
    after = snapshot()
    CHECKS.append({"check": "all_frozen_bytes_unchanged", "passed": before == after, "detail": None})
    if before != after and error is None:
        error = {"type": "AssertionError", "message": "Frozen files changed"}
    elapsed = time.monotonic() - started
    report = {
        "schema": "p196-accepted506-author-source-metadata-validation/v1",
        "status": "PASS" if error is None else "FAIL_PRESERVED",
        "checks": CHECKS,
        "check_count": len(CHECKS),
        "failed_checks": sum(not row["passed"] for row in CHECKS),
        "error": error,
        "frozen_files": len(before),
        "frozen_bytes": sum(row["bytes"] for row in before.values()),
        "source_sha256": before["intake_reuse506.py"]["sha256"],
        "config_sha256": before["cohort_binding.json"]["sha256"],
        "manifest_sha256": before["control_manifest.json"]["sha256"],
        "adapter_imports": 0, "accepted_rows_calls": 0, "prepare_calls": 0,
        "read_intake_calls": 0, "archive_reads": 0, "object_reads": 0,
        "proof_calls": 0, "child_process_calls": 0, "network_calls": 0,
        "validation_script_sha256": sha(Path(__file__).read_bytes()),
        "elapsed_seconds": elapsed,
    }
    (OUT / "validation.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    (OUT / "frozen_snapshot.json").write_text(json.dumps(before, indent=2, sort_keys=True) + "\n")
    print(json.dumps({key: report[key] for key in ["status", "check_count", "failed_checks", "error", "frozen_files", "frozen_bytes", "elapsed_seconds"]}))
    return 0 if error is None else 1


if __name__ == "__main__":
    sys.exit(main())
