#!/usr/bin/env python3
"""Restore seven actual, still-unreplayed outputs; never write the replay ledger."""
import importlib.util
import math
import os
import runpy
import sys
from pathlib import Path

ORIGINAL = "c1358f81037671b62473cb23d9722cb4cc7863ca"
STATUS = "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
REPORT = "w20-partial31-intake.json"
LEDGER = ".lake/kernel-replay-ok.json"
REUSED = {
    "P196.W20ScalarT240.Terminal42FifthBounds",
    "P196.W20ScalarT240.Terminal43FifthFinite",
    "P196.W20ScalarT240.Terminal53B13FifthChain",
    "P196.W20ScalarT240.Terminal53B13FifthChainFinite",
    "P196.W20ScalarT240.Terminal53B13NineControl",
    "P196.W20ScalarT240.Terminal53B13Target",
    "P196.W20ScalarT240.Terminal53B13WindowControl",
}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def outputs(module):
    stem = module.replace(".", "/")
    return {".lake/build/lib/lean/" + stem + x for x in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")} | {
            ".lake/build/ir/" + stem + x for x in (".c", ".c.hash")}


def cost(value):
    need(type(value) in (int, float) and math.isfinite(value)
         and 0 <= value <= 1200, "Invalid retained resource cost")
    return value


def runtime():
    root = Path(os.environ["GATE_ROOT"])
    spec = importlib.util.spec_from_file_location("fixed31_foundation", root / "gate/foundation23.py")
    foundation = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(foundation)
    cfg, root, gate, _, safe, temp = foundation.runtime()
    relative = str(root / "gate/partial31.py")
    raw = safe["read_regular"](Path.cwd(), relative)
    safe["check_pin"](raw, cfg["support_files"]["gate/partial31.py"], relative)
    need(raw == gate["git_file"](os.environ["GITHUB_SHA"], relative),
         "Selective helper differs from the current source")
    return cfg, root, gate, foundation, safe, temp


def repair_map(cfg, gate, safe):
    pin = cfg["repair_map"]
    raw = safe["read_regular"](Path.cwd(), pin["path"])
    safe["check_pin"](raw, pin, "single reviewed repair map")
    need(raw == gate["git_file"](os.environ["GITHUB_SHA"], pin["path"]),
         "Repair map differs from current Git bytes")
    value = safe["json_data"](raw)
    need(value["source_changes_ready"] is True
         and (value["frozen_selected_modules"], value["frozen_groups"],
              value["frozen_endpoints"]) == (31, 21, 63), "Repair scope differs")
    revisions = {row["module"]: row for row in value["revisions"]}
    need(len(revisions) == len(value["revisions"]) == 9 and not set(revisions) & REUSED,
         "Repair or reuse union differs")
    for module, row in revisions.items():
        need(row["path"] == "lean/" + module.replace(".", "/") + ".lean"
             and row["verification_status"] ==
                 "INDEPENDENT_SOURCE_REVIEW_PASS_UNCOMPILED_UNREPLAYED"
             and row["all_public_statements_imports_options_and_endpoint_audits_unchanged"] is True,
             "Unreviewed source replacement")
    return value, revisions


def authenticate(raw, pins, cfg, revisions, foundation, safe, temp):
    need((pins["schema"], pins["status"], pins["source_commit"], pins["run_id"],
          pins["job_id"], pins["run_attempt"], pins["artifact_id"]) ==
         ("p196-fixed31-seven-unreplayed-intake-v1", STATUS, ORIGINAL, 51673925052,
          159732777761, 1, 17804362163), "Original partial identity differs")
    need(set(pins["reuse_modules"]) == REUSED and len(pins["reuse_modules"]) == 7,
         "Selective output scope differs")
    files = foundation.zip_members(raw, pins["zip"], safe)
    for name, pin in pins["raw_pins"].items():
        safe["check_pin"](files[name], pin, name)
    meta = safe["json_data"](files["artifact-source.json"])
    need(meta["status"] == STATUS and meta["source_commit"] == ORIGINAL
         and meta["acceptance_inferred"] is False and meta["ledger_modified"] is False,
         "Original partial label differs")
    env = meta["environment"]
    need((env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"], env["GITHUB_SHA"],
          env["CANONICAL_OUTCOME"]) == ("51673925052", "1", ORIGINAL, "failure"),
         "Original failed-run binding differs")
    need(len(files) == 165 and len(meta["preserved_files"]) == 163
         and set(files) == set(meta["preserved_files"]) | {"artifact-source.json", "lake.tar.zst"},
         "Exact original ZIP inventory differs")
    for name, pin in meta["preserved_files"].items():
        safe["check_pin"](files[name], pin, name)
    safe["check_pin"](files["lake.tar.zst"], pins["archive"], "original inner archive")
    need(meta["archive_sha256"] == pins["archive"]["sha256"]
         and meta["archive_bytes"] == pins["archive"]["bytes"], "Inner archive binding differs")
    cache = safe["json_data"](files["cache-files.json"])
    need(cache["schema"] == 1 and cache["status"] == STATUS
         and cache["archive_kind"] == "partial-import-closure-builds-and-actual-ledger"
         and cache["ledger"] == LEDGER and len(cache["files"]) == 843,
         "Original cache inventory differs")
    temporary = "w20-partial31-original.tar.zst"
    safe["atomic_write"](temp, temporary, files["lake.tar.zst"],
                         safe["read_regular"](temp, temporary, missing=True))
    members = foundation.scan_archive(temp / temporary, cache, safe)
    need(sum(map(len, members.values())) == 80477847, "Expanded archive size differs")
    old = safe["json_data"](files["evidence/INPUTS.json"])
    binding = safe["json_data"](files["evidence/w20-downstream-input-binding.json"])
    receipt = safe["json_data"](files["evidence/w20-downstream-verification.json"])
    resource = safe["json_data"](files["evidence/w20-resource-monitor.json"])
    closure = meta["current_import_closure_sha256"]
    need(len(closure) == 143 and closure == old["preservation_import_closure_sha256"]
         == binding["current_import_closure_sha256"] and set(cache["modules"]) == set(closure),
         "Original source closure differs")
    selected = {m for p in old["projects"].values() for m in p["modules"]}
    need(len(selected) == 31 and REUSED | set(revisions) <= selected
         and old["projects"] == cfg["projects"] and old["registry_files"] == cfg["registry_files"],
         "Frozen31 registration changed")
    need(receipt["source_commit"] == ORIGINAL and receipt["status"] == "failed"
         and receipt["phases"]["rules"]["status"] == "passed"
         and receipt["phases"]["build"]["status"] == "failed"
         and "kernel_replay" not in receipt["phases"], "Unexpected original canonical outcome")
    need(resource["source_commit"] == ORIGINAL and resource["status"] == "failed"
         and resource["canonical_returncode"] == 1 and resource["violations"] == []
         and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
         and resource["memory_limit_bytes"] == 6442450944
         and resource["replay_ledger_modified_by_monitor"] is False,
         "Original resource boundary differs")
    compiled = REUSED | set(revisions)
    need(set(resource["module_totals_seconds"]) == compiled
         and all(v["kind"] == "compile" and v["module"] in compiled
                 for v in resource["invocations"]), "Unexpected original invocation scope")
    for seconds in resource["module_totals_seconds"].values():
        cost(seconds)
    ledger_raw = members[LEDGER]
    safe["check_pin"](ledger_raw, pins["ledger"], "actual untouched original ledger")
    ledger = safe["ledger_data"](ledger_raw)
    need(len(ledger) == 6560 and selected.isdisjoint(ledger),
         "A selected module already has a replay entry")
    available = set(cfg["expected_existing112_sha256"]) | REUSED
    need(len(available) == 119, "Original available object union differs")
    exact_members = {LEDGER}
    for module, expected_hash in closure.items():
        source_name = "sources/lean/" + module.replace(".", "/") + ".lean"
        need(safe["digest"](files[source_name]) == expected_hash, "Archived source hash differs")
        expected = outputs(module) if module in available else (
            {".lake/build/lib/lean/" + module.replace(".", "/") + ".ilean"}
            if module in revisions else set())
        need(set(cache["modules"][module]) == expected, "Actual module output scope differs: " + module)
        exact_members |= expected
    need(set(members) == exact_members, "Unexpected original output or missing original member")
    toolchain = files["evidence/lean-toolchain"].decode().strip()
    objects, costs = {}, {}
    for module in sorted(REUSED):
        info = safe["object_info"](members, module, toolchain)
        objects[module] = {"actual_object_key": info["computed_key"],
                           "olean_sha256": info[".olean"]["sha256"],
                           "trace_sha256": info[".trace"]["sha256"],
                           "source_sha256": closure[module]}
        costs[module] = dict(objects[module],
            known_same_object_compile_replay_seconds=cost(resource["module_totals_seconds"][module]),
            original_source_commit=ORIGINAL,
            original_resource_sha256=pins["raw_pins"]["evidence/w20-resource-monitor.json"]["sha256"],
            cost_kind="ACTUAL_UNREPLAYED_OBJECT_COMPILATION", acceptance_inferred=False)
    expected_outputs = set().union(*(outputs(m) for m in REUSED))
    need(objects == pins["objects"] and len(expected_outputs) == 49
         and set(pins["output_files"]) == expected_outputs,
         "Seven actual object/output pins differ")
    for name, pin in pins["output_files"].items():
        need(pin == cache["files"][name], "Pinned output record differs")
        safe["check_pin"](members[name], pin, name)
    return dict(files=files, members=members, cache=cache, closure=closure, old=old,
                receipt=receipt, resource=resource, ledger_raw=ledger_raw,
                toolchain=toolchain, objects=objects, costs=costs, selected=selected)


def diagnostics(cfg, pins, revisions, gate, safe, bundle):
    diagnostic = pins["diagnostic"]
    need((diagnostic["source_commit"], diagnostic["compiled_source"], diagnostic["run_id"],
          diagnostic["job_id"]) == ("b8ad289152513256eb96ea352cafe565d27785bc", ORIGINAL,
          51677375801, 159744143644), "Actual diagnostic identity differs")
    raw = {}
    for name, pin in diagnostic["files"].items():
        path = diagnostic["retention_root"] + "/raw/" + name
        raw[name] = safe["read_regular"](Path.cwd(), path)
        safe["check_pin"](raw[name], pin, path)
        need(raw[name] == gate["git_file"](os.environ["GITHUB_SHA"], path)
             == gate["git_file"](diagnostic["retention_commit"], path),
             "Diagnostic evidence differs from original retained bytes")
    resource = safe["json_data"](raw["resource-monitor.json"])
    result = safe["json_data"](raw["results.json"])
    history = safe["json_data"](raw["failed-source-cost-history.json"])
    done = safe["json_data"](raw["COMPLETION.json"])
    intake = safe["json_data"](raw["intake.json"])
    need(resource["source_commit"] == ORIGINAL and resource["violations"] == []
         and resource["status"] == "passed" and resource["canonical_returncode"] == 0
         and resource["workflow_source_commit"] == diagnostic["source_commit"]
         and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
         and resource["memory_limit_bytes"] == 6442450944
         and resource["replay_ledger_modified_by_monitor"] is False
         and set(resource["module_totals_seconds"]) == set(revisions)
         and all(x["kind"] == "compile" and x["module"] in revisions
                 for x in resource["invocations"]), "Diagnostic resource record differs")
    need(result["status"] == "ALL_NINE_DIAGNOSTICS_RECORDED"
         and result["compiled_source_commit"] == ORIGINAL
         and result["workflow_source_commit"] == diagnostic["source_commit"]
         and result["acceptance_claimed"] is False and result["official_replays"] == 0
         and result["all_restored_outputs_unchanged"] is True and result["ledger_unchanged"] is True,
         "Diagnostic collection must not imply mathematical acceptance")
    rows = {x["module"]: x for x in result["results"]}
    need(len(rows) == len(result["results"]) == 9 and set(rows) == set(revisions)
         and all(x["returncode"] == 1 for x in rows.values()), "Nine actual failed exits differ")
    need(done["status"] == "DIAGNOSTIC_COLLECTION_COMPLETED"
         and done["acceptance_claimed"] is False and done["ledger_modified"] is False
         and done["accepted_foundations_recompiled"] is False and done["official_replays"] == 0
         and done["target_exit_codes"] == {m: 1 for m in revisions}
         and done["resource_sha256"] == safe["digest"](raw["resource-monitor.json"])
         and done["results_sha256"] == safe["digest"](raw["results.json"]),
         "Diagnostic completion binding differs")
    need(intake["source_commit"] == ORIGINAL and intake["ledger_entries"] == 6560
         and intake["ledger_sha256"] == pins["ledger"]["sha256"]
         and intake["acceptance_inferred"] is False and intake["ledger_entries_created"] is False,
         "Diagnostic original ledger binding differs")
    need(history["acceptance_claimed"] is False and history["official_replays"] == 0
         and set(history["modules"]) == set(revisions)
         and history["original_resource_sha256"] ==
             pins["raw_pins"]["evidence/w20-resource-monitor.json"]["sha256"]
         and history["diagnostic_resource_sha256"] == safe["digest"](raw["resource-monitor.json"]),
         "Failed-source resource history differs")
    for module, row in revisions.items():
        item, declared = history["modules"][module], row["diagnostic"]
        prior = cost(bundle["resource"]["module_totals_seconds"][module])
        current = cost(resource["module_totals_seconds"][module])
        need(item["source_pin"] == row["original"] and item["accepted_object_cost_claimed"] is False
             and item["prior_failed_canonical_compile_seconds"] == prior
             and item["diagnostic_compile_seconds"] == current
             and item["cumulative_failed_source_compile_seconds"] == prior + current
             and declared["original_compile_seconds"] == prior
             and declared["diagnostic_compile_seconds"] == current
             and declared["cumulative_original_source_seconds"] == prior + current,
             "Original-source cost lineage differs: " + module)
        cost(prior + current)
        for stream in ("stdout", "stderr"):
            need(rows[module][stream + "_bytes"] == declared[stream]["bytes"]
                 and rows[module][stream + "_sha256"] == declared[stream]["sha256"],
                 "Actual complete diagnostic output binding differs")
    return dict(raw=raw, history=history["modules"])


def bind_current(cfg, root, gate, safe, temp, bundle, revisions):
    repo = Path.cwd()
    need(set(cfg["preservation_import_closure_sha256"]) == set(bundle["closure"]),
         "Current retained import closure differs")
    for module in bundle["closure"]:
        path = "lean/" + module.replace(".", "/") + ".lean"
        old, current = bundle["files"]["sources/" + path], safe["read_regular"](repo, path)
        need(current == gate["git_file"](os.environ["GITHUB_SHA"], path), "Uncommitted source")
        if module in revisions:
            safe["check_pin"](old, revisions[module]["original"], "Original failed source")
            safe["check_pin"](current, revisions[module]["replacement"], "Reviewed proof-only repair")
        else:
            need(current == old, "An unchanged source differs: " + module)
        need(safe["digest"](current) == cfg["preservation_import_closure_sha256"][module],
             "Current source closure fingerprint differs")
    spec = importlib.util.spec_from_file_location("partial31_lean_source", "tools/lean_source.py")
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    seen, todo = set(), list(REUSED)
    while todo:
        module = todo.pop()
        if module == "Std" or module in seen:
            continue
        need(module in bundle["closure"] and module not in revisions,
             "A reused object depends on a repaired source")
        seen.add(module)
        todo.extend(parser.imports(safe["read_regular"](repo,
                    "lean/" + module.replace(".", "/") + ".lean").decode()))
    need(safe["read_regular"](repo, "lean/lean-toolchain") == bundle["files"]["evidence/lean-toolchain"],
         "Pinned toolchain differs")
    for path, fingerprint in [("tools/verify.py", bundle["receipt"]["verification_script_sha256"]),
        ("tools/lean_source.py", bundle["receipt"]["verification_support_sha256"]["lean_source.py"])]:
        need(gate["sha"](path) == fingerprint, "Protected verification tool differs")
    ledger_raw = safe["read_regular"](repo / "lean", LEDGER)
    need(ledger_raw == bundle["ledger_raw"], "Current actual serialized ledger differs")
    intake_raw = safe["read_regular"](temp, "w20-fourth2-intake.json")
    intake = safe["json_data"](intake_raw)
    need(intake["status"] == "TWO_AUTHENTIC_ACCEPTED_FOURTH53_ENTRIES_MERGED"
         and intake["source_commit"] == os.environ["GITHUB_SHA"]
         and intake["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and intake["ledger_after_sha256"] == safe["digest"](ledger_raw),
         "Selective restore must follow this source's genuine Fourth2 intake")
    for module in cfg["expected_existing112_sha256"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name) == bundle["members"][name],
                 "Actual foundation output differs: " + name)
    for module in bundle["selected"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name, missing=True) is None,
                 "Unexpected unbound selected output: " + name)
    return dict(ledger_raw=ledger_raw, fourth_intake_sha256=safe["digest"](intake_raw),
                reused_import_closure=sorted(seen))


def installed_objects(repo, bundle, safe):
    result = {}
    for module in sorted(REUSED):
        actual = {name: safe["read_regular"](repo / "lean", name) for name in outputs(module)}
        info = safe["object_info"](actual, module, bundle["toolchain"])
        result[module] = dict(actual_object_key=info["computed_key"],
            olean_sha256=info[".olean"]["sha256"], trace_sha256=info[".trace"]["sha256"],
            source_sha256=bundle["closure"][module])
    need(result == bundle["objects"], "Restored actual object identity differs")
    return result


def install_outputs(repo, pins, bundle, plan, safe):
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"],
         "Actual ledger changed before selective restore")
    for name in pins["output_files"]:
        need(safe["read_regular"](repo / "lean", name, missing=True) is None,
             "A restore target appeared after planning")
    actions = {}
    for name in sorted(pins["output_files"]):
        actions[name] = safe["atomic_write"](repo / "lean", name, bundle["members"][name], None)
    need(safe["read_regular"](repo / "lean", LEDGER) == plan["ledger_raw"],
         "Selective restore changed actual ledger bytes")
    installed_objects(repo, bundle, safe)
    return actions


def main():
    need(sys.argv[1:] == ["install"], "usage: partial31.py install")
    cfg, root, gate, foundation, safe, temp = runtime()
    pins, repo = cfg["partial_retry"], Path.cwd()
    need(safe["read_regular"](temp, REPORT, missing=True) is None, "Intake receipt already exists")
    _, revisions = repair_map(cfg, gate, safe)
    raw = safe["read_regular"](temp, "w20-partial31-original/closure.zip")
    bundle = authenticate(raw, pins, cfg, revisions, foundation, safe, temp)
    diagnostic = diagnostics(cfg, pins, revisions, gate, safe, bundle)
    plan = bind_current(cfg, root, gate, safe, temp, bundle, revisions)
    for name, data in [
        ("w20-partial31-prior-resource.json", bundle["files"]["evidence/w20-resource-monitor.json"]),
        ("w20-partial31-prior-verification.json", bundle["files"]["evidence/w20-downstream-verification.json"]),
        ("w20-partial31-diagnostic-resource.json", diagnostic["raw"]["resource-monitor.json"]),
        ("w20-partial31-failed-source-history.json", diagnostic["raw"]["failed-source-cost-history.json"])]:
        foundation.store_exact(temp, name, data, safe)
    actions = install_outputs(repo, pins, bundle, plan, safe)
    for module in cfg["expected_existing112_sha256"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name) == bundle["members"][name],
                 "A foundation output changed during selective restore")
    ledger_after = safe["read_regular"](repo / "lean", LEDGER)
    need(ledger_after == plan["ledger_raw"], "Ledger changed after selective restore")
    receipt = dict(
        schema="p196-fixed31-seven-unreplayed-intake-receipt-v1",
        status="UNACCEPTED_SEVEN_OBJECTS_RESTORED",
        source_commit=os.environ["GITHUB_SHA"], inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=gate["sha"](root / "gate/partial31.py"),
        original_source_commit=ORIGINAL, original_run_id=pins["run_id"],
        original_job_id=pins["job_id"], original_canonical_status="failed",
        retention_commit=pins["retention_commit"], raw_evidence=pins["raw_pins"],
        repair_map=cfg["repair_map"],
        objects=installed_objects(repo, bundle, safe), output_files=pins["output_files"],
        outputs=actions, restored_module_count=7, restored_output_count=49,
        prior_object_resources=bundle["costs"], failed_source_history=diagnostic["history"],
        diagnostic_evidence=pins["diagnostic"],
        ledger_before_sha256=safe["digest"](plan["ledger_raw"]),
        ledger_after_sha256=safe["digest"](ledger_after), ledger_entries=6560,
        fourth_intake_sha256=plan["fourth_intake_sha256"],
        reused_import_closure=plan["reused_import_closure"],
        all_foundation_outputs_unchanged=True, archived_ledger_installed=False,
        acceptance_inferred=False, ledger_modified=False, new_replay_entries=0,
        compiler_or_checker_executed=False,
        cost_policy="Carry actual seven-object compilation costs into first official replay; retain original failed-source and diagnostic costs separately.")
    safe["atomic_write"](temp, REPORT, safe["json_bytes"](receipt), None)
    print("Seven actual unreplayed objects restored;49 outputs exact;112 foundations and saved ledger unchanged.")


if __name__ == "__main__":
    main()
