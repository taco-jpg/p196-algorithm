#!/usr/bin/env python3
"""Restore six genuine unreplayed objects without changing any ledger entry."""
import importlib.util
import math
import os
import sys
from pathlib import Path

ORIGINAL = "9fc612c113f17f421d408a29be00e3cb49c49330"
PRIOR_ORIGINAL = "829fbd3a663caefb658d401fcd818ad5f5025c69"
EARLIEST_ORIGINAL = "a395d2f674952f6683209b4faff962208407651b"
STATUS = "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
REPORT = "w20-partial-retry-intake.json"
LEDGER = ".lake/kernel-replay-ok.json"
EARLIEST_REUSED = {
    "P196.W20ScalarT240.Terminal31EightTenElevenThirteenCut",
    "P196.W20ScalarT240.Terminal32SecondOne",
    "P196.W20ScalarT240.Terminal34TwelveThirdBound",
}
MIDDLE_REUSED = {
    "P196.W20ScalarT240.Terminal32ThirdNineBound",
    "P196.W20ScalarT240.Terminal36EightTwelveFourteenTenEarlier",
}
PRIOR_REUSED = EARLIEST_REUSED | MIDDLE_REUSED
NEW_REUSED = {"P196.W20ScalarT240.Terminal32FourFifteenBound"}
REUSED = PRIOR_REUSED | NEW_REUSED
FAILED = {"P196.W20ScalarT240.Terminal32OneFourSevenFifthBound"}
BLOCKED = {"P196.W20ScalarT240.Terminal36AImpossible"}
TIMED_OUT = "P196.W20ScalarT240.Terminal36EightTwelveFourteenTenEarlier"


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def bind_original_command(old, receipt, resource):
    # Both original hash-pinned receipts record this historical runner directory.
    template = old["canonical_command"]
    need(type(template) is list and len(template) == 6
         and template[-1] == "${RUNNER_TEMP}/w20-downstream-verification.json",
         "Original canonical report template differs")
    expected = template[:-1] + ["/home/runner/work/_temp/w20-downstream-verification.json"]
    need(resource["canonical_command"] == receipt["canonical_command"] == expected,
         "Original historical canonical command differs")


def outputs(module):
    stem = module.replace(".", "/")
    return {".lake/build/lib/lean/" + stem + x for x in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")} | {
            ".lake/build/ir/" + stem + x for x in (".c", ".c.hash")}


def cost(value):
    need(type(value) in (int, float) and math.isfinite(value)
         and 0 <= value <= 1200, "Invalid retained successful-object cost")
    return value


def runtime():
    root = Path(os.environ["GATE_ROOT"])
    spec = importlib.util.spec_from_file_location("partial8_foundation", root / "gate/foundation31.py")
    foundation = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(foundation)
    cfg, root, gate, _, safe, temp = foundation.runtime()
    relative = str(root / "gate/partial_retry.py")
    raw = safe["read_regular"](Path.cwd(), relative)
    safe["check_pin"](raw, cfg["support_files"]["gate/partial_retry.py"], relative)
    need(raw == gate["git_file"](os.environ["GITHUB_SHA"], relative),
         "Selective helper differs from the current source")
    return cfg, root, gate, foundation, safe, temp


def repair_map(cfg, gate, safe):
    p = cfg["repair_map"]
    raw = safe["read_regular"](Path.cwd(), p["path"])
    safe["check_pin"](raw, p, "single active one-repair map")
    need(raw == gate["git_file"](os.environ["GITHUB_SHA"], p["path"]),
         "Repair map differs from current Git bytes")
    value = safe["json_data"](raw)
    revisions = {r["module"]: r for r in value["replacements"]}
    need(value["schema"] == "p196-priority8-one-source-repair-map-v1"
         and value["source_changes_ready"] is True
         and value["original_source_commit"] == ORIGINAL
         and value["original_canonical_status"] == "not-invoked"
         and len(value["replacements"]) == len(revisions) == 1
         and set(revisions) == FAILED and not set(revisions) & REUSED
         and set(value["reused_unreplayed_modules"]) == REUSED
         and (value["counts"]["selected_modules"], value["counts"]["projects"],
              value["counts"]["endpoints"], value["counts"]["preserved_modules"],
              value["counts"]["prebuild_modules"]) == (8, 8, 11, 149, 2),
         "Reviewed repair/reuse scope differs")
    for module, row in revisions.items():
        path = "lean/" + module.replace(".", "/") + ".lean"
        need(row["path"] == path and row["successor"] == cfg["source_files"][path]
             and row["public_statements_imports_options_preserved"] is True,
             "Reviewed replacement does not bind the selected current source")
    return value, revisions


def materialize():
    cfg, root, gate, foundation, safe, temp = runtime()
    pins = cfg["partial_retry"]
    raw = foundation.retained_bytes(pins["retention_commit"], pins["retention_root"],
                                    pins["zip"], safe)
    foundation.store_exact(temp, "w20-priority8-partial-original/partial.zip", raw, safe)
    print("Exact original priority8 partial ZIP restored from immutable retained parts; no cache installed.")



def authenticate(raw, pins, cfg, revisions, foundation, safe, temp):
    need((pins["schema"], pins["status"], pins["source_commit"], pins["run_id"],
          pins["job_id"], pins["run_attempt"], pins["artifact_id"]) ==
         ("p196-priority8-six-unreplayed-input-v1", STATUS, ORIGINAL,
          51729066262, 159913569884, 1, 17825738799), "Original failed run identity differs")
    need(len(pins["reuse_modules"]) == 6 and set(pins["reuse_modules"]) == REUSED,
         "Selective six-object scope differs")
    files = foundation.zip_members(raw, pins["zip"], safe)
    for name, p in pins["raw_pins"].items():
        safe["check_pin"](files[name], p, name)
    meta = safe["json_data"](files["artifact-source.json"])
    need(meta["status"] == STATUS and meta["source_commit"] == ORIGINAL
         and meta["acceptance_inferred"] is False and meta["ledger_modified"] is False,
         "Original unaccepted partial label differs")
    env = meta["environment"]
    need((env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"], env["GITHUB_SHA"],
          env["CANONICAL_OUTCOME"]) == ("51729066262", "1", ORIGINAL, "failure"),
         "Original Actions run binding differs")
    need(len(files) == 201 and len(meta["preserved_files"]) == 199
         and set(files) == set(meta["preserved_files"]) | {"artifact-source.json", "lake.tar.zst"},
         "Original ZIP inventory differs")
    for name, p in meta["preserved_files"].items():
        safe["check_pin"](files[name], p, name)
    safe["check_pin"](files["lake.tar.zst"], pins["archive"], "Original inner archive")
    need(meta["archive_sha256"] == pins["archive"]["sha256"]
         and meta["archive_bytes"] == pins["archive"]["bytes"], "Inner archive binding differs")
    cache = safe["json_data"](files["cache-files.json"])
    need(cache["schema"] == 1 and cache["status"] == STATUS
         and cache["archive_kind"] == "partial-import-closure-builds-and-actual-ledger"
         and cache["ledger"] == LEDGER and len(cache["files"]) == 1045,
         "Exact original inner inventory differs")
    temporary = "w20-priority8-partial-original/lake.tar.zst"
    foundation.store_exact(temp, temporary, files["lake.tar.zst"], safe)
    members = foundation.scan_archive(temp / temporary, cache, safe)
    need(sum(map(len, members.values())) == 131742716, "Expanded archive size differs")
    old = safe["json_data"](files["evidence/INPUTS.json"])
    binding = safe["json_data"](files["evidence/w20-downstream-input-binding.json"])
    bound = safe["json_data"](files["evidence/w20-downstream-cache-binding.json"])
    receipt = safe["json_data"](files["evidence/w20-prebuild-verification.json"])
    resource = safe["json_data"](files["evidence/w20-resource-monitor.json"])
    closure = old["preservation_import_closure_sha256"]
    selected = {p[5:-5].replace("/", ".") for p in old["source_files"]}
    foundations = set(cfg["expected_existing143_sha256"])
    need(len(selected) == 8 and selected == {p[5:-5].replace("/", ".") for p in cfg["source_files"]}
         and len(closure) == 151 and set(closure) == foundations | selected
         and len(foundations) == 143 and foundations.isdisjoint(selected)
         and closure == meta["current_import_closure_sha256"]
             == binding["current_import_closure_sha256"] == bound["current_import_closure_sha256"]
         and set(cache["modules"]) == set(closure), "Original selected/foundation/source scope differs")
    need(binding["source_commit"] == bound["source_commit"] == ORIGINAL
         and binding["inputs_sha256"] == bound["inputs_sha256"] == meta["inputs_sha256"]
             == safe["digest"](files["evidence/INPUTS.json"])
         and old["expected_existing143_sha256"] == cfg["expected_existing143_sha256"]
         and set(bound["authenticated_foundation_objects"]) == foundations
         and set(bound["prior_object_resources"]) == foundations,
         "Original source/input/foundation binding differs")
    need(receipt["source_commit"] == ORIGINAL
         and receipt["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and receipt["canonical_started"] is False and receipt["canonical_returncode"] is None
         and receipt["mathematical_acceptance_inferred"] is False
         and receipt["prebuild_ledger_modified"] is False
         and receipt["replay_keys_written_by_driver"] is False
         and "evidence/w20-downstream-verification.json" not in files,
         "Unexpected canonical invocation or acceptance")
    rows = {x["module"]: x for x in receipt["rows"]}
    need(len(rows) == len(receipt["rows"]) == 3
         and {m for m, x in rows.items() if x["status"] == "built-unreplayed"} == NEW_REUSED
         and {m for m, x in rows.items() if x["status"] == "prebuild-failed"} == FAILED
         and {m for m, x in rows.items() if x["status"] == "blocked-not-invoked"} == BLOCKED
         and all(rows[m]["returncode"] == 0 and rows[m]["capture"]["full_capture"] is True for m in NEW_REUSED)
         and all(rows[m]["returncode"] == 1 and rows[m]["capture"]["full_capture"] is True for m in FAILED)
         and all(rows[m]["returncode"] is None and "capture" not in rows[m] for m in BLOCKED)
         and receipt["active_target"] is None
         and receipt["preserved_unreplayed_count"] == 5
         and set(receipt["preserved_unreplayed_modules"]) == PRIOR_REUSED,
         "Actual one-success/one-failure/one-blocked rows differ")
    need(resource["source_commit"] == ORIGINAL and resource["status"] == "failed"
         and resource["canonical_returncode"] == resource["driver_returncode"] == 1
         and resource["actual_canonical_returncode"] is None and resource["canonical_was_started"] is False
         and resource["replay_ledger_modified_by_monitor"] is False
         and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
         and resource["memory_limit_bytes"] == 6442450944 and resource["violations"] == [],
         "Original resource boundary differs")
    bind_original_command(old, receipt, resource)
    need(resource["monitor_sha256"] == old["support_files"]["gate/resource_monitor.py"]["sha256"]
         and resource["scope_adapter_sha256"] == old["support_files"]["gate/prebuild_monitor.py"]["sha256"]
         and resource["scope_driver_sha256"] == old["support_files"]["gate/prebuild_verify.py"]["sha256"]
         and resource["driver_receipt_sha256"] == safe["digest"](files["evidence/w20-prebuild-verification.json"]),
         "Original monitor/driver/command binding differs")
    previous_receipt = safe["json_data"](files["evidence/w20-partial-retry-prior-prebuild.json"])
    previous_resource = safe["json_data"](files["evidence/w20-partial-retry-prior-resource.json"])
    earliest_receipt = safe["json_data"](files["evidence/w20-partial-retry-earlier-prebuild.json"])
    earliest_resource = safe["json_data"](files["evidence/w20-partial-retry-earlier-resource.json"])
    previous_history = safe["json_data"](files["evidence/w20-partial-retry-failed-source-history.json"])
    previous_intake = safe["json_data"](files["evidence/w20-partial-retry-intake.json"])
    inherited = {m: pins["prior_object_resources"][m] for m in PRIOR_REUSED}
    need(set(pins["prior_five_modules"]) == PRIOR_REUSED
         and set(pins["additional_one_modules"]) == NEW_REUSED
         and set(pins["earliest_three_modules"]) == EARLIEST_REUSED
         and set(pins["previous_two_modules"]) == MIDDLE_REUSED
         and resource["prior_foundation_object_resources"] == receipt["prior_foundation_object_resources"]
             == bound["prior_object_resources"]
         and resource["prior_unreplayed_object_resources"] == receipt["prior_unreplayed_object_resources"]
             == bound["prior_unreplayed_object_resources"] == inherited
         and previous_intake["prior_object_resources"] == inherited,
         "Original foundation or inherited five-object histories differ")
    need(previous_intake["schema"] == "p196-priority8-five-unreplayed-intake-v1"
         and previous_intake["status"] == "UNACCEPTED_FIVE_OBJECTS_RESTORED"
         and previous_intake["source_commit"] == ORIGINAL
         and previous_intake["original_source_commit"] == PRIOR_ORIGINAL
         and previous_intake["original_run_id"] == 51724162737
         and previous_intake["inputs_sha256"] == meta["inputs_sha256"]
         and previous_intake["objects"] == bound["unreplayed_reused_objects"]
         and set(previous_intake["objects"]) == PRIOR_REUSED
         and previous_intake["output_files"] == bound["unreplayed_output_files"]
         and len(previous_intake["output_files"]) == 35
         and previous_intake["ledger_before_sha256"] == previous_intake["ledger_after_sha256"]
             == safe["digest"](members[LEDGER])
         and previous_intake["ledger_modified"] is False and previous_intake["new_replay_entries"] == 0
         and previous_intake["acceptance_inferred"] is False,
         "Original inherited-five intake identity differs")
    previous_rows = {row["module"]: row for row in previous_receipt["rows"]}
    need(previous_receipt["source_commit"] == previous_resource["source_commit"] == PRIOR_ORIGINAL
         and previous_receipt["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and previous_receipt["canonical_started"] is False and previous_receipt["active_target"] is None
         and len(previous_rows) == len(previous_receipt["rows"]) == 5
         and {m for m, row in previous_rows.items() if row["status"] == "built-unreplayed"} == MIDDLE_REUSED
         and {m for m, row in previous_rows.items() if row["status"] == "prebuild-failed"} == NEW_REUSED
         and previous_history["source_commit"] == PRIOR_ORIGINAL
         and previous_history["run_id"] == 51724162737
         and previous_history["original_driver_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and previous_history["interrupted_target"] is None
         and previous_history["resource_sha256"] == safe["digest"](files["evidence/w20-partial-retry-prior-resource.json"])
         and previous_history["modules"] == previous_intake["failed_source_cost_history"]
             == bound["failed_source_cost_history"],
         "Previous completed failed-attempt receipt or history differs")
    need(earliest_receipt["source_commit"] == earliest_resource["source_commit"] == EARLIEST_ORIGINAL
         and earliest_receipt["status"] == "DRIVER_FAILED" and earliest_receipt["canonical_started"] is False
         and earliest_receipt["active_target"]["module"] == TIMED_OUT
         and earliest_receipt["active_target"]["status"] == "running"
         and previous_history["previous_original_source_commit"] == EARLIEST_ORIGINAL
         and previous_history["previous_original_run_id"] == 51714470701
         and previous_history["previous_interrupted_target"] == earliest_receipt["active_target"]
         and previous_history["previous_modules"] == previous_intake["previous_failed_source_cost_history"]
             == bound["previous_failed_source_cost_history"],
         "Earliest interrupted receipt or failed-source history differs")
    historical_failed = dict(previous_history["previous_modules"])
    need(set(historical_failed) == MIDDLE_REUSED
         and set(previous_history["modules"]) == NEW_REUSED,
         "Previous failed-source strata differ")
    historical_failed.update(previous_history["modules"])
    need(historical_failed == pins["previous_failed_source_cost_history"],
         "Combined prior failed-source histories differ")
    origins = [
        (EARLIEST_REUSED, MIDDLE_REUSED, earliest_resource, EARLIEST_ORIGINAL,
         51714470701, 159866076631, "evidence/w20-partial-retry-earlier-resource.json"),
        (MIDDLE_REUSED, NEW_REUSED, previous_resource, PRIOR_ORIGINAL,
         51724162737, 159897703361, "evidence/w20-partial-retry-prior-resource.json"),
        (NEW_REUSED, FAILED, resource, ORIGINAL,
         51729066262, 159913569884, "evidence/w20-resource-monitor.json")]
    for successful, failed_modules, origin, source, run, job, raw_name in origins:
        need(origin["source_commit"] == source, "Original cost source differs")
        if origin is resource:
            continue
        for module in failed_modules:
            row = pins["previous_failed_source_cost_history"][module]
            need(row["original_run_id"] == run
                 and row["actual_attempt_seconds"] == origin["module_totals_seconds"][module]
                 and row["resource_receipt"] == pins["raw_pins"][raw_name]
                 and row["native_invocations"] == [x for x in origin["invocations"] if x["module"] == module]
                 and row["actual_object_present"] is False and row["applied_to_successful_objects"] is False
                 and row["canonical_replayed"] is False,
                 "Earlier failed-source cost binding changed")
    need(earliest_resource["module_totals_seconds"][TIMED_OUT] == 1200.299836799
         and earliest_resource["violations"][0]["elapsed_seconds"] == 1200.067321808,
         "Earliest timeout evidence must remain exact")
    compiled = NEW_REUSED | FAILED
    need(len(resource["invocations"]) == 2 and set(resource["module_totals_seconds"]) == compiled
         and {x["module"] for x in resource["invocations"]} == compiled
         and all(x["kind"] == "compile" for x in resource["invocations"]),
         "Unexpected original native invocation or replay")
    for module in compiled:
        native = [x for x in resource["invocations"] if x["module"] == module]
        seconds = cost(resource["module_totals_seconds"][module])
        need(len(native) == 1 and native[0]["elapsed_seconds"] == seconds,
             "Actual original native cost differs")
    ledger_raw = members[LEDGER]
    safe["check_pin"](ledger_raw, pins["ledger"], "Original actual serialized ledger")
    ledger = safe["ledger_data"](ledger_raw)
    need(len(ledger) == 6591 and selected.isdisjoint(ledger)
         and ledger_raw == files["evidence/w20-foundation43-prebuild-ledger.json"]
         and safe["digest"](ledger_raw) == receipt["ledger_before_sha256"] == bound["prebuild_ledger_sha256"],
         "Untouched original ledger differs")
    available = foundations | REUSED
    exact_members = {LEDGER}
    for module, fingerprint in closure.items():
        name = "sources/lean/" + module.replace(".", "/") + ".lean"
        need(safe["digest"](files[name]) == fingerprint, "Original archived source differs")
        expected = outputs(module) if module in available else (
            {".lake/build/lib/lean/" + module.replace(".", "/") + ".ilean"}
            if module in FAILED else set())
        need(set(cache["modules"][module]) == expected, "Original module output inventory differs")
        exact_members |= expected
    need(set(members) == exact_members and len(available) == 149,
         "Unexpected original output or missing original member")
    toolchain = files["evidence/lean-toolchain"].decode().strip()
    objects, costs = {}, {}
    for module in sorted(available):
        info = safe["object_info"](members, module, toolchain)
        obj = dict(actual_object_key=info["computed_key"], olean_sha256=info[".olean"]["sha256"],
                   trace_sha256=info[".trace"]["sha256"], source_sha256=closure[module])
        if module in foundations:
            need(obj == bound["authenticated_foundation_objects"][module]
                 and ledger.get(module) == bound["foundation_ledger_entries"][module],
                 "Original foundation object or ledger entry differs")
            continue
        objects[module] = obj
        matches = [row for row in origins if module in row[0]]
        need(len(matches) == 1, "Actual object has no unique original cost")
        _, _, origin, _, original_run, original_job, raw_name = matches[0]
        seconds = cost(origin["module_totals_seconds"][module])
        row = pins["prior_object_resources"][module]
        need(all(row[k] == v for k, v in obj.items())
             and row["compile_replay_seconds"] == row["known_same_object_compile_replay_seconds"] == seconds
             and row["resource_receipt"] == pins["raw_pins"][raw_name]
             and row["source_commit"] == origin["source_commit"] and row["run_id"] == original_run
             and row["job_id"] == original_job and row["canonical_replayed"] is False
             and row["accepted_key_claimed"] is False and row["no_historical_cost_reset"] is True
             and row["native_invocations"] == [x for x in origin["invocations"] if x["module"] == module]
             and seconds == resource["known_prior_plus_current_module_seconds"][module],
             "Original actual same-object cost identity differs")
        costs[module] = row
    expected_outputs = set().union(*(outputs(m) for m in REUSED))
    foundation_outputs = set().union(*(outputs(m) for m in foundations))
    need(objects == pins["objects"] and set(costs) == REUSED
         and len(expected_outputs) == 42 and set(pins["output_files"]) == expected_outputs
         and len(foundation_outputs) == 1001
         and set(bound["foundation_output_files"]) == foundation_outputs,
         "Selective output or object scope differs")
    for name, p in pins["output_files"].items():
        need(p == cache["files"][name], "Pinned selective output metadata differs")
        safe["check_pin"](members[name], p, name)
    for name, p in bound["foundation_output_files"].items():
        safe["check_pin"](members[name], p, name)
    failed = pins["failed_source_cost_history"]
    need(set(failed) == FAILED, "Original failed source history scope differs")
    for module, row in failed.items():
        seconds = resource["module_totals_seconds"][module]
        need(row["actual_attempt_seconds"] == seconds == revisions[module]["actual_attempt_seconds"]
             and row["source"] == revisions[module]["original"]
             and row["original_run_id"] == 51729066262
             and row["actual_object_present"] is False and row["applied_to_successful_objects"] is False
             and row["canonical_replayed"] is False
             and row["resource_receipt"] == pins["raw_pins"]["evidence/w20-resource-monitor.json"]
             and row["native_invocations"] == [x for x in resource["invocations"] if x["module"] == module],
             "Original failed-source history changed")
    return dict(files=files, members=members, cache=cache, closure=closure, old=old,
                bound=bound, receipt=receipt, resource=resource, ledger_raw=ledger_raw,
                toolchain=toolchain, objects=objects, costs=costs, selected=selected,
                failed_source_history=failed,
                previous_failed_source_history=pins["previous_failed_source_cost_history"],
                previous_receipt=previous_receipt, earliest_receipt=earliest_receipt,
                protected_files_sha256=binding["preserved_files_sha256"])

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
            safe["check_pin"](current, revisions[module]["successor"], "Reviewed proof-only repair")
        else:
            need(current == old, "An unchanged source differs: " + module)
        need(safe["digest"](current) == cfg["preservation_import_closure_sha256"][module],
             "Current source closure fingerprint differs")
    spec = importlib.util.spec_from_file_location("partial8_lean_source", "tools/lean_source.py")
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
    for path, fingerprint in [("tools/verify.py", bundle["protected_files_sha256"]["tools/verify.py"]),
        ("tools/lean_source.py", bundle["protected_files_sha256"]["tools/lean_source.py"])]:
        need(gate["sha"](path) == fingerprint, "Protected verification tool differs")
    ledger_raw = safe["read_regular"](repo / "lean", LEDGER)
    need(ledger_raw == bundle["ledger_raw"], "Current actual serialized ledger differs")
    intake_raw = safe["read_regular"](temp, "w20-foundation31-intake.json")
    intake = safe["json_data"](intake_raw)
    need(intake["status"] == "accepted31-and-authenticated-full143-restored"
         and intake["source_commit"] == os.environ["GITHUB_SHA"]
         and intake["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and intake["ledger_after_closure_sha256"] == safe["digest"](ledger_raw)
         and intake["objects"] == bundle["bound"]["authenticated_foundation_objects"]
         and intake["prior_object_resources"] == bundle["bound"]["prior_object_resources"],
         "Selective restore must follow this source's authentic foundation31 intake")
    for module in cfg["expected_existing143_sha256"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name) == bundle["members"][name],
                 "Actual foundation output differs: " + name)
    for module in bundle["selected"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name, missing=True) is None,
                 "Unexpected unbound selected output: " + name)
    return dict(ledger_raw=ledger_raw, foundation_intake_sha256=safe["digest"](intake_raw),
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
    need(sys.argv[1:] in (["materialize"], ["install"]), "usage: partial_retry.py materialize|install")
    if sys.argv[1] == "materialize":
        materialize()
        return
    cfg, root, gate, foundation, safe, temp = runtime()
    pins, repo = cfg["partial_retry"], Path.cwd()
    need(safe["read_regular"](temp, REPORT, missing=True) is None, "Intake receipt already exists")
    _, revisions = repair_map(cfg, gate, safe)
    raw = safe["read_regular"](temp, "w20-priority8-partial-original/partial.zip")
    bundle = authenticate(raw, pins, cfg, revisions, foundation, safe, temp)
    plan = bind_current(cfg, root, gate, safe, temp, bundle, revisions)
    for name, original in [
        ("w20-partial-retry-prior-resource.json", "evidence/w20-resource-monitor.json"),
        ("w20-partial-retry-prior-prebuild.json", "evidence/w20-prebuild-verification.json"),
        ("w20-partial-retry-earlier-resource.json", "evidence/w20-partial-retry-prior-resource.json"),
        ("w20-partial-retry-earlier-prebuild.json", "evidence/w20-partial-retry-prior-prebuild.json"),
        ("w20-partial-retry-oldest-resource.json", "evidence/w20-partial-retry-earlier-resource.json"),
        ("w20-partial-retry-oldest-prebuild.json", "evidence/w20-partial-retry-earlier-prebuild.json")]:
        foundation.store_exact(temp, name, bundle["files"][original], safe)
    failed_history = dict(schema="p196-priority8-failed-source-history-v1",
        source_commit=ORIGINAL, run_id=pins["run_id"], canonical_started=False,
        original_driver_status="PREBUILD_FAILED_CANONICAL_NOT_RUN", interrupted_target=None,
        previous_original_source_commit=PRIOR_ORIGINAL,
        previous_original_run_id=51724162737,
        previous_modules=bundle["previous_failed_source_history"],
        previous_interrupted_target=bundle["previous_receipt"]["active_target"],
        earliest_original_source_commit=EARLIEST_ORIGINAL, earliest_original_run_id=51714470701,
        earliest_interrupted_target=bundle["earliest_receipt"]["active_target"],
        resource_sha256=pins["raw_pins"]["evidence/w20-resource-monitor.json"]["sha256"],
        modules=bundle["failed_source_history"], acceptance_inferred=False)
    foundation.store_exact(temp, "w20-partial-retry-failed-source-history.json",
                           safe["json_bytes"](failed_history), safe)
    actions = install_outputs(repo, pins, bundle, plan, safe)
    for module in cfg["expected_existing143_sha256"]:
        for name in outputs(module):
            need(safe["read_regular"](repo / "lean", name) == bundle["members"][name],
                 "A foundation output changed during selective restore")
    ledger_after = safe["read_regular"](repo / "lean", LEDGER)
    need(ledger_after == plan["ledger_raw"], "Ledger changed after selective restore")
    receipt = dict(
        schema="p196-priority8-six-unreplayed-intake-v1",
        status="UNACCEPTED_SIX_OBJECTS_RESTORED",
        source_commit=os.environ["GITHUB_SHA"], inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        original_source_commit=ORIGINAL, original_run_id=pins["run_id"],
        original_job_id=pins["job_id"], original_canonical_status="not-invoked",
        original_prebuild_status="PREBUILD_FAILED_CANONICAL_NOT_RUN",
        retention_commit=pins["retention_commit"], raw_evidence=pins["raw_pins"],
        repair_map=cfg["repair_map"],
        objects=installed_objects(repo, bundle, safe),
        output_files={"lean/" + name: p for name, p in pins["output_files"].items()},
        archive_output_files=pins["output_files"],
        outputs={"lean/" + name: action for name, action in actions.items()},
        restored_module_count=6, installed_output_count=42, restored_output_count=42,
        prior_object_resources=bundle["costs"], failed_source_cost_history=bundle["failed_source_history"],
        previous_failed_source_cost_history=bundle["previous_failed_source_history"],
        ledger_before_sha256=safe["digest"](plan["ledger_raw"]),
        ledger_after_sha256=safe["digest"](ledger_after), ledger_entries=6591,
        foundation_intake_sha256=plan["foundation_intake_sha256"],
        reused_import_closure=plan["reused_import_closure"],
        all_foundation_outputs_unchanged=True, archived_ledger_installed=False,
        acceptance_inferred=False, ledger_modified=False, new_replay_entries=0,
        compiler_or_checker_executed=False,
        cost_policy="Carry all six actual object compilation costs from their three original runs into first official replay; retain current and previous failed-source costs and the earliest interrupted timeout separately.")
    safe["atomic_write"](temp, REPORT, safe["json_bytes"](receipt), None)
    print("Six genuine unreplayed objects restored;42 outputs exact;143 foundations and the saved ledger unchanged.")


if __name__ == "__main__":
    main()
