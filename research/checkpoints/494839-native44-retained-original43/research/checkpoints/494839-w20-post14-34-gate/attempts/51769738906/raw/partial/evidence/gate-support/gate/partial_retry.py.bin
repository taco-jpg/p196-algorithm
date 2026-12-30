#!/usr/bin/env python3
"""Restore six genuine unreplayed next34 objects from retained Git bytes, with no ledger change."""
import importlib.util
import math
import os
import sys
from pathlib import Path

ORIGINAL = "1bcc6b32e5712d811479cd63fb52418d50c7c84e"
STATUS = "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
REPORT = "w20-partial-retry-intake.json"
LEDGER = ".lake/kernel-replay-ok.json"
STAGING = "w20-post14-34-partial-original"
REUSED = {
    "P196.W20ScalarT240.Terminal22FifteenSixFifthBound",
    "P196.W20ScalarT240.Terminal24EighteenFourthBound",
    "P196.W20ScalarT240.Terminal25LargeThirdFourthGate",
    "P196.W20ScalarT240.Terminal25TenSevenFifthGate",
    "P196.W20ScalarT240.Terminal28ThirdLowerBound",
    "P196.W20ScalarT240.Terminal29SixteenEightZeroCut",
}
FAILED = {"P196.W20ScalarT240.Terminal34SevenSixteenBounds"}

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
    selected = {p[5:-5].replace("/", ".") for p in cfg["source_files"]}
    expected_counts = dict(selected_modules=34, projects=34, endpoints=44,
        foundation_modules=157, reused_unreplayed_modules=6, preserved_modules=163,
        preserved_outputs=1141, prebuild_modules=28,
        expected_canonical_first_replays=34, expected_final_ledger_entries=6639)
    need(value["schema"] == "p196-post14-34-one-source-repair-map-v1"
         and value["source_changes_ready"] is True
         and value["proof_acceptance_inferred"] is False
         and value["original_source_commit"] == ORIGINAL
         and value["original_canonical_status"] == "not-invoked"
         and value["original_prebuild_status"] == "prebuilding"
         and value["original_ledger_entries"] == 6605
         and len(value["replacements"]) == len(revisions) == 1
         and set(revisions) == FAILED and not set(revisions) & REUSED
         and len(value["selected_modules"]) == len(selected) == 34
         and set(value["selected_modules"]) == selected
         and len(value["reused_unreplayed_modules"]) == 6
         and set(value["reused_unreplayed_modules"]) == REUSED
         and len(value["prebuild_modules"]) == 28
         and set(value["prebuild_modules"]) == selected - REUSED
         and value["counts"] == expected_counts,
         "Reviewed repair/reuse scope differs")
    for module, row in revisions.items():
        path = "lean/" + module.replace(".", "/") + ".lean"
        need(row["path"] == path and row["successor"] == cfg["source_files"][path]
             and row["public_statements_public_proof_bodies_imports_options_unchanged"] is True,
             "Reviewed replacement does not bind the selected current source")
    return value, revisions


def retained_plan(pins):
    result = {}
    for name, p in pins["raw_pins"].items():
        result["files/" + name] = p
    for name, p in pins["selected_copies"].items():
        result["members/" + name] = p
    result["members/" + LEDGER] = pins["ledger"]
    for name, p in pins["records"].items():
        result["records/" + name] = p
    need(len(result) == len(pins["raw_pins"]) + 42 + 1 + len(pins["records"]),
         "Retained materialization paths overlap")
    return result


def materialize():
    cfg, root, gate, foundation, safe, temp = runtime()
    pins = cfg["partial_retry"]
    gate["fetch_commit"](pins["retention_commit"])
    raw = foundation.retained_bytes(pins["retention_commit"], pins["retention_root"],
                                    pins["retention_manifest"], safe)
    manifest = safe["json_data"](raw)
    need(manifest["original_source_commit"] == ORIGINAL
         and manifest["original_run_id"] == 51757534685
         and manifest["original_job_id"] == 160004742143
         and manifest["retention_root"] == pins["retention_root"]
         and len(manifest["files"]) == 514,
         "Permanent original retention binding differs")
    foundation.store_exact(temp, STAGING + "/RETENTION.json", raw, safe)
    plan = retained_plan(pins)
    for name, p in plan.items():
        safe["checked_parts"](name)
        need(p["path"] in manifest["files"]
             and all(manifest["files"][p["path"]][k] == p[k]
                     for k in ("bytes", "sha256", "git_blob")),
             "Requested retained bytes differ from the immutable original file map")
        data = foundation.retained_bytes(pins["retention_commit"], pins["retention_root"], p, safe)
        foundation.store_exact(temp, STAGING + "/" + name, data, safe)
    record = dict(schema="p196-post14-34-selected-git-bytes-materialized-v1",
        source_commit=os.environ["GITHUB_SHA"], inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        retention_commit=pins["retention_commit"], retention_manifest=pins["retention_manifest"],
        materialized_file_count=len(plan), selected_output_count=42,
        original_zip_read=False, original_inner_archive_read=False, cache_installed=False)
    foundation.store_exact(temp, STAGING + "/MATERIALIZED.json", safe["json_bytes"](record), safe)
    print("Exact retained original records and42 selected Git byte copies materialized; no archive opened.")


def read_materialized(cfg, safe, temp):
    pins = cfg["partial_retry"]
    marker = safe["json_data"](safe["read_regular"](temp, STAGING + "/MATERIALIZED.json"))
    need(marker["schema"] == "p196-post14-34-selected-git-bytes-materialized-v1"
         and marker["source_commit"] == os.environ["GITHUB_SHA"]
         and marker["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and marker["helper_sha256"] == cfg["support_files"]["gate/partial_retry.py"]["sha256"]
         and marker["retention_commit"] == pins["retention_commit"]
         and marker["retention_manifest"] == pins["retention_manifest"]
         and marker["materialized_file_count"] == len(retained_plan(pins))
         and marker["selected_output_count"] == 42
         and marker["original_zip_read"] is False
         and marker["original_inner_archive_read"] is False
         and marker["cache_installed"] is False, "Current materialized-byte binding differs")
    raw = safe["read_regular"](temp, STAGING + "/RETENTION.json")
    safe["check_pin"](raw, pins["retention_manifest"], "Original retention manifest")
    result = dict(files={}, members={}, records={}, manifest=safe["json_data"](raw))
    for name, p in retained_plan(pins).items():
        raw = safe["read_regular"](temp, STAGING + "/" + name)
        safe["check_pin"](raw, p, name)
        group, relative = name.split("/", 1)
        result[group][relative] = raw
    return result


def union_records(cfg, safe):
    result = {}
    for filename, key in (("OBJECT_INVENTORY.json", "objects"),
                          ("OBJECT_RESOURCES.json", "resources"),
                          ("OUTPUT_FILES.json", "outputs"),
                          ("COMPOSED_LEDGER.json", "ledger")):
        p = cfg["foundation157"]["union_files"][filename]
        need(p["path"] == "foundation157/" + filename, "Unexpected foundation union path")
        raw = safe["read_regular"](Path.cwd(), str(Path(cfg["gate_root"]) / p["path"]))
        safe["check_pin"](raw, p, filename)
        result[key] = safe["json_data"](raw)
        result[key + "_raw"] = raw
    need(set(result["objects"]) == set(result["resources"])
             == set(cfg["expected_existing157_sha256"])
         and len(result["objects"]) == 157 and len(result["outputs"]) == 1099
         and len(safe["ledger_data"](result["ledger_raw"])) == 6605,
         "Current authentic157 union scope differs")
    return result


def authenticate(raw, pins, cfg, revisions, foundation, safe, temp):
    need((pins["schema"], pins["status"], pins["source_commit"], pins["run_id"],
          pins["job_id"], pins["run_attempt"], pins["artifact_id"]) ==
         ("p196-post14-34-six-unreplayed-input-v1", STATUS, ORIGINAL,
          51757534685, 160004742143, 1, 17838775948), "Original failed run identity differs")
    need(len(pins["reuse_modules"]) == 6 and set(pins["reuse_modules"]) == REUSED
         and pins["no_original_archive_read"] is True
         and pins["restore_route"] == "retained-exact-selected-git-byte-copies",
         "Selective six-object route differs")
    files, members = raw["files"], raw["members"]
    need(set(files) == set(pins["raw_pins"])
         and set(raw["records"]) == set(pins["records"])
         and set(members) == set(pins["selected_copies"]) | {LEDGER},
         "Materialized retained-byte inventory differs")
    for name, p in pins["raw_pins"].items():
        safe["check_pin"](files[name], p, name)
    for name, p in pins["records"].items():
        safe["check_pin"](raw["records"][name], p, name)
    records = {name: safe["json_data"](value) for name, value in raw["records"].items()}
    auth = records["AUTHENTICATION.json"]
    need(auth["schema"] == "p196-post14-34-six-unreplayed-original-authentication-v1"
         and auth["status"] == "ORIGINAL_SIX_UNREPLAYED_OBJECTS_AUTHENTICATED_NOT_ACCEPTANCE"
         and auth["source_commit"] == ORIGINAL and auth["original_run_id"] == 51757534685
         and auth["original_job_id"] == 160004742143
         and len(auth["new_successful_objects"]) == 6 and set(auth["new_successful_objects"]) == REUSED
         and auth["new_authenticated_output_count"] == 42
         and auth["authenticated_object_count_after_intake"] == 163
         and auth["new_selected_ledger_keys"] == []
         and auth["acceptance_inferred"] is False and auth["canonical_started"] is False,
         "Actual original authentication scope differs")
    meta = safe["json_data"](files["artifact-source.json"])
    need(meta["status"] == STATUS and meta["source_commit"] == ORIGINAL
         and meta["acceptance_inferred"] is False and meta["ledger_modified"] is False,
         "Original unaccepted partial label differs")
    env = meta["environment"]
    need((env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"], env["GITHUB_SHA"],
          env["CANONICAL_OUTCOME"]) == ("51757534685", "1", ORIGINAL, "failure"),
         "Original Actions run binding differs")
    need(len(files) == 265 and len(meta["preserved_files"]) == 264
         and set(files) == set(meta["preserved_files"]) | {"artifact-source.json"}
         and "lake.tar.zst" not in files, "Original retained outer inventory differs")
    for name, p in meta["preserved_files"].items():
        safe["check_pin"](files[name], p, name)
    cache = safe["json_data"](files["cache-files.json"])
    need(cache["schema"] == 1 and cache["status"] == STATUS
         and cache["archive_kind"] == "partial-import-closure-builds-and-actual-ledger"
         and cache["ledger"] == LEDGER and len(cache["files"]) == 1142,
         "Exact original inner metadata differs")
    old = safe["json_data"](files["evidence/INPUTS.json"])
    binding = safe["json_data"](files["evidence/w20-downstream-input-binding.json"])
    bound = safe["json_data"](files["evidence/w20-downstream-cache-binding.json"])
    receipt = safe["json_data"](files["evidence/w20-prebuild-verification.json"])
    resource = safe["json_data"](files["evidence/w20-resource-monitor.json"])
    old_intake = safe["json_data"](files["evidence/w20-foundation157-intake.json"])
    closure = old["preservation_import_closure_sha256"]
    selected = {p[5:-5].replace("/", ".") for p in old["source_files"]}
    foundations = set(cfg["expected_existing157_sha256"])
    union = union_records(cfg, safe)
    need(len(selected) == 34 and selected == {p[5:-5].replace("/", ".") for p in cfg["source_files"]}
         and len(closure) == 191 and set(closure) == foundations | selected
         and len(foundations) == 157 and foundations.isdisjoint(selected)
         and closure == pins["original_source_hashes"] == meta["current_import_closure_sha256"]
             == binding["current_import_closure_sha256"] == bound["current_import_closure_sha256"]
         and set(cache["modules"]) == set(closure), "Original selected/foundation/source scope differs")
    need(binding["source_commit"] == bound["source_commit"] == ORIGINAL
         and binding["inputs_sha256"] == bound["inputs_sha256"] == meta["inputs_sha256"]
             == safe["digest"](files["evidence/INPUTS.json"])
         and old["expected_existing157_sha256"] == cfg["expected_existing157_sha256"]
         and bound["authenticated_foundation_objects"] == old_intake["objects"] == union["objects"]
         and bound["prior_object_resources"] == old_intake["prior_object_resources"] == union["resources"],
         "Original source/input/foundation binding differs")
    need(receipt["source_commit"] == ORIGINAL and receipt["status"] == "prebuilding"
         and receipt["canonical_started"] is False and receipt["canonical_returncode"] is None
         and receipt["mathematical_acceptance_inferred"] is False
         and receipt["prebuild_ledger_modified"] is False
         and receipt["replay_keys_written_by_driver"] is False
         and "evidence/w20-downstream-verification.json" not in files,
         "Unexpected canonical invocation or fabricated completed receipt")
    rows = {x["module"]: x for x in receipt["rows"]}
    need(len(rows) == len(receipt["rows"]) == 6 and set(rows) == REUSED
         and all(x["status"] == "built-unreplayed" and x["returncode"] == 0
                 and x["capture"]["full_capture"] is True for x in rows.values())
         and receipt["errors"] == []
         and receipt["module_states"] == {m: "built-unreplayed" for m in REUSED}
         and receipt["all_selected_modules_fresh"] is True
         and receipt["prebuild_target_count"] == 34
         and receipt["preserved_foundation_count"] == 157
         and receipt["preserved_unreplayed_count"] == 0,
         "Actual interrupted six-completed-row state differs")
    failed = records["FAILED_SOURCE_HISTORY.json"]
    need(set(revisions) == {failed["module"]} == FAILED
         and failed == pins["failed_source_cost_history"][failed["module"]]
         and failed["status"] == "TIMED_OUT_INTERRUPTED_NO_ACCEPTANCE"
         and failed["source_commit"] == ORIGINAL and failed["run_id"] == 51757534685
         and failed["job_id"] == 160004742143
         and failed["source"] == revisions[failed["module"]]["original"]
         and failed["budget_reset"] is False and failed["acceptance_inferred"] is False
         and failed["failed_module_object_adopted"] is False
         and failed["failed_module_declared_output_files"] == {},
         "Immutable failed-source history differs")
    active = receipt["active_target"]
    need(active == failed["raw_active_target"] and active["module"] in FAILED
         and active["status"] == "running" and active["capture"]["full_capture"] is False
         and active["capture"]["returncode"] is None
         and failed["raw_prebuild_status"] == receipt["status"]
         and failed["raw_prebuild_errors"] == receipt["errors"],
         "Interrupted active target was changed or promoted to a completed result")
    need(resource["source_commit"] == ORIGINAL and resource["status"] == "failed"
         and resource["canonical_returncode"] == resource["driver_returncode"] == 1
         and resource["actual_canonical_returncode"] is None and resource["canonical_was_started"] is False
         and resource["replay_ledger_modified_by_monitor"] is False
         and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
         and resource["memory_limit_bytes"] == 6442450944
         and resource["violations"] == failed["resource_violations"]
         and resource["termination"] == failed["termination"]
         and len(resource["violations"]) == 1
         and resource["violations"][0]["kind"] == "invocation_wall_limit"
         and resource["violations"][0]["target"] in FAILED,
         "Original timeout/resource boundary differs")
    need(resource["monitor_sha256"] == old["support_files"]["gate/resource_monitor.py"]["sha256"]
         and resource["scope_adapter_sha256"] == old["support_files"]["gate/prebuild_monitor.py"]["sha256"]
         and resource["scope_driver_sha256"] == old["support_files"]["gate/prebuild_verify.py"]["sha256"]
         and resource["driver_receipt_sha256"] == safe["digest"](files["evidence/w20-prebuild-verification.json"]),
         "Original monitor/driver/command binding differs")
    bind_original_command(old, receipt, resource)
    need(resource["prior_foundation_object_resources"] == receipt["prior_foundation_object_resources"]
             == bound["prior_object_resources"]
         and resource["prior_unreplayed_object_resources"] == receipt["prior_unreplayed_object_resources"] == {},
         "Original foundation histories differ")
    compiled = REUSED | FAILED
    need(len(resource["invocations"]) == 7 and set(resource["module_totals_seconds"]) == compiled
         and {x["module"] for x in resource["invocations"]} == compiled
         and all(x["kind"] == "compile" for x in resource["invocations"]),
         "Unexpected original native invocation or replay")
    for module in compiled:
        native = [x for x in resource["invocations"] if x["module"] == module]
        seconds = resource["module_totals_seconds"][module]
        need(len(native) == 1 and type(seconds) in (int, float) and math.isfinite(seconds)
             and seconds >= 0 and native[0]["elapsed_seconds"] == seconds,
             "Actual original native cost differs")
        if module in REUSED:
            cost(seconds)
        else:
            need(seconds == failed["observed_compile_seconds"] == 1200.234251417
                 and native[0] == failed["original_invocation"],
                 "Actual timed-out source cost differs")
    ledger_raw = members[LEDGER]
    safe["check_pin"](ledger_raw, pins["ledger"], "Original actual serialized ledger")
    ledger = safe["ledger_data"](ledger_raw)
    need(len(ledger) == 6605 and selected.isdisjoint(ledger)
         and ledger_raw == union["ledger_raw"] == files["evidence/w20-foundation157-prebuild-ledger.json"]
         and safe["digest"](ledger_raw) == receipt["ledger_before_sha256"] == bound["prebuild_ledger_sha256"],
         "Untouched original composed ledger differs")
    available = foundations | REUSED
    exact_declared = {LEDGER}
    for module, fingerprint in closure.items():
        name = "sources/lean/" + module.replace(".", "/") + ".lean"
        need(safe["digest"](files[name]) == fingerprint, "Original retained source differs")
        expected = outputs(module) if module in available else set()
        need(set(cache["modules"][module]) == expected, "Original module output inventory differs")
        exact_declared |= expected
    need(set(cache["files"]) == exact_declared and len(available) == 163,
         "Unexpected original declared output or missing metadata")
    foundation_outputs = set().union(*(outputs(m) for m in foundations))
    expected_outputs = set().union(*(outputs(m) for m in REUSED))
    need(len(expected_outputs) == 42 and set(pins["output_files"]) == set(pins["selected_copies"]) == expected_outputs
         and set(members) == expected_outputs | {LEDGER}
         and len(foundation_outputs) == 1099
         and set(bound["foundation_output_files"]) == set(union["outputs"]) == foundation_outputs,
         "Selective output or foundation metadata scope differs")
    for name in foundation_outputs:
        need(all(cache["files"][name][k] == bound["foundation_output_files"][name][k]
                 == union["outputs"][name][k] for k in ("bytes", "sha256")),
             "Original157 declared output fingerprint differs")
    toolchain = files["evidence/lean-toolchain"].decode().strip()
    objects, costs = {}, {}
    originals = records["NEW_OBJECTS.json"]
    need(originals == pins["authenticated_original_objects"]
         and records["NEW_OBJECT_RESOURCES.json"] == pins["prior_object_resources"]
         and records["NEW_OUTPUT_FILES.json"] ==
             {"lean/" + name: p for name, p in pins["output_files"].items()},
         "Authenticated original six-object records differ")
    for module in sorted(REUSED):
        info = safe["object_info"](members, module, toolchain)
        obj = dict(actual_object_key=info["computed_key"], olean_sha256=info[".olean"]["sha256"],
                   trace_sha256=info[".trace"]["sha256"], source_sha256=closure[module])
        need(all(originals[module][k] == v for k, v in obj.items())
             and originals[module]["source_git_blob"] ==
                 old["source_files"]["lean/" + module.replace(".", "/") + ".lean"]["git_blob"],
             "Six actual retained object identities differ")
        objects[module] = obj
        seconds = cost(resource["module_totals_seconds"][module])
        row = pins["prior_object_resources"][module]
        resource_pin = {k: pins["raw_pins"]["evidence/w20-resource-monitor.json"][k]
                        for k in ("bytes", "sha256", "git_blob")}
        need(all(row[k] == v for k, v in obj.items())
             and row["compile_replay_seconds"] == row["known_same_object_compile_replay_seconds"] == seconds
             and row["raw_resource"] == resource_pin and row["original_source_commit"] == ORIGINAL
             and row["original_run_id"] == 51757534685 and row["original_job_id"] == 160004742143
             and row["official_replay_performed"] is False and row["accepted"] is False
             and row["prior_costs_replaced"] is False and row["failed_source_costs_applied"] is False
             and row["original_invocation"] == next(x for x in resource["invocations"] if x["module"] == module)
             and seconds == resource["known_prior_plus_current_module_seconds"][module],
             "Original actual same-object cost identity differs")
        costs[module] = row
        for stream in ("stdout", "stderr"):
            name = "evidence/w20-prebuild-logs/" + module + "." + stream + ".log"
            safe["check_pin"](files[name], rows[module]["capture"][stream], name)
    need(objects == pins["objects"] and set(costs) == REUSED,
         "Selective object scope differs")
    for name, p in pins["output_files"].items():
        need(all(p[k] == cache["files"][name][k] for k in ("bytes", "sha256")),
             "Pinned selective output metadata differs")
        safe["check_pin"](members[name], p, name)
    merged_objects = dict(union["objects"])
    merged_objects.update(originals)
    merged_costs = dict(union["resources"])
    merged_costs.update(costs)
    need(records["OBJECT_INVENTORY.json"] == merged_objects
         and records["OBJECT_RESOURCES.json"] == merged_costs,
         "Full163 original inventory or heterogeneous cost history differs")
    graph = safe["json_data"](files["evidence/gate-support/SOURCE_IDENTITY.json"])["imports"]
    need(set(graph) == set(closure), "Pinned original191-source graph differs")
    return dict(files=files, members=members, cache=cache, closure=closure, old=old,
        bound=bound, receipt=receipt, resource=resource, ledger_raw=ledger_raw, union=union,
        toolchain=toolchain, objects=objects, costs=costs, selected=selected, imports=graph,
        failed_source_history={failed["module"]: failed},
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
            safe["check_pin"](old, revisions[module]["original"], "Original timed-out source")
            safe["check_pin"](current, revisions[module]["successor"], "Reviewed proof-only repair")
        else:
            need(current == old, "An unchanged source differs: " + module)
        need(safe["digest"](current) == cfg["preservation_import_closure_sha256"][module],
             "Current source closure fingerprint differs")
    seen, todo = set(), list(REUSED)
    while todo:
        module = todo.pop()
        if module == "Std" or module in seen:
            continue
        need(module in bundle["closure"] and module not in revisions,
             "A reused object depends on a repaired source")
        seen.add(module)
        todo.extend(bundle["imports"][module])
    need(safe["read_regular"](repo, "lean/lean-toolchain") == bundle["files"]["evidence/lean-toolchain"],
         "Pinned toolchain differs")
    for path, fingerprint in [("tools/verify.py", bundle["protected_files_sha256"]["tools/verify.py"]),
        ("tools/lean_source.py", bundle["protected_files_sha256"]["tools/lean_source.py"])]:
        need(gate["sha"](path) == fingerprint, "Protected verification tool differs")
    ledger_raw = safe["read_regular"](repo / "lean", LEDGER)
    need(ledger_raw == bundle["ledger_raw"], "Current actual serialized ledger differs")
    intake_raw = safe["read_regular"](temp, "w20-foundation157-intake.json")
    intake = safe["json_data"](intake_raw)
    need(intake["status"] == "accepted14-and-authenticated-foundation157-restored"
         and intake["source_commit"] == os.environ["GITHUB_SHA"]
         and intake["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and intake["composed_actual_ledger_sha256"] == intake["ledger_after_closure_sha256"]
             == safe["digest"](ledger_raw)
         and intake["composed_actual_ledger_entries"] == 6605
         and intake["installed_output_count"] == 1099
         and intake["objects"] == bundle["union"]["objects"]
         and intake["prior_object_resources"] == bundle["union"]["resources"]
         and intake["foundation_output_files"] == bundle["union"]["outputs"]
         and intake["original143_outputs_unchanged"] is True
         and intake["original143_resources_unchanged"] is True
         and intake["first_six_selected_outputs_unchanged_during_eight_adoption"] is True,
         "Selective restore must follow this source's authentic foundation157 intake")
    for name, p in bundle["union"]["outputs"].items():
        safe["check_pin"](safe["read_regular"](repo / "lean", name), p,
                          "Current genuine157 output before selective restore")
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
    raw = read_materialized(cfg, safe, temp)
    bundle = authenticate(raw, pins, cfg, revisions, foundation, safe, temp)
    plan = bind_current(cfg, root, gate, safe, temp, bundle, revisions)
    for name, original in [
        ("w20-partial-retry-prior-resource.json", "evidence/w20-resource-monitor.json"),
        ("w20-partial-retry-prior-prebuild.json", "evidence/w20-prebuild-verification.json")]:
        foundation.store_exact(temp, name, bundle["files"][original], safe)
    foundation.store_exact(temp, "w20-partial-retry-failed-source-history.json",
                           raw["records"]["FAILED_SOURCE_HISTORY.json"], safe)
    actions = install_outputs(repo, pins, bundle, plan, safe)
    for name, p in bundle["union"]["outputs"].items():
        safe["check_pin"](safe["read_regular"](repo / "lean", name), p,
                          "Current genuine157 output after selective restore")
    ledger_after = safe["read_regular"](repo / "lean", LEDGER)
    need(ledger_after == plan["ledger_raw"], "Ledger changed after selective restore")
    receipt = dict(
        schema="p196-post14-34-six-unreplayed-intake-v1",
        status="UNACCEPTED_SIX_OBJECTS_RESTORED",
        source_commit=os.environ["GITHUB_SHA"], inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        original_source_commit=ORIGINAL, original_run_id=pins["run_id"],
        original_job_id=pins["job_id"], original_canonical_status="not-invoked",
        original_prebuild_status="prebuilding",
        retention_commit=pins["retention_commit"], raw_evidence=pins["raw_pins"],
        original_authentication=pins["records"]["AUTHENTICATION.json"],
        original_interrupted_receipt_preserved=True,
        original_zip_read=False, original_inner_archive_read=False,
        repair_map=cfg["repair_map"],
        objects=installed_objects(repo, bundle, safe),
        output_files={"lean/" + name: p for name, p in pins["output_files"].items()},
        archive_output_files=pins["output_files"],
        outputs={"lean/" + name: action for name, action in actions.items()},
        restored_module_count=6, installed_output_count=42, restored_output_count=42,
        prior_object_resources=bundle["costs"], failed_source_cost_history=bundle["failed_source_history"],
        ledger_before_sha256=safe["digest"](plan["ledger_raw"]),
        ledger_after_sha256=safe["digest"](ledger_after), ledger_entries=6605,
        foundation_intake_sha256=plan["foundation_intake_sha256"],
        reused_import_closure=plan["reused_import_closure"],
        existing_original_import_graph_reused=True, new_parser_execution=False,
        all_foundation_outputs_unchanged=True, archived_ledger_installed=False,
        acceptance_inferred=False, ledger_modified=False, new_replay_entries=0,
        compiler_or_checker_executed=False,
        cost_policy="Carry all six actual original object compilation costs into their first official replay; retain the old timed-out source cost separately. The changed source uses unchanged normal limits.")
    safe["atomic_write"](temp, REPORT, safe["json_bytes"](receipt), None)
    print("Six genuine unreplayed objects restored from42 retained byte copies;157 foundations and6605 ledger entries unchanged.")


if __name__ == "__main__":
    main()
