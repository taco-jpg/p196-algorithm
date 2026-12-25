#!/usr/bin/env python3
"""Restore thirty-three genuine unreplayed next34 objects from four exact Git custody origins."""
import importlib.util
import math
import os
import sys
from pathlib import Path

ORIGINAL = "576eb99ee028459eeb21fe38e5268fd9391ec326"
PRIOR_ORIGINAL = "7fe18e844f532f5917da686b2b1002b6ef3e1a58"
EARLIER_ORIGINAL = "4d575a8547af9ac8229f9999c1359855ca7b16c1"
EARLIEST_ORIGINAL = "1bcc6b32e5712d811479cd63fb52418d50c7c84e"
STATUS = "UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
REPORT = "w20-partial-retry-intake.json"
LEDGER = ".lake/kernel-replay-ok.json"
STAGING = "w20-post14-34-partial-original"
EARLIER_REUSED = {
    "P196.W20ScalarT240.Terminal22FifteenSixFifthBound",
    "P196.W20ScalarT240.Terminal24EighteenFourthBound",
    "P196.W20ScalarT240.Terminal25LargeThirdFourthGate",
    "P196.W20ScalarT240.Terminal25TenSevenFifthGate",
    "P196.W20ScalarT240.Terminal28ThirdLowerBound",
    "P196.W20ScalarT240.Terminal29SixteenEightZeroCut",
}
MIDDLE_REUSED = {
    "P196.W20ScalarT240.Terminal25FourteenThirteenEarlier",
    "P196.W20ScalarT240.Terminal29ElevenThirdBound",
    "P196.W20ScalarT240.Terminal30ThirteenHistory",
    "P196.W20ScalarT240.Terminal31EightTenTwelveHistory",
    "P196.W20ScalarT240.Terminal29ElevenThirteenEarlier",
    "P196.W20ScalarT240.Terminal31TenThirdBounds",
    "P196.W20ScalarT240.Terminal31TwelveTwelveFifth",
    "P196.W20ScalarT240.Terminal31ThirdTenEarlier",
    "P196.W20ScalarT240.Terminal31ThirdThirteenEarlier",
    "P196.W20ScalarT240.Terminal28ThirdDomain",
    "P196.W20ScalarT240.Terminal25To28ThirdProfile",
    "P196.W20ScalarT240.Terminal31ThirdTwelveEarlyFourthHistory",
    "P196.W20ScalarT240.Terminal31TwelveTwelveEarlyFifthHistory",
}
RECENT_REUSED = {
    "P196.W20ScalarT240.Terminal34SevenSixteenBounds",
    "P196.W20ScalarT240.Terminal34SixteenThirteenCut",
    "P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenEarlier",
    "P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenMiddleHistory",
    "P196.W20ScalarT240.Terminal31TwelveTwelveSixth",
    "P196.W20ScalarT240.Terminal36SeventeenThreeOneFifteenFourthHistory",
    "P196.W20ScalarT240.Terminal31TenNineFifthHistory",
    "P196.W20ScalarT240.Terminal31TenNineThirteenEarlier",
    "P196.W20ScalarT240.Terminal31TwelveSeventeenFourthCut",
    "P196.W20ScalarT240.Terminal31TenNineThirteenEarlyFifthHistory",
    "P196.W20ScalarT240.Terminal31ThirteenMiddleHistoryTen",
    "P196.W20ScalarT240.Terminal31TenNineThirteenBEarlier",
}
PRIOR_REUSED = EARLIER_REUSED | MIDDLE_REUSED | RECENT_REUSED
NEW_REUSED = {
    "P196.W20ScalarT240.Terminal36ResidualThirtyThreeThreeCut",
    "P196.W20ScalarT240.Terminal36ResidualTwoHistories",
}
REUSED = PRIOR_REUSED | NEW_REUSED
FAILED = {
    "P196.W20ScalarT240.Terminal31TwelveTwelveUpstreamFourteen",
}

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
    safe["check_pin"](raw, p, "single active upstream-repair map")
    need(raw == gate["git_file"](os.environ["GITHUB_SHA"], p["path"]),
         "Repair map differs from current Git bytes")
    value = safe["json_data"](raw)
    revisions = {r["module"]: r for r in value["replacements"]}
    selected = {p[5:-5].replace("/", ".") for p in cfg["source_files"]}
    expected_counts = dict(selected_modules=34, projects=34, endpoints=44,
        foundation_modules=157, reused_unreplayed_modules=33, preserved_modules=190,
        preserved_outputs=1330, prebuild_modules=1,
        expected_canonical_first_replays=34, expected_final_ledger_entries=6639)
    need(value["schema"] == "p196-post14-34-one-upstream-source-repair-map-v1"
         and value["source_changes_ready"] is True
         and value["proof_acceptance_inferred"] is False
         and value["original_source_commit"] == ORIGINAL
         and value["original_canonical_status"] == "not-invoked"
         and value["original_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and value["original_ledger_entries"] == 6605
         and value["previous_repair_map"] == cfg["previous_repair_map"]
         and value["earlier_repair_map"] == cfg["earlier_repair_map"]
         and value["oldest_repair_map"] == cfg["oldest_repair_map"]
         and len(value["replacements"]) == len(revisions) == 1
         and set(revisions) == FAILED and not set(revisions) & REUSED
         and len(value["selected_modules"]) == len(selected) == 34
         and set(value["selected_modules"]) == selected
         and len(value["reused_unreplayed_modules"]) == 33
         and set(value["reused_unreplayed_modules"]) == REUSED
         and len(value["prebuild_modules"]) == 1
         and set(value["prebuild_modules"]) == selected - REUSED
         and value["counts"] == expected_counts,
         "Reviewed repair/reuse scope differs")
    for module, row in revisions.items():
        path = "lean/" + module.replace(".", "/") + ".lean"
        need(row["path"] == path and row["successor"] == cfg["source_files"][path]
             and row["public_statements_imports_options_unchanged"] is True,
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
    need(len(result) == len(pins["raw_pins"]) + 231 + 1 + len(pins["records"]),
         "Retained materialization paths overlap")
    return result

def materialize():
    cfg, root, gate, foundation, safe, temp = runtime()
    pins = cfg["partial_retry"]
    prior, earlier, earliest = pins["prior_retention"], pins["earlier_retention"], pins["earliest_retention"]
    origins = {
        "current": dict(commit=pins["retention_commit"], root=pins["retention_root"],
                        manifest=pins["retention_manifest"], source=ORIGINAL,
                        run_id=51787931614, job_id=160102310899,
                        count=pins["counts"]["retention_manifest_files"]),
        "prior": dict(commit=prior["commit"], root=prior["root"], manifest=prior["manifest"],
                      source=PRIOR_ORIGINAL, run_id=51777016586, job_id=160067409596,
                      count=655),
        "earlier": dict(commit=earlier["commit"], root=earlier["root"], manifest=earlier["manifest"],
                        source=EARLIER_ORIGINAL, run_id=51769738906, job_id=160043974554,
                        count=655),
        "earliest": dict(commit=earliest["commit"], root=earliest["root"], manifest=earliest["manifest"],
                         source=EARLIEST_ORIGINAL, run_id=51757534685, job_id=160004742143,
                         count=514)}
    manifests = {}
    for label, origin in origins.items():
        gate["fetch_commit"](origin["commit"])
        raw = foundation.retained_bytes(origin["commit"], origin["root"], origin["manifest"], safe)
        manifest = safe["json_data"](raw)
        need(manifest["original_source_commit"] == origin["source"]
             and manifest["original_run_id"] == origin["run_id"]
             and manifest["original_job_id"] == origin["job_id"]
             and manifest["retention_root"] == origin["root"]
             and len(manifest["files"]) == origin["count"],
             "Permanent original retention binding differs")
        manifests[label] = manifest
        name = {"current": "RETENTION.json", "prior": "PRIOR_RETENTION.json",
                "earlier": "EARLIER_RETENTION.json", "earliest": "EARLIEST_RETENTION.json"}[label]
        foundation.store_exact(temp, STAGING + "/" + name, raw, safe)
    plan = retained_plan(pins)
    inherited = {"prior": RECENT_REUSED, "earlier": MIDDLE_REUSED, "earliest": EARLIER_REUSED}
    inherited_names = {label: {"members/" + name for module in cohort for name in outputs(module)}
                       for label, cohort in inherited.items()}
    need(tuple(len(inherited_names[label]) for label in ("prior", "earlier", "earliest"))
             == (84, 91, 42)
         and len(set().union(*inherited_names.values())) == 217,
         "Inherited84/91/42 byte-copy scopes overlap or differ")
    for label, names in inherited_names.items():
        need({name for name, p in plan.items() if p.get("origin", "current") == label} == names,
             "Only the exact inherited selected byte copies may use prior custody")
    for name, p in plan.items():
        safe["checked_parts"](name)
        label = p.get("origin", "current")
        need(label in origins, "Unknown retained-byte custody origin")
        origin, manifest = origins[label], manifests[label]
        need(p["path"] in manifest["files"]
             and all(manifest["files"][p["path"]][k] == p[k]
                     for k in ("bytes", "sha256", "git_blob")),
             "Requested retained bytes differ from their immutable original file map")
        data = foundation.retained_bytes(origin["commit"], origin["root"], p, safe)
        foundation.store_exact(temp, STAGING + "/" + name, data, safe)
    record = dict(schema="p196-post14-34-selected-git-bytes-materialized-v1",
        source_commit=os.environ["GITHUB_SHA"], inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        retention_commit=pins["retention_commit"], retention_manifest=pins["retention_manifest"],
        prior_retention_commit=prior["commit"], prior_retention_manifest=prior["manifest"],
        earlier_retention_commit=earlier["commit"], earlier_retention_manifest=earlier["manifest"],
        earliest_retention_commit=earliest["commit"], earliest_retention_manifest=earliest["manifest"],
        materialized_file_count=len(plan), selected_output_count=231,
        prior_selected_output_count=217, new_selected_output_count=14,
        earliest_selected_output_count=42, middle_selected_output_count=91,
        recent_selected_output_count=84,
        original_zip_read=False, original_inner_archive_read=False, cache_installed=False)
    foundation.store_exact(temp, STAGING + "/MATERIALIZED.json", safe["json_bytes"](record), safe)
    print("Exact original records and231 selected Git byte copies materialized from their four custody origins.")

def read_materialized(cfg, safe, temp):
    pins = cfg["partial_retry"]
    marker = safe["json_data"](safe["read_regular"](temp, STAGING + "/MATERIALIZED.json"))
    need(marker["schema"] == "p196-post14-34-selected-git-bytes-materialized-v1"
         and marker["source_commit"] == os.environ["GITHUB_SHA"]
         and marker["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and marker["helper_sha256"] == cfg["support_files"]["gate/partial_retry.py"]["sha256"]
         and marker["retention_commit"] == pins["retention_commit"]
         and marker["retention_manifest"] == pins["retention_manifest"]
         and marker["prior_retention_commit"] == pins["prior_retention"]["commit"]
         and marker["prior_retention_manifest"] == pins["prior_retention"]["manifest"]
         and marker["earlier_retention_commit"] == pins["earlier_retention"]["commit"]
         and marker["earlier_retention_manifest"] == pins["earlier_retention"]["manifest"]
         and marker["earliest_retention_commit"] == pins["earliest_retention"]["commit"]
         and marker["earliest_retention_manifest"] == pins["earliest_retention"]["manifest"]
         and marker["materialized_file_count"] == len(retained_plan(pins))
         and marker["selected_output_count"] == 231
         and marker["prior_selected_output_count"] == 217
         and marker["new_selected_output_count"] == 14
         and marker["earliest_selected_output_count"] == 42
         and marker["middle_selected_output_count"] == 91
         and marker["recent_selected_output_count"] == 84
         and marker["original_zip_read"] is False
         and marker["original_inner_archive_read"] is False
         and marker["cache_installed"] is False, "Current materialized-byte binding differs")
    raw = safe["read_regular"](temp, STAGING + "/RETENTION.json")
    safe["check_pin"](raw, pins["retention_manifest"], "Current original retention manifest")
    prior_raw = safe["read_regular"](temp, STAGING + "/PRIOR_RETENTION.json")
    safe["check_pin"](prior_raw, pins["prior_retention"]["manifest"], "Prior original retention manifest")
    earlier_raw = safe["read_regular"](temp, STAGING + "/EARLIER_RETENTION.json")
    safe["check_pin"](earlier_raw, pins["earlier_retention"]["manifest"], "Earlier original retention manifest")
    earliest_raw = safe["read_regular"](temp, STAGING + "/EARLIEST_RETENTION.json")
    safe["check_pin"](earliest_raw, pins["earliest_retention"]["manifest"], "Earliest original retention manifest")
    result = dict(files={}, members={}, records={}, manifest=safe["json_data"](raw),
                  prior_manifest=safe["json_data"](prior_raw),
                  earlier_manifest=safe["json_data"](earlier_raw),
                  earliest_manifest=safe["json_data"](earliest_raw))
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
         ("p196-post14-34-thirtythree-unreplayed-input-v1", STATUS, ORIGINAL,
          51787931614, 160102310899, 1, 17850146848), "Original failed retry identity differs")
    need(len(pins["reuse_modules"]) == 33 and set(pins["reuse_modules"]) == REUSED
         and len(pins["earlier_reuse_modules"]) == 6 and set(pins["earlier_reuse_modules"]) == EARLIER_REUSED
         and len(pins["middle_reuse_modules"]) == 13 and set(pins["middle_reuse_modules"]) == MIDDLE_REUSED
         and len(pins["recent_reuse_modules"]) == 12 and set(pins["recent_reuse_modules"]) == RECENT_REUSED
         and len(pins["prior_reuse_modules"]) == 31 and set(pins["prior_reuse_modules"]) == PRIOR_REUSED
         and len(pins["new_reuse_modules"]) == 2 and set(pins["new_reuse_modules"]) == NEW_REUSED
         and pins["no_original_archive_read"] is True
         and pins["restore_route"] == "retained-exact-selected-git-byte-copies",
         "Selective thirty-three-object route differs")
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
    need(auth["schema"] == "p196-post14-34-two-new-original-authentication-v1"
         and auth["status"] == "ORIGINAL_TWO_NEW_UNREPLAYED_OBJECTS_AUTHENTICATED_NOT_ACCEPTANCE"
         and auth["source_commit"] == ORIGINAL and auth["original_run_id"] == 51787931614
         and auth["original_job_id"] == 160102310899
         and len(auth["new_successful_objects"]) == 2
         and set(auth["new_successful_objects"]) == NEW_REUSED
         and auth["new_authenticated_output_count"] == 14
         and auth["authenticated_object_count_after_intake"] == 190
         and auth["unreplayed_object_count"] == 33
         and auth["all188_original_resource_histories_unchanged"] is True
         and auth["all31_prior_unreplayed_resources_unchanged"] is True
         and auth["prior_timeout_record_preserved_exactly"] is True
         and auth["actual_hosted_fixture_count"] == 81
         and auth["new_selected_ledger_keys"] == []
         and auth["acceptance_inferred"] is False and auth["canonical_started"] is False,
         "Actual retry authentication scope differs")
    meta = safe["json_data"](files["artifact-source.json"])
    need(meta["status"] == STATUS and meta["source_commit"] == ORIGINAL
         and meta["acceptance_inferred"] is False and meta["ledger_modified"] is False,
         "Original unaccepted partial label differs")
    env = meta["environment"]
    need((env["GITHUB_RUN_ID"], env["GITHUB_RUN_ATTEMPT"], env["GITHUB_SHA"],
          env["CANONICAL_OUTCOME"]) == ("51787931614", "1", ORIGINAL, "failure"),
         "Original Actions run binding differs")
    need(len(files) == pins["counts"]["original_raw_files"]
         and len(meta["preserved_files"]) == len(files) - 1
         and set(files) == set(meta["preserved_files"]) | {"artifact-source.json"}
         and "lake.tar.zst" not in files, "Original retained outer inventory differs")
    for name, p in meta["preserved_files"].items():
        safe["check_pin"](files[name], p, name)
    cache = safe["json_data"](files["cache-files.json"])
    need(cache["schema"] == 1 and cache["status"] == STATUS
         and cache["archive_kind"] == "partial-import-closure-builds-and-actual-ledger"
         and cache["ledger"] == LEDGER
         and len(cache["files"]) == pins["counts"]["original_inner_files"],
         "Exact original inner metadata differs")
    old = safe["json_data"](files["evidence/INPUTS.json"])
    binding = safe["json_data"](files["evidence/w20-downstream-input-binding.json"])
    bound = safe["json_data"](files["evidence/w20-downstream-cache-binding.json"])
    receipt = safe["json_data"](files["evidence/w20-prebuild-verification.json"])
    resource = safe["json_data"](files["evidence/w20-resource-monitor.json"])
    old_intake = safe["json_data"](files["evidence/w20-foundation157-intake.json"])
    partial = safe["json_data"](files["evidence/w20-partial-retry-intake.json"])
    prior_resource = safe["json_data"](files["evidence/w20-partial-retry-prior-resource.json"])
    prior_prebuild = safe["json_data"](files["evidence/w20-partial-retry-prior-prebuild.json"])
    earlier_resource = safe["json_data"](files["evidence/w20-partial-retry-earlier-resource.json"])
    earlier_prebuild = safe["json_data"](files["evidence/w20-partial-retry-earlier-prebuild.json"])
    earliest_resource = safe["json_data"](files["evidence/w20-partial-retry-oldest-resource.json"])
    earliest_prebuild = safe["json_data"](files["evidence/w20-partial-retry-oldest-prebuild.json"])
    prior_objects = records["prior188/UNREPLAYED_OBJECTS.json"]
    prior_costs = records["prior188/UNREPLAYED_OBJECT_RESOURCES.json"]
    prior_outputs = records["prior188/UNREPLAYED_OUTPUT_FILES.json"]
    prior_failed = records["prior188/FAILED_SOURCE_HISTORY.json"]
    earlier_failed = safe["json_data"](files["evidence/w20-partial-retry-earlier-failed-source-history.json"])
    earliest_failed = safe["json_data"](files["evidence/w20-partial-retry-oldest-failed-source-history.json"])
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
    need(set(prior_objects) == set(prior_costs) == PRIOR_REUSED and len(prior_outputs) == 217
         and all(records["prior188/OBJECT_INVENTORY.json"][m] == union["objects"][m]
                 and records["prior188/OBJECT_RESOURCES.json"][m] == union["resources"][m]
                 for m in foundations)
         and all(records["prior188/OBJECT_INVENTORY.json"][m] == prior_objects[m]
                 and records["prior188/OBJECT_RESOURCES.json"][m] == prior_costs[m]
                 for m in PRIOR_REUSED), "Earlier188 object and resource records differ")
    prior_minimal = {m: {k: prior_objects[m][k] for k in
        ("actual_object_key", "olean_sha256", "trace_sha256", "source_sha256")} for m in PRIOR_REUSED}
    need(partial["schema"] == "p196-post14-34-thirtyone-unreplayed-intake-v1"
         and partial["status"] == "UNACCEPTED_THIRTYONE_OBJECTS_RESTORED"
         and partial["source_commit"] == ORIGINAL
         and partial["original_source_commit"] == PRIOR_ORIGINAL
         and partial["original_prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and partial["original_canonical_status"] == "not-invoked"
         and partial["restored_module_count"] == 31 and partial["installed_output_count"] == 217
         and partial["prior_successful_object_count"] == 19 and partial["current_successful_object_count"] == 12
         and partial["earliest_successful_object_count"] == 6 and partial["middle_successful_object_count"] == 13
         and partial["original_completed_failure_receipt_preserved"] is True
         and partial["prior_interrupted_receipt_preserved"] is True
         and partial["objects"] == bound["unreplayed_reused_objects"] == prior_minimal
         and partial["prior_object_resources"] == bound["prior_unreplayed_object_resources"]
             == receipt["prior_unreplayed_object_resources"]
             == resource["prior_unreplayed_object_resources"] == prior_costs
         and partial["output_files"] == prior_outputs
         and partial["failed_source_cost_history"] == prior_failed == old["partial_retry"]["failed_source_cost_history"]
         and partial["prior_failed_source_cost_history"] == earlier_failed
             == old["partial_retry"]["prior_failed_source_cost_history"]
         and partial["earlier_failed_source_cost_history"] == earliest_failed
             == old["partial_retry"]["earlier_failed_source_cost_history"]
         and partial["helper_sha256"] == old["support_files"]["gate/partial_retry.py"]["sha256"]
         and bound["partial_retry_intake_sha256"] == receipt["partial_retry_intake_sha256"]
             == resource["partial_retry_intake_sha256"]
             == safe["digest"](files["evidence/w20-partial-retry-intake.json"]),
         "Earlier thirty-one-object intake or original costs differ")
    need(receipt["source_commit"] == ORIGINAL
         and receipt["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and receipt["phase"] == "complete" and receipt["active_target"] is None
         and receipt["canonical_started"] is False and receipt["canonical_returncode"] is None
         and receipt["mathematical_acceptance_inferred"] is False
         and receipt["prebuild_ledger_modified"] is False
         and receipt["replay_keys_written_by_driver"] is False
         and receipt["errors"] == []
         and receipt["all_selected_modules_fresh"] is False
         and receipt["prebuild_target_count"] == 3
         and receipt["preserved_foundation_count"] == 157
         and receipt["preserved_unreplayed_count"] == 31
         and set(receipt["preserved_unreplayed_modules"]) == PRIOR_REUSED
         and "canonical_capture" not in receipt
         and "evidence/w20-downstream-verification.json" not in files,
         "Original completed failure receipt differs")
    blocked = selected - REUSED - FAILED
    states = dict.fromkeys(PRIOR_REUSED, "preserved-unreplayed")
    states.update(dict.fromkeys(NEW_REUSED, "built-unreplayed"))
    states.update(dict.fromkeys(FAILED, "prebuild-failed"))
    states.update(dict.fromkeys(blocked, "blocked-not-invoked"))
    rows = {x["module"]: x for x in receipt["rows"]}
    expected_order = [m for layer in old["topological_layers"] for m in layer if m not in PRIOR_REUSED]
    need(len(blocked) == 0 and len(rows) == len(receipt["rows"]) == 3
         and set(rows) == NEW_REUSED | FAILED | blocked
         and [row["module"] for row in receipt["rows"]] == expected_order
         and receipt["module_states"] == states
         and receipt["failed_or_blocked_modules"] == sorted(FAILED | blocked),
         "Actual3-row completed/failed/blocked state differs")
    for module, row in rows.items():
        need(row["status"] == states[module], "Actual original driver state differs")
        if module in blocked:
            need(row["command"] is None and row["returncode"] is None
                 and "capture" not in row and row["blocked_by"]
                 and set(row["blocked_by"]) <= FAILED | blocked,
                 "Blocked target was invoked or lost its dependency reason")
            continue
        capture = row["capture"]
        need(row["command"] == capture["command"] == ["lake", "build", module]
             and row["returncode"] == capture["returncode"]
             and type(row["returncode"]) is int
             and capture["status"] == "returned" and capture["full_capture"] is True
             and ((module in NEW_REUSED and row["returncode"] == 0)
                  or (module in FAILED and row["returncode"] != 0)),
             "Actual complete compiler outcome differs")
        for stream in ("stdout", "stderr"):
            name = "evidence/w20-prebuild-logs/" + module + "." + stream + ".log"
            safe["check_pin"](files[name], capture[stream], name)
            if module in NEW_REUSED:
                text = files[name].decode("utf-8", errors="replace")
                need("declaration uses 'sorry'" not in text and
                     "declaration uses ‘sorry’" not in text, "Successful source reports sorry")
    need(resource["source_commit"] == ORIGINAL and resource["status"] == "failed"
         and resource["canonical_returncode"] == resource["driver_returncode"] == 1
         and resource["actual_canonical_returncode"] is None and resource["canonical_was_started"] is False
         and resource["driver_status"] == receipt["status"]
         and resource["replay_ledger_modified_by_monitor"] is False
         and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
         and resource["memory_limit_bytes"] == 6442450944
         and resource["violations"] == [], "Original resource/canonical boundary differs")
    need(resource["monitor_sha256"] == old["support_files"]["gate/resource_monitor.py"]["sha256"]
         and resource["scope_adapter_sha256"] == old["support_files"]["gate/prebuild_monitor.py"]["sha256"]
         and resource["scope_driver_sha256"] == old["support_files"]["gate/prebuild_verify.py"]["sha256"]
         and resource["driver_receipt_sha256"] == safe["digest"](files["evidence/w20-prebuild-verification.json"]),
         "Original monitor/driver/command binding differs")
    bind_original_command(old, receipt, resource)
    need(resource["prior_foundation_object_resources"] == receipt["prior_foundation_object_resources"]
             == bound["prior_object_resources"], "Original foundation histories differ")
    compiled = NEW_REUSED | FAILED
    need(len(resource["invocations"]) == 3 and set(resource["module_totals_seconds"]) == compiled
         and {x["module"] for x in resource["invocations"]} == compiled
         and all(x["kind"] == "compile" for x in resource["invocations"])
         and resource["auxiliary_totals_seconds"] == {},
         "Unexpected original native invocation or replay")
    for module in compiled:
        native = [x for x in resource["invocations"] if x["module"] == module]
        seconds = resource["module_totals_seconds"][module]
        need(len(native) == 1 and type(seconds) in (int, float) and math.isfinite(seconds)
             and 0 < seconds < 1200 and native[0]["elapsed_seconds"] == seconds
             and native[0]["target_key"] == module and native[0]["samples"] > 0
             and native[0]["max_sampled_virtual_bytes"] <= 6442450944
             and native[0]["max_observed_kernel_vm_peak_bytes"] <= 6442450944,
             "Actual original native cost or fixed limit differs")
    old_totals = {m: r["known_same_object_compile_replay_seconds"] for m, r in union["resources"].items()}
    old_totals.update({m: r["compile_replay_seconds"] for m, r in prior_costs.items()})
    totals = resource["module_totals_seconds"]
    combined = {m: totals.get(m, 0.0) + old_totals.get(m, 0.0) for m in set(totals) | set(old_totals)}
    need(resource["prior_same_object_compile_replay_seconds"] == old_totals
         and resource["known_prior_plus_current_module_seconds"] == combined,
         "Original188 cumulative cost history changed")
    current_failed = records["CURRENT_FAILED_SOURCE_HISTORY.json"]
    history = records["FAILED_SOURCE_HISTORY.json"]
    need(set(current_failed) == set(revisions) == FAILED
         and history == pins["failed_source_cost_history"]
         and history["schema"] == "p196-post14-34-four-attempt-failure-lineage-v1"
         and history["prior_failed_history_preserved_exactly"] is True
         and history["current_source_commit"] == ORIGINAL
         and history["current_run_id"] == 51787931614
         and history["current_failures"] == current_failed
         and history["failed_costs_applied_to_successful_objects"] is False
         and history["budget_reset"] is False and history["acceptance_inferred"] is False
         and all(history["prior_failed_history"][k] == pins["records"]["prior188/FAILED_SOURCE_HISTORY.json"][k]
                 for k in ("bytes", "sha256", "git_blob")),
         "Immutable four-attempt failed-source history differs")
    for module, failed in current_failed.items():
        need(failed["module"] == module and failed["source"] == revisions[module]["original"]
             and failed["status"] == "COMPILER_FAILED_NOT_ACCEPTED"
             and failed["source_commit"] == ORIGINAL and failed["run_id"] == 51787931614
             and failed["job_id"] == 160102310899
             and failed["original_driver_row"] == rows[module]
             and failed["observed_compile_seconds"] == totals[module]
             and failed["original_invocation"] == next(x for x in resource["invocations"] if x["module"] == module)
             and failed["raw_prebuild_status"] == receipt["status"]
             and failed["raw_prebuild_errors"] == receipt["errors"]
             and failed["resource_violations"] == []
             and failed["stream_completeness_claimed"] is True
             and failed["failed_module_object_adopted"] is False
             and failed["canonical_started"] is False and failed["ledger_modified"] is False
             and failed["budget_reset"] is False and failed["acceptance_inferred"] is False,
             "Actual current failed-source history differs")
    completed_histories = (
        ("prior", prior_failed, prior_resource, prior_prebuild, PRIOR_ORIGINAL,
         51777016586, 160067409596, "p196-post14-34-three-attempt-failure-lineage-v1", 2),
        ("earlier", earlier_failed, earlier_resource, earlier_prebuild, EARLIER_ORIGINAL,
         51769738906, 160043974554, "p196-post14-34-two-attempt-failure-lineage-v1", 5))
    for label, failed_history, prior_native, prior_driver, source, run_id, job_id, schema, count in completed_histories:
        need(failed_history == pins[label + "_failed_source_cost_history"]
             and failed_history["schema"] == schema
             and failed_history["current_source_commit"] == source
             and failed_history["current_run_id"] == run_id
             and len(failed_history["current_failures"]) == count
             and failed_history["prior_failed_history_preserved_exactly"] is True
             and failed_history["failed_costs_applied_to_successful_objects"] is False
             and failed_history["budget_reset"] is False and failed_history["acceptance_inferred"] is False
             and prior_native["source_commit"] == prior_driver["source_commit"] == source
             and prior_driver["status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
             and prior_driver["phase"] == "complete" and prior_driver["active_target"] is None
             and prior_driver["errors"] == [] and prior_driver["canonical_started"] is False
             and prior_native["canonical_was_started"] is False
             and prior_native["violations"] == [],
             "Earlier completed failure history or raw state differs")
        prior_rows = {row["module"]: row for row in prior_driver["rows"]}
        for module, failed in failed_history["current_failures"].items():
            safe["check_pin"](files["evidence/w20-partial-retry-" + label + "-resource.json"],
                              failed["raw_resource"], "Earlier original resource")
            safe["check_pin"](files["evidence/w20-partial-retry-" + label + "-prebuild.json"],
                              failed["raw_prebuild"], "Earlier completed prebuild receipt")
            need(failed["source_commit"] == source and failed["run_id"] == run_id
                 and failed["job_id"] == job_id
                 and failed["original_driver_row"] == prior_rows[module]
                 and failed["observed_compile_seconds"] == prior_native["module_totals_seconds"][module]
                 and failed["original_invocation"] == next(x for x in prior_native["invocations"] if x["module"] == module)
                 and failed["failed_module_object_adopted"] is False
                 and failed["budget_reset"] is False and failed["acceptance_inferred"] is False,
                 "Earlier failed-source cost was altered or applied to a later successful object")
    safe["check_pin"](files["evidence/w20-partial-retry-earlier-failed-source-history.json"],
                      prior_failed["prior_failed_history"], "Earlier completed failure history")
    safe["check_pin"](files["evidence/w20-partial-retry-oldest-failed-source-history.json"],
                      earlier_failed["prior_failed_history"], "Earliest interrupted failure history")
    safe["check_pin"](files["evidence/w20-partial-retry-oldest-resource.json"],
                      earliest_failed["raw_resource"], "Earliest original resource")
    safe["check_pin"](files["evidence/w20-partial-retry-oldest-prebuild.json"],
                      earliest_failed["raw_prebuild"], "Earliest interrupted prebuild receipt")
    need(earliest_failed == pins["earliest_failed_source_cost_history"]
         and earliest_resource["source_commit"] == earliest_prebuild["source_commit"] == EARLIEST_ORIGINAL
         and earliest_prebuild["status"] == "prebuilding" and earliest_prebuild["errors"] == []
         and earliest_prebuild["active_target"] == earliest_failed["raw_active_target"]
         and earliest_prebuild["canonical_started"] is False
         and earliest_resource["canonical_was_started"] is False
         and earliest_failed["status"] == "TIMED_OUT_INTERRUPTED_NO_ACCEPTANCE"
         and earliest_failed["observed_compile_seconds"]
             == earliest_resource["module_totals_seconds"][earliest_failed["module"]] == 1200.234251417
         and earliest_failed["resource_violations"] == earliest_resource["violations"]
         and earliest_failed["termination"] == earliest_resource["termination"]
         and earliest_failed["budget_reset"] is False and earliest_failed["acceptance_inferred"] is False,
         "Earliest interrupted timeout was altered or assigned a fresh budget")
    ledger_raw = members[LEDGER]
    safe["check_pin"](ledger_raw, pins["ledger"], "Original actual serialized ledger")
    ledger = safe["ledger_data"](ledger_raw)
    need(len(ledger) == 6605 and selected.isdisjoint(ledger)
         and ledger_raw == union["ledger_raw"] == files["evidence/w20-foundation157-prebuild-ledger.json"]
         and safe["digest"](ledger_raw) == receipt["ledger_before_sha256"] == bound["prebuild_ledger_sha256"]
             == partial["ledger_before_sha256"] == partial["ledger_after_sha256"],
         "Untouched original composed ledger differs")
    available = foundations | REUSED
    exact_declared = {LEDGER}
    for module, fingerprint in closure.items():
        name = "sources/lean/" + module.replace(".", "/") + ".lean"
        need(safe["digest"](files[name]) == fingerprint, "Original retained source differs")
        if module in available:
            expected = outputs(module)
        elif module in FAILED:
            expected = set(current_failed[module]["failed_module_declared_output_files"])
            need(expected <= outputs(module), "Failed source has unrelated declared outputs")
        else:
            expected = set()
        need(set(cache["modules"][module]) == expected, "Original module output inventory differs")
        exact_declared |= expected
    need(set(cache["files"]) == exact_declared and len(available) == 190,
         "Unexpected original declared output or missing metadata")
    foundation_outputs = set().union(*(outputs(m) for m in foundations))
    expected_outputs = set().union(*(outputs(m) for m in REUSED))
    need(len(expected_outputs) == 231
         and set(pins["output_files"]) == set(pins["selected_copies"]) == expected_outputs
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
    originals = records["UNREPLAYED_OBJECTS.json"]
    need(originals == pins["authenticated_original_objects"]
         and records["UNREPLAYED_OBJECT_RESOURCES.json"] == pins["prior_object_resources"]
         and records["UNREPLAYED_OUTPUT_FILES.json"] ==
             {"lean/" + name: p for name, p in pins["output_files"].items()}
         and set(records["NEW_OBJECTS.json"]) == set(records["NEW_OBJECT_RESOURCES.json"]) == NEW_REUSED
         and len(records["NEW_OUTPUT_FILES.json"]) == 14
         and len(prior_outputs) == 217
         and all(originals[m] == prior_objects[m]
                 and pins["prior_object_resources"][m] == prior_costs[m] for m in PRIOR_REUSED)
         and all(originals[m] == records["NEW_OBJECTS.json"][m]
                 and pins["prior_object_resources"][m] == records["NEW_OBJECT_RESOURCES.json"][m]
                 for m in NEW_REUSED)
         and records["UNREPLAYED_OUTPUT_FILES.json"] == dict(prior_outputs, **records["NEW_OUTPUT_FILES.json"]),
         "Authenticated thirty-three-object records or6+13+12+2 cost lineage differ")
    for module in sorted(REUSED):
        info = safe["object_info"](members, module, toolchain)
        obj = dict(actual_object_key=info["computed_key"], olean_sha256=info[".olean"]["sha256"],
                   trace_sha256=info[".trace"]["sha256"], source_sha256=closure[module])
        need(all(originals[module][k] == v for k, v in obj.items())
             and originals[module]["source_git_blob"] ==
                 old["source_files"]["lean/" + module.replace(".", "/") + ".lean"]["git_blob"],
             "Thirty-three actual retained object identities differ")
        objects[module] = obj
        if module in EARLIER_REUSED:
            origin_resource = earliest_resource
            origin_file = "evidence/w20-partial-retry-oldest-resource.json"
            origin_source, origin_run, origin_job = EARLIEST_ORIGINAL, 51757534685, 160004742143
        elif module in MIDDLE_REUSED:
            origin_resource = earlier_resource
            origin_file = "evidence/w20-partial-retry-earlier-resource.json"
            origin_source, origin_run, origin_job = EARLIER_ORIGINAL, 51769738906, 160043974554
        elif module in RECENT_REUSED:
            origin_resource = prior_resource
            origin_file = "evidence/w20-partial-retry-prior-resource.json"
            origin_source, origin_run, origin_job = PRIOR_ORIGINAL, 51777016586, 160067409596
        else:
            origin_resource = resource
            origin_file = "evidence/w20-resource-monitor.json"
            origin_source, origin_run, origin_job = ORIGINAL, 51787931614, 160102310899
        seconds = cost(origin_resource["module_totals_seconds"][module])
        row = pins["prior_object_resources"][module]
        resource_pin = {k: pins["raw_pins"][origin_file][k] for k in ("bytes", "sha256", "git_blob")}
        need(all(row[k] == v for k, v in obj.items())
             and row["compile_replay_seconds"] == row["known_same_object_compile_replay_seconds"] == seconds
             and row["raw_resource"] == resource_pin and row["original_source_commit"] == origin_source
             and row["original_run_id"] == origin_run and row["original_job_id"] == origin_job
             and row["official_replay_performed"] is False and row["accepted"] is False
             and row["prior_costs_replaced"] is False and row["failed_source_costs_applied"] is False
             and row["original_invocation"] == next(x for x in origin_resource["invocations"] if x["module"] == module)
             and seconds == resource["known_prior_plus_current_module_seconds"][module],
             "Original actual same-object cost identity differs")
        costs[module] = row
        if module in NEW_REUSED:
            expected = {"lean/" + name: {k: cache["files"][name][k] for k in ("bytes", "sha256")}
                        for name in outputs(module)}
            need(rows[module]["output_files"] == expected, "Actual successful row outputs differ")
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
         "Full190 original inventory or heterogeneous cost history differs")
    graph = safe["json_data"](files["evidence/gate-support/SOURCE_IDENTITY.json"])["imports"]
    need(set(graph) == set(closure), "Pinned original191-source graph differs")
    return dict(files=files, members=members, cache=cache, closure=closure, old=old,
        bound=bound, receipt=receipt, resource=resource, ledger_raw=ledger_raw, union=union,
        toolchain=toolchain, objects=objects, costs=costs, selected=selected, imports=graph,
        failed_source_history=history, prior_failed_source_history=prior_failed,
        earlier_failed_source_history=earlier_failed, earliest_failed_source_history=earliest_failed,
        prior_resource=prior_resource, prior_prebuild=prior_prebuild,
        earlier_resource=earlier_resource, earlier_prebuild=earlier_prebuild,
        earliest_resource=earliest_resource, earliest_prebuild=earliest_prebuild,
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
        ("w20-partial-retry-prior-prebuild.json", "evidence/w20-prebuild-verification.json"),
        ("w20-partial-retry-earlier-resource.json", "evidence/w20-partial-retry-prior-resource.json"),
        ("w20-partial-retry-earlier-prebuild.json", "evidence/w20-partial-retry-prior-prebuild.json"),
        ("w20-partial-retry-oldest-resource.json", "evidence/w20-partial-retry-earlier-resource.json"),
        ("w20-partial-retry-oldest-prebuild.json", "evidence/w20-partial-retry-earlier-prebuild.json"),
        ("w20-partial-retry-earliest-resource.json", "evidence/w20-partial-retry-oldest-resource.json"),
        ("w20-partial-retry-earliest-prebuild.json", "evidence/w20-partial-retry-oldest-prebuild.json")]:
        foundation.store_exact(temp, name, bundle["files"][original], safe)
    foundation.store_exact(temp, "w20-partial-retry-failed-source-history.json",
                           raw["records"]["FAILED_SOURCE_HISTORY.json"], safe)
    foundation.store_exact(temp, "w20-partial-retry-earlier-failed-source-history.json",
                           raw["records"]["prior188/FAILED_SOURCE_HISTORY.json"], safe)
    foundation.store_exact(temp, "w20-partial-retry-oldest-failed-source-history.json",
                           bundle["files"]["evidence/w20-partial-retry-earlier-failed-source-history.json"], safe)
    foundation.store_exact(temp, "w20-partial-retry-earliest-failed-source-history.json",
                           bundle["files"]["evidence/w20-partial-retry-oldest-failed-source-history.json"], safe)
    actions = install_outputs(repo, pins, bundle, plan, safe)
    for name, p in bundle["union"]["outputs"].items():
        safe["check_pin"](safe["read_regular"](repo / "lean", name), p,
                          "Current genuine157 output after selective restore")
    ledger_after = safe["read_regular"](repo / "lean", LEDGER)
    need(ledger_after == plan["ledger_raw"], "Ledger changed after selective restore")
    receipt = dict(
        schema="p196-post14-34-thirtythree-unreplayed-intake-v1",
        status="UNACCEPTED_THIRTYTHREE_OBJECTS_RESTORED",
        source_commit=os.environ["GITHUB_SHA"], inputs_sha256=os.environ["INPUTS_SHA256"],
        helper_sha256=gate["sha"](root / "gate/partial_retry.py"),
        original_source_commit=ORIGINAL, original_run_id=pins["run_id"],
        original_job_id=pins["job_id"], original_canonical_status="not-invoked",
        original_prebuild_status="PREBUILD_FAILED_CANONICAL_NOT_RUN",
        retention_commit=pins["retention_commit"], raw_evidence=pins["raw_pins"],
        original_authentication=pins["records"]["AUTHENTICATION.json"],
        original_completed_failure_receipt_preserved=True,
        prior_interrupted_receipt_preserved=True,
        prior_retention=pins["prior_retention"], earlier_retention=pins["earlier_retention"],
        earliest_retention=pins["earliest_retention"],
        original_zip_read=False, original_inner_archive_read=False,
        repair_map=cfg["repair_map"],
        objects=installed_objects(repo, bundle, safe),
        output_files={"lean/" + name: p for name, p in pins["output_files"].items()},
        archive_output_files=pins["output_files"],
        outputs={"lean/" + name: action for name, action in actions.items()},
        restored_module_count=33, installed_output_count=231, restored_output_count=231,
        prior_object_resources=bundle["costs"], failed_source_cost_history=bundle["failed_source_history"],
        prior_failed_source_cost_history=bundle["prior_failed_source_history"],
        earlier_failed_source_cost_history=bundle["earlier_failed_source_history"],
        earliest_failed_source_cost_history=bundle["earliest_failed_source_history"],
        prior_successful_object_count=31, current_successful_object_count=2,
        earliest_successful_object_count=6, middle_successful_object_count=13,
        recent_successful_object_count=12,
        ledger_before_sha256=safe["digest"](plan["ledger_raw"]),
        ledger_after_sha256=safe["digest"](ledger_after), ledger_entries=6605,
        foundation_intake_sha256=plan["foundation_intake_sha256"],
        reused_import_closure=plan["reused_import_closure"],
        existing_original_import_graph_reused=True, new_parser_execution=False,
        all_foundation_outputs_unchanged=True, archived_ledger_installed=False,
        acceptance_inferred=False, ledger_modified=False, new_replay_entries=0,
        compiler_or_checker_executed=False,
        cost_policy="Carry the exact6+13+12+2 original object costs into their first official replay. Retain the original timeout, five older source failures, two prior source failures and one current source failure separately; changed sources use unchanged normal limits.")
    safe["atomic_write"](temp, REPORT, safe["json_bytes"](receipt), None)
    print("Thirty-three genuine unreplayed objects restored from231 retained byte copies;157 foundations and6605 ledger entries unchanged.")


if __name__ == "__main__":
    main()
