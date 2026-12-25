"""Adopt two disjoint, actually accepted cohorts over the unchanged143 foundation.
Only the original accepted compact outputs are installed. Original6591,6597 and6599
ledger bytes remain evidence; the6605 map is explicitly composed from their entries.
This program invokes no Lean compiler/checker and generates no acceptance key.
"""
from __future__ import annotations
import hashlib, json, os, re, runpy, sys
from pathlib import Path

BASE_SHA256 = "ef5d879ecf97b786fc2a8ac2291ff855a3fd40c5a9402feb700af393d60ad823"
LEDGER = ".lake/kernel-replay-ok.json"
COHORT_ORDER = ("light6", "priority8")
EXPECTED_COUNTS = {
    "original_foundations": 143, "accepted_additions": 14, "objects": 157,
    "output_files": 1099, "original_ledger_entries": 6591,
    "composed_ledger_entries": 6605, "prior_explicit_keys": 106,
    "composed_explicit_keys": 120, "documented_absences": 7,
}
IDENTITY_FIELDS = ("actual_object_key", "olean_sha256", "trace_sha256", "source_sha256")
COMPACT_NAMES = {"artifact-source.json", "cache-files.json", "cache-binding.json",
    "cohorts.json", "lake.tar.zst", "resource-monitor.json", "source_manifest.json",
    "verification.json"}
RAW_NAMES = COMPACT_NAMES - {"lake.tar.zst"} | {"artifact.json", "prebuild-verification.json"}


def need(value, message):
    if not value:
        raise RuntimeError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical_json(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=False) + "\n").encode()


def validate_inputs(value):
    need(value["schema"] == "p196-disjoint-accepted14-foundation157-inputs-v1"
         and value["counts"] == EXPECTED_COUNTS and set(value["cohorts"]) == set(COHORT_ORDER),
         "Disjoint accepted14 foundation157 scope differs")
    need(set(value["union_files"]) == {"COMPOSED_LEDGER.json", "OBJECT_INVENTORY.json",
         "OBJECT_RESOURCES.json", "OUTPUT_FILES.json"}, "Union file set differs")
    selected = set()
    for name, expected in (("light6", (6, 5, 1, 54)), ("priority8", (8, 6, 2, 58))):
        row = value["cohorts"][name]
        count, reused, builds, closure = expected
        need(row["counts"] == {"selected": count, "projects": count, "endpoints": 11,
             "prebuild": builds, "reused": reused, "foundation": 143,
             "output_files": 7 * count, "original_ledger_entries": 6591,
             "ledger_entries": 6591 + count, "required_import_closure": closure},
             "Original selected/reused/prebuild counts differ")
        modules = set(row["modules"])
        need(len(modules) == count and not selected.intersection(modules)
             and set(row["actual_selected_keys"]) == modules
             and len(row["projects"]) == count and len(row["source_files"]) == count
             and len(row["registry_files"]) == count and set(row["files"]) == RAW_NAMES,
             "Original selected cohort overlaps or lacks exact files")
        need(row["whole_workflow_conclusion"] == "success"
             and row["canonical_status"] == "passed" and row["run_attempt"] == 1
             and type(row["run_id"]) is int and type(row["job_id"]) is int
             and all(re.fullmatch(r"[0-9a-f]{40}", row[key]) for key in
                     ("source_commit", "receipt_commit", "receipt_tree"))
             and row["branch"].startswith("ci/"), "Original successful identity differs")
        selected.update(modules)
    need(len(selected) == 14 and len(value["canonical_sources"]) == 14
         and len(value["canonical_registries"]) == 14
         and len(value["canonical_reports"]) == 14, "Accepted14 canonical union differs")
    need(value["policies"]["actual_ledger_composed_not_a_single_archived_ledger"] is True
         and value["policies"]["all_original_byte_ledgers_retained"] is True,
         "Do not relabel the composed ledger as one original saved ledger")
    return selected


def runtime():
    root = Path(os.environ["GATE_ROOT"])
    gate = runpy.run_path(str(root / "gate/gate.py"))
    cfg, root = gate["settings"]()
    need(gate["sha"](root / "gate/foundation31.py") == BASE_SHA256,
         "Unchanged original143 restorer differs")
    base = runpy.run_path(str(root / "gate/foundation31.py"))
    _, _, _, helper, safe, temp = base["runtime"]()
    h = cfg["foundation157"]
    need(gate["check_file"](root / "FOUNDATION157_INPUTS.json",
         cfg["foundation157_inputs"]) == canonical_json(h),
         "Configured foundation157 input packet differs")
    selected = validate_inputs(h)
    need(len(cfg["expected_existing143_sha256"]) == 143
         and len(cfg["expected_existing157_sha256"]) == 157
         and set(cfg["expected_existing157_sha256"])
             == set(cfg["expected_existing143_sha256"]) | selected
         and not set(cfg["expected_existing143_sha256"]).intersection(selected),
         "Current foundation source union differs")
    return cfg, root, gate, helper, safe, temp, base, h


def load_union(cfg, root, gate, safe, h):
    names = {"COMPOSED_LEDGER.json": "ledger", "OBJECT_INVENTORY.json": "objects",
             "OBJECT_RESOURCES.json": "resources", "OUTPUT_FILES.json": "outputs"}
    result = {}
    for name, key in names.items():
        pin = h["union_files"][name]
        safe["checked_parts"](pin["path"])
        need(pin["path"] == "foundation157/" + name, "Unexpected union data path")
        raw = gate["check_file"](root / pin["path"], pin)
        result[key] = safe["json_data"](raw)
        result[key + "_raw"] = raw
    for name, key in (("OBJECT_INVENTORY.json", "inventory"),
                      ("OBJECT_RESOURCES.json", "resources"),
                      ("LEDGER.json", "ledger")):
        p = h["original143"][key]
        raw = gate["check_file"](root / "foundation157/original143" / name, p)
        result["old_" + key] = safe["json_data"](raw)
        result["old_" + key + "_raw"] = raw
    need(len(result["old_inventory"]) == len(result["old_resources"]) == 143
         and len(result["old_ledger"]) == 6591
         and set(result["objects"]) == set(result["resources"])
             == set(cfg["expected_existing157_sha256"])
         and len(result["outputs"]) == 1099 and len(result["ledger"]) == 6605,
         "Union or original143 data scope differs")
    need(set(result["outputs"]) == {p for m in result["objects"] for p in gate["outputs"](m)}
         and LEDGER not in result["outputs"], "Union seven-output coverage differs")
    for module, old in result["old_inventory"].items():
        need(result["objects"][module] == old
             and result["resources"][module] == result["old_resources"][module],
             "Original143 object or historical cost record changed")
    for module, obj in result["objects"].items():
        row = result["resources"][module]
        need(obj["source_sha256"] == cfg["expected_existing157_sha256"][module]
             and row["actual_object_key"] == obj["actual_object_key"]
             and gate["numeric_cost"](row["known_same_object_compile_replay_seconds"]),
             "Union object/source/resource identity differs")
    return result


def actual_workflow(cfg, cohort, helper, gate):
    prefix = "/repos/" + cfg["repository"]
    run = helper["api"](prefix + "/actions/runs/" + str(cohort["run_id"]))
    need((run["head_sha"], run["head_branch"], run["status"], run["conclusion"],
          run["run_attempt"], run["event"], run["path"].split("@", 1)[0])
         == (cohort["source_commit"], cohort["branch"], "completed", "success", 1,
             "push", cohort["workflow"]), "Original whole native workflow did not succeed")
    jobs = helper["api"](prefix + "/actions/runs/" + str(cohort["run_id"])
                         + "/jobs?per_page=100")["jobs"]
    matching = [j for j in jobs if j["id"] == cohort["job_id"]]
    need(len(matching) == 1 and matching[0]["status"] == "completed"
         and matching[0]["conclusion"] == "success", "Original native job differs")
    published = helper["api"](prefix + "/git/commits/" + cohort["receipt_commit"])
    need([p["sha"] for p in published["parents"]] == [cohort["source_commit"]]
         and published["tree"]["sha"] == cohort["receipt_tree"]
         and published["author"]["name"] == "github-actions[bot]",
         "Original successful publication is not its exact direct source child")
    gate["fetch_commit"](cohort["receipt_commit"])
    for name, pin in cohort["files"].items():
        raw = gate["git_file"](cohort["receipt_commit"], cohort["report"] + "/" + name)
        need(raw is not None and len(raw) == pin["bytes"] and digest(raw) == pin["sha256"],
             "Original published native receipt differs")
    return {"source_commit": cohort["source_commit"], "receipt_commit": cohort["receipt_commit"],
            "run_id": cohort["run_id"], "job_id": cohort["job_id"],
            "whole_workflow_conclusion": "success", "publication_is_direct_child": True}


def materialize():
    cfg, root, gate, helper, safe, temp, base, h = runtime()
    load_union(cfg, root, gate, safe, h)
    for name in COHORT_ORDER:
        c = h["cohorts"][name]
        retained = c["retained"]
        gate["fetch_commit"](retained["commit"])
        directory = temp / ("w20-foundation157-" + name)
        need(not directory.is_symlink(), "Accepted-cohort directory redirects")
        directory.mkdir(exist_ok=True)
        need(directory.resolve() == directory and not (directory / "MATERIALIZED.json").exists(),
             "Accepted compact payload already materialized or redirected")
        manifest_raw = base["retained_bytes"](retained["commit"], retained["root"],
                                              retained["manifest"], safe)
        manifest = safe["json_data"](manifest_raw)
        need(manifest["status"] == "ORIGINAL_SUCCESS_BYTES_RETAINED_AND_COMPACT_AUTHENTICATED"
             and manifest["compact_authentication_passed"] is True
             and manifest["original_source_commit"] == c["source_commit"]
             and manifest["original_receipt_commit"] == c["receipt_commit"]
             and manifest["original_run_id"] == c["run_id"]
             and manifest["full_closure_inner_opened"] is False,
             "Original retained success custody differs")
        base["store_exact"](directory, "RETENTION.json", manifest_raw, safe)
        for filename, pin in retained["files"].items():
            need({k: pin[k] for k in ("git_blob", "bytes", "sha256")}
                 == manifest["files"][pin["path"]], "Retained metadata pin differs")
            raw = base["retained_bytes"](retained["commit"], retained["root"], pin, safe)
            base["store_exact"](directory, filename, raw, safe)
        packed_raw = base["retained_bytes"](retained["commit"], retained["root"],
                                            retained["archive"], safe)
        packed = base["zip_members"](packed_raw, retained["archive"], safe)
        need(set(packed) == COMPACT_NAMES, "Original compact ZIP member set differs")
        base["store_exact"](temp, "w20-foundation157-" + name + "-accepted.zip",
                            packed_raw, safe)
        for filename, pin in c["files"].items():
            need({k: pin[k] for k in ("git_blob", "bytes", "sha256")}
                 == manifest["files"][pin["path"]], "Published record retention pin differs")
            raw = base["retained_bytes"](retained["commit"], retained["root"], pin, safe)
            if filename in packed:
                need(packed[filename] == raw, "Original compact and publication bytes differ")
            base["store_exact"](directory, "raw/" + filename, raw, safe)
        source = safe["json_data"](packed["artifact-source.json"])
        need(len(packed["lake.tar.zst"]) == source["archive_bytes"]
             and digest(packed["lake.tar.zst"]) == source["archive_sha256"],
             "Original compact compressed bytes differ")
        base["store_exact"](directory, "lake.tar.zst", packed["lake.tar.zst"], safe)
        cache = base["manifest"](safe["json_data"](packed["cache-files.json"]), c["modules"],
                                  c["counts"]["output_files"] + 1, False, safe)
        payload = base["scan_archive"](directory / "lake.tar.zst", cache, safe)
        for path, raw in payload.items():
            base["store_exact"](directory, "payload/" + path, raw, safe)
        workflow = actual_workflow(cfg, c, helper, gate)
        base["store_exact"](directory, "ACTUAL_WORKFLOW.json", canonical_json(workflow), safe)
        marker = {"schema": 1, "source_commit": os.environ["GITHUB_SHA"],
                  "inputs_sha256": os.environ["INPUTS_SHA256"],
                  "original_source_commit": c["source_commit"],
                  "archive": retained["archive"], "file_count": len(payload),
                  "compact_inner_passes": 1, "full_closure_inner_opened": False}
        base["store_exact"](directory, "MATERIALIZED.json", canonical_json(marker), safe)
    print("Both original accepted compact payloads materialized once; full149/151 archives untouched.")


def read_cohort(name, c, gate, safe, temp):
    directory = temp / ("w20-foundation157-" + name)
    marker = safe["json_data"](safe["read_regular"](directory, "MATERIALIZED.json"))
    need(marker["source_commit"] == os.environ["GITHUB_SHA"]
         and marker["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and marker["original_source_commit"] == c["source_commit"]
         and marker["archive"] == c["retained"]["archive"]
         and marker["compact_inner_passes"] == 1
         and marker["full_closure_inner_opened"] is False,
         "Current-source compact materialization binding differs")
    raw = {}
    for filename, pin in c["files"].items():
        data = safe["read_regular"](directory, "raw/" + filename)
        safe["check_pin"](data, pin, "Original accepted receipt")
        raw[filename] = data
    metadata = {}
    for filename, pin in c["retained"]["files"].items():
        data = safe["read_regular"](directory, filename)
        safe["check_pin"](data, pin, "Original retained metadata")
        metadata[filename] = safe["json_data"](data)
    cache = safe["json_data"](raw["cache-files.json"])
    payload = {}
    for path, pin in cache["files"].items():
        data = safe["read_regular"](directory, "payload/" + path)
        safe["check_pin"](data, pin, "Original accepted payload")
        payload[path] = data
    need(marker["file_count"] == len(payload) == c["counts"]["output_files"] + 1,
         "Materialized original payload count differs")
    workflow = safe["json_data"](safe["read_regular"](directory, "ACTUAL_WORKFLOW.json"))
    need(workflow == {"source_commit": c["source_commit"], "receipt_commit": c["receipt_commit"],
                     "run_id": c["run_id"], "job_id": c["job_id"],
                     "whole_workflow_conclusion": "success", "publication_is_direct_child": True},
         "Original actual workflow binding differs")
    return raw, metadata, payload


def validate_cohort(cfg, c, raw, metadata, payload, union, gate, safe, base):
    receipt, binding, source, resource, prebuild, src = [
        safe["json_data"](raw[n]) for n in ("verification.json", "cache-binding.json",
        "artifact-source.json", "resource-monitor.json", "prebuild-verification.json",
        "source_manifest.json")]
    modules = set(c["modules"])
    allowed = {"Classical.choice", "Quot.sound", "propext"}
    need(receipt["source_commit"] == c["source_commit"] and receipt["status"] == "passed"
         and receipt["errors"] == [] and set(receipt["requested_build_modules"]) == modules
         and set(receipt["requested_audit_projects"]) == set(c["projects"])
         and set(receipt["allowed_axioms"]) == set(cfg["allowed_axioms"]) == allowed,
         "Original canonical selected scope or status differs")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        need(receipt["phases"][phase]["status"] == "passed"
             and not receipt["phases"][phase].get("errors", []), "Original canonical phase failed")
    replay = receipt["phases"]["kernel_replay"]
    keys = replay["accepted_module_keys"]
    need(replay["module_count"] == replay["requested_replay_count"] == len(modules)
         and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
         and replay["errors"] == [] and keys == c["actual_selected_keys"],
         "Original first official selected replay differs")
    endpoints = []
    need(set(receipt["endpoint_audits"]) == set(c["projects"]), "Original audit project scope differs")
    for project, record in c["projects"].items():
        audit = receipt["endpoint_audits"][project]
        need(set(audit["requested"]) == set(audit["observed_axioms"]) == set(record["endpoints"])
             and all(set(xs) <= allowed for xs in audit["observed_axioms"].values()),
             "Original exact endpoint/axiom audit differs")
        endpoints.extend(audit["requested"])
    need(len(endpoints) == len(set(endpoints)) == 11, "Original11 endpoint count differs")
    toolchain = Path("lean/lean-toolchain").read_text().strip()
    need(receipt["toolchain"] == toolchain
         and receipt["verification_script_sha256"] == gate["sha"]("tools/verify.py")
         and receipt["verification_support_sha256"]["lean_source.py"] == gate["sha"]("tools/lean_source.py"),
         "Original canonical toolchain or unchanged verifier/parser differs")
    need(source["source_commit"] == c["source_commit"] and source["run_id"] == c["run_id"]
         and source["run_attempt"] == 1 and source["branch"] == c["branch"]
         and source["status"] == "accepted-canonical-build-artifact"
         and set(source["objects"]) == modules
         and binding["source_commit"] == src["source_commit"] == c["source_commit"]
         and binding["projects"] == c["projects"]
         and binding["all106_prior_selected_keys_preserved"] is True
         and binding["all143_foundation_objects_preserved"] is True
         and binding["no_ledger_keys_synthesized"] is True, "Original source or continuity differs")
    for path, pin in c["source_files"].items():
        current = gate["check_file"](path, pin)
        module = gate["module_name"](path)
        need(src["source_files"][path]["sha256"] == pin["sha256"]
             and receipt["source_modules_sha256"][module] == pin["sha256"]
             and gate["git_file"](c["receipt_commit"], path) == current,
             "Actual accepted source bytes changed")
    for path, pin in c["registry_files"].items():
        gate["check_file"](path, pin)
    for project, record in c["projects"].items():
        need(gate["read_json"]("lean/registry.d/" + project + ".json") == {project: record},
             "Actual accepted registry changed")
    for module, fingerprint in cfg["expected_existing143_sha256"].items():
        need(binding["current_import_closure_sha256"][module] == fingerprint
             and receipt["source_modules_sha256"][module] == fingerprint,
             "Original143 source closure differs")
    need(resource["source_commit"] == c["source_commit"] and resource["status"] == "passed"
         and resource["canonical_returncode"] == resource["driver_returncode"]
             == resource["actual_canonical_returncode"] == 0
         and resource["canonical_was_started"] is True and resource["violations"] == []
         and resource["memory_limit_bytes"] == 6442450944
         and resource["invocation_limit_seconds"] == resource["module_limit_seconds"] == 1200
         and resource["monitor_sha256"] == resource["original_monitor_sha256"]
             == cfg["support_files"]["gate/resource_monitor.py"]["sha256"]
         and resource["scope_driver_sha256"] == c["prebuild_driver_sha256"]
         and resource["scope_adapter_sha256"] == c["resource_scope_adapter_sha256"]
         and resource["original_monitor_file_unchanged"] is True
         and resource["original_resource_observation_and_termination_core_unchanged"] is True
         and resource["driver_receipt_sha256"] == digest(raw["prebuild-verification.json"])
         and binding["resource_receipt_sha256"] == digest(raw["resource-monitor.json"]),
         "Original continuous resource binding differs")
    need(prebuild["status"] == "CANONICAL_RETURNED_ZERO" and prebuild["phase"] == "complete"
         and prebuild["source_commit"] == c["source_commit"]
         and prebuild["canonical_started"] is True and prebuild["canonical_returncode"] == 0
         and prebuild["prebuild_target_count"] == c["counts"]["prebuild"]
         and prebuild["preserved_foundation_count"] == 143
         and prebuild["preserved_unreplayed_count"] == c["counts"]["reused"]
         and prebuild["errors"] == [] and prebuild["all_preserved_outputs_unchanged"] is True
         and prebuild["canonical_selected_outputs_unchanged"] is True
         and binding["prebuild_receipt_sha256"] == digest(raw["prebuild-verification.json"]),
         "Original prebuild/unchanged output contract differs")
    invocations = resource["invocations"]
    need(not any(i.get("module") in cfg["expected_existing143_sha256"] for i in invocations),
         "An original foundation was invoked in the native cohort")
    need(len([i for i in invocations if i.get("module") in modules and i["kind"] == "compile"])
             == c["counts"]["prebuild"]
         and len([i for i in invocations if i.get("module") in modules and i["kind"] == "replay"])
             == c["counts"]["selected"], "Original native invocation scope differs")
    auth = metadata["AUTHENTICATION.json"]
    need(auth["status"] == "PASS_COMPACT_SELECTED_BYTES_LEDGER_AND_INHERITED_FOUNDATION_METADATA"
         and auth["source_commit"] == c["source_commit"] and auth["receipt_commit"] == c["receipt_commit"]
         and auth["run_id"] == c["run_id"] and auth["job_id"] == c["job_id"]
         and auth["actual_selected_keys"] == keys
         and auth["selected_object_keys_recomputed_from_original_bytes"] is True
         and auth["selected_compact_inner_passes"] == 1
         and auth["full_closure_inner_opened"] is False
         and auth["prior143_resource_records_preserved_exactly"] is True,
         "Original retained byte authentication differs")
    cache = base["manifest"](safe["json_data"](raw["cache-files.json"]), modules,
                              c["counts"]["output_files"] + 1, False, safe)
    need(set(payload) == set(cache["files"]), "Original accepted payload union differs")
    compact = metadata["COMPACT_FILE_AUTHENTICATION.json"]
    need(set(compact["actual_inner_files"]) == set(payload)
         and compact["new_canonical_entries"] == keys, "Retained compact identities differ")
    for path, data in payload.items():
        safe["check_pin"](data, cache["files"][path], path)
        safe["check_pin"](data, compact["actual_inner_files"][path], path)
        if path != LEDGER:
            safe["check_pin"](data, union["outputs"][path], "Exact union output")
    safe["check_pin"](payload[LEDGER], c["retained"]["files"]["actual-ledger.json"],
                      "Original actual cohort ledger")
    ledger = safe["ledger_data"](payload[LEDGER])
    old = union["old_ledger"]
    need(len(ledger) == c["counts"]["ledger_entries"]
         and set(ledger) - set(old) == modules
         and all(ledger.get(m) == key for m, key in old.items())
         and all(ledger.get(m) == key for m, key in keys.items()),
         "Original saved ledger extension differs")
    need(metadata["actual-ledger.json"] == ledger, "Retained actual ledger bytes parse differently")
    need(set(auth["documented_absences_preserved"]) == set(cfg["accepted31_retained"]["unselected_without_ledger"])
         and all(m not in ledger for m in auth["documented_absences_preserved"]),
         "Original documented absent entries changed")
    old_inventory = metadata["OBJECT_INVENTORY.json"]
    old_resources = metadata["OBJECT_RESOURCES.json"]
    need(set(old_inventory) == set(old_resources) == set(union["old_inventory"]) | modules
         and all(old_inventory[m] == union["old_inventory"][m]
                 and old_resources[m] == union["old_resources"][m]
                 for m in union["old_inventory"]), "Original143 metadata history changed")
    for module in modules:
        obj = union["objects"][module]
        info = safe["object_info"](payload, module, toolchain)
        need(info["computed_key"] == keys[module] == obj["actual_object_key"]
             and info[".olean"]["sha256"] == obj["olean_sha256"]
             and info[".trace"]["sha256"] == obj["trace_sha256"]
             and old_inventory[module] == obj, "Actual selected object key/bytes differ")
        row = union["resources"][module]
        raw_row = binding["current_object_resource_costs"][module]
        need(old_resources[module] == row
             and all(row.get(k) == v for k, v in raw_row.items())
             and row["actual_accepted_key"] == keys[module]
             and row["actual_object_key"] == keys[module]
             and row["source_sha256"] == obj["source_sha256"]
             and row["olean_sha256"] == obj["olean_sha256"]
             and row["trace_sha256"] == obj["trace_sha256"]
             and row["native_invocations"] == [i for i in invocations
                 if i.get("module") == module and i["kind"] in ("compile", "replay")],
             "Exact selected cumulative resource history or enrichment differs")
        total = row["known_same_object_compile_replay_seconds"]
        need(gate["numeric_cost"](total)
             and total == resource["known_prior_plus_current_module_seconds"][module]
             and row["recognized_current_compile_replay_seconds"]
                 == resource["module_totals_seconds"][module]
             and abs(total - row["recognized_prior_compile_seconds"]
                     - row["recognized_current_compile_replay_seconds"]) <= 1e-9,
             "Actual same-object cost was reset or changed")
    return {"keys": keys, "ledger": ledger, "ledger_raw": payload[LEDGER],
            "payload": {p: v for p, v in payload.items() if p != LEDGER},
            "original_source_commit": c["source_commit"], "original_run_id": c["run_id"]}


def compose_ledgers(old, cohorts):
    need(len(old) == 6591 and set(cohorts) == set(COHORT_ORDER), "Ledger composition scope differs")
    result, selected = dict(old), set()
    for name in COHORT_ORDER:
        row = cohorts[name]
        need(not selected.intersection(row["keys"])
             and not set(old).intersection(row["keys"]), "Composed selected keys overlap")
        need(set(row["ledger"]) == set(old) | set(row["keys"])
             and all(row["ledger"][m] == value for m, value in old.items())
             and all(row["ledger"].get(m) == value for m, value in row["keys"].items()),
             "A composed key is not in its exact original saved ledger")
        result.update(row["keys"])
        selected.update(row["keys"])
    need(len(selected) == 14 and len(result) == 6605, "Composed ledger count differs")
    return result


def authenticate_cohorts():
    cfg, root, gate, helper, safe, temp, base, h = runtime()
    union = load_union(cfg, root, gate, safe, h)
    cohorts = {}
    for name in COHORT_ORDER:
        c = h["cohorts"][name]
        raw, metadata, payload = read_cohort(name, c, gate, safe, temp)
        cohorts[name] = validate_cohort(cfg, c, raw, metadata, payload, union, gate, safe, base)
    composed = compose_ledgers(union["old_ledger"], cohorts)
    need(composed == union["ledger"] and canonical_json(composed) == union["ledger_raw"],
         "Pinned explicit ledger composition differs from the actual originals")
    return union, cohorts


def authenticate():
    cfg, root, gate, helper, safe, temp, base, h = runtime()
    union, cohorts = authenticate_cohorts()
    first_path = temp / "w20-foundation31-intake.json"
    first = gate["read_json"](first_path)
    need(first["schema"] == 1 and first["status"] == "accepted31-and-authenticated-full143-restored"
         and first["source_commit"] == os.environ["GITHUB_SHA"]
         and first["inputs_sha256"] == os.environ["INPUTS_SHA256"]
         and first["helper_sha256"] == BASE_SHA256
         and first["accepted31"] == cfg["accepted31"]
         and first["full_closure_source_count"] == 143
         and first["full_closure_file_count"] == 1002
         and first["installed_output_count"] == 1001
         and first["full_closure_ledger_written"] is True
         and first["ledger_entries_synthesized"] is False
         and first["original_actual_ledger_sha256"] == digest(union["old_ledger_raw"])
         and first["ledger_after_closure_sha256"] == digest(union["old_ledger_raw"]),
         "Exact unchanged143 installation is not available")
    need(set(first["objects"]) == set(union["old_inventory"])
         and set(first["prior_object_resources"]) == set(first["objects"]),
         "Current143 base intake coverage differs")
    for module, obj in first["objects"].items():
        original = union["old_inventory"][module]
        cost = first["prior_object_resources"][module]
        need(all(obj[k] == original[k] for k in IDENTITY_FIELDS)
             and cost["original_cost_record"] == union["old_resources"][module]
             and cost["known_same_object_compile_replay_seconds"]
                 == union["old_resources"][module]["known_same_object_compile_replay_seconds"],
             "Current base wrapper changed original object/history provenance")
    prior_keys = {**first["accepted_prior_module_keys"], **first["accepted_module_keys"]}
    need(len(first["accepted_prior_module_keys"]) == 75
         and len(first["accepted_module_keys"]) == 31 and len(prior_keys) == 106
         and all(union["ledger"].get(m) == k for m, k in prior_keys.items()),
         "Original106 explicit accepted keys differ")
    peers = first["receipt_authenticated_unselected_keys"]
    need(len(peers) == 7 and all(m not in union["ledger"] for m in peers),
         "Seven original ledger absences were inserted")
    output_files = {p: v for p, v in first["old_archive_files"].items() if p != LEDGER}
    need(len(output_files) == 1001
         and all(union["outputs"].get(p) == v for p, v in output_files.items()),
         "Original1001 output identity map differs")
    keys = {}
    for name in COHORT_ORDER:
        keys.update(cohorts[name]["keys"])
    result = {
        "schema": 1, "status": "accepted14-and-authenticated-foundation157-authenticated",
        "source_commit": os.environ["GITHUB_SHA"], "inputs_sha256": os.environ["INPUTS_SHA256"],
        "helper_sha256": gate["sha"](root / "gate/foundation157.py"),
        "base_intake_sha256": gate["sha"](first_path),
        "foundation_input_sha256": gate["sha"](root / "FOUNDATION157_INPUTS.json"),
        "full_closure_source_count": 157, "full_closure_file_count": 1100,
        "objects": union["objects"], "prior_object_resources": union["resources"],
        "accepted_prior_module_keys": prior_keys, "accepted_module_keys": keys,
        "ledger_entries_for_closure": {m: union["ledger"].get(m) for m in union["objects"]},
        "receipt_authenticated_unselected_keys": peers,
        "foundation_output_files": union["outputs"],
        "composed_actual_ledger_entries": 6605,
        "composed_actual_ledger_sha256": digest(union["ledger_raw"]),
        "ledger_composed_from_exact_authenticated_original_entries": True,
        "actual_original_ledgers": h["original_actual_ledgers"],
        "ledger_entries_synthesized": False, "no_ledger_keys_synthesized": True,
        "native_invocations": 0, "compiler_or_checker_executed": False,
        "full149_and151_inner_archives_opened": False,
        "original143_outputs_unchanged": True, "original143_resources_unchanged": True,
        "old143_resource_policy": "Preserve each exact original_cost_record from the unchanged143 helper wrapper, including heterogeneous historical qualifiers.",
        "adoption_order": list(COHORT_ORDER), "selected_cohort_sources": {
            n: h["cohorts"][n]["source_commit"] for n in COHORT_ORDER},
        "failed_source_costs_applied_to_other_objects": False,
    }
    return result, union, cohorts, output_files


def plan():
    cfg, root, gate, helper, safe, temp, base, h = runtime()
    result, _, _, _ = authenticate()
    gate["write_json"](temp / "w20-foundation157-provenance.json", result)
    print("Original143 plus disjoint actually accepted6 and8 authenticated; explicit6605 composition bound.")


def install():
    cfg, root, gate, helper, safe, temp, base, h = runtime()
    result, union, cohorts, old_outputs = authenticate()
    need(gate["read_json"](temp / "w20-foundation157-provenance.json") == result,
         "Source-bound foundation157 plan changed")
    repo = Path.cwd() / "lean"
    before = safe["read_regular"](repo, LEDGER)
    need(before == union["old_ledger_raw"], "Installed original6591 ledger differs")
    for path, pin in old_outputs.items():
        safe["check_pin"](safe["read_regular"](repo, path), pin, "Unchanged143 output")
    installed_first = {}
    for name in COHORT_ORDER:
        row = cohorts[name]
        for path, raw in row["payload"].items():
            need(path in union["outputs"] and path not in old_outputs
                 and path not in installed_first, "Selective adoption overlaps")
            existing = safe["read_regular"](repo, path, missing=True)
            need(existing is None or existing == raw, "Unrelated cached accepted output differs")
            if existing is None:
                safe["atomic_write"](repo, path, raw, existing)
        need(safe["read_regular"](repo, LEDGER) == before, "Output installation wrote a ledger early")
        for path, pin in old_outputs.items():
            safe["check_pin"](safe["read_regular"](repo, path), pin, "Preserved143 output")
        for path, raw in installed_first.items():
            need(safe["read_regular"](repo, path) == raw, "First six outputs changed during eight adoption")
        installed_first.update(row["payload"])
    need(len(installed_first) == 98, "Accepted14 selective output union differs")
    for path, pin in union["outputs"].items():
        safe["check_pin"](safe["read_regular"](repo, path), pin, "Installed157 output")
    toolchain = Path("lean/lean-toolchain").read_text().strip()
    for module, obj in union["objects"].items():
        need(helper["object_key"](module, toolchain) == obj["actual_object_key"],
             "Installed source-bound object key differs")
    safe["atomic_write"](repo, LEDGER, union["ledger_raw"], before)
    need(safe["read_regular"](repo, LEDGER) == union["ledger_raw"], "Composed ledger installation differs")
    base["store_exact"](temp, "w20-foundation157-original143-ledger.json",
                        union["old_ledger_raw"], safe)
    for name in COHORT_ORDER:
        base["store_exact"](temp, "w20-foundation157-" + name + "-original-ledger.json",
                            cohorts[name]["ledger_raw"], safe)
    result.update(status="accepted14-and-authenticated-foundation157-restored",
        installed_output_count=1099, full_closure_ledger_written=True,
        ledger_after_closure_sha256=digest(union["ledger_raw"]),
        first_six_selected_outputs_unchanged_during_eight_adoption=True,
        selected_output_writes_permitted=98, original_ledger_byte_files_preserved=True)
    gate["write_json"](temp / "w20-foundation157-intake.json", result)
    print("All157 genuine objects bound;98 accepted outputs adopted, original143 untouched,6605 explicit saved-entry union.")


if __name__ == "__main__":
    if sys.argv[1:] == ["materialize"]:
        materialize()
    elif sys.argv[1:] == ["plan"]:
        plan()
    elif sys.argv[1:] == ["install"]:
        install()
    else:
        raise SystemExit("usage: foundation157.py materialize | plan | install")
