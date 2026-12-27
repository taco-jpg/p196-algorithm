#!/usr/bin/env python3
"""Independent static validation. No reviewed subject is imported or executed."""
from __future__ import annotations
import ast
import hashlib
import json
import re
from collections import Counter
from pathlib import Path, PurePosixPath

BASE = Path(__file__).resolve().parent.parent
ROOT = BASE / "native636"
OUT = Path(__file__).resolve().parent
OLD = BASE / "native635_reconstructed" / "sealed_author"
CHECKS: list[dict] = []
READS: dict[str, dict] = {}

def identity(data: bytes) -> dict:
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def check(name: str, condition: bool, evidence=None) -> None:
    row = {"name": name, "pass": bool(condition)}
    if evidence is not None:
        row["evidence"] = evidence
    CHECKS.append(row)
    if not condition:
        raise AssertionError(name)

def read(relative: str, root: Path = ROOT) -> bytes:
    p = PurePosixPath(relative)
    if p.is_absolute() or ".." in p.parts or str(p) != relative:
        raise ValueError("Noncanonical review input: " + relative)
    path = root / relative
    data = path.read_bytes()
    READS[str(path)] = identity(data)
    return data

def obj(relative: str, root: Path = ROOT):
    return json.loads(read(relative, root))

def pin(name: str, data: bytes, expected: dict) -> None:
    actual = identity(data)
    keys = [k for k in ("bytes", "sha256", "git_blob") if k in expected]
    check(name, bool(keys) and all(actual[k] == expected[k] for k in keys), actual)

def baseline(relative: str) -> bytes:
    local = ROOT / "preparation" / "baseline" / relative
    return read("preparation/baseline/" + relative) if local.is_file() else read(relative, OLD)

def exact_delta(name: str, old: bytes, new: bytes, record: dict) -> None:
    pin(name + ": baseline identity", old, record["baseline"])
    pin(name + ": current identity", new, record["current"])
    before, after = old.decode().splitlines(keepends=True), new.decode().splitlines(keepends=True)
    last_old = last_new = 0
    for i, hunk in enumerate(record["changes"]):
        a, b = hunk["old_start"], hunk["new_start"]
        x, y = hunk["before"].splitlines(keepends=True), hunk["after"].splitlines(keepends=True)
        check(f"{name}: exact hunk {i + 1}",
              a >= last_old and b >= last_new and before[a:a+len(x)] == x and after[b:b+len(y)] == y)
        last_old, last_new = a + len(x), b + len(y)
    forward, inverse = before[:], after[:]
    for hunk in reversed(record["changes"]):
        a, b = hunk["old_start"], hunk["new_start"]
        x, y = hunk["before"].splitlines(keepends=True), hunk["after"].splitlines(keepends=True)
        forward[a:a+len(x)] = y
        inverse[b:b+len(y)] = x
    check(name + ": whole forward inverse", "".join(forward).encode() == new and "".join(inverse).encode() == old)

def ast_functions(data: bytes):
    text = data.decode()
    tree = ast.parse(text)
    return {n.name: ast.get_source_segment(text, n) for n in tree.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}

def constants(data: bytes):
    tree = ast.parse(data.decode())
    return {n.targets[0].id: ast.literal_eval(n.value) for n in tree.body
            if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)
            and isinstance(n.value, ast.Constant)}

def tuple4(row):
    return {k: row[k] for k in ("module", "imports", "source_sha256", "object_sha256")}

def main() -> None:
    author_bytes = read("COMPLETE_AUTHOR_MAP.json")
    pin("fixed complete author map", author_bytes, {"bytes": 9280419, "sha256": "2b25ddf2ebe7f38820607d001da38373a616105f883adfb617f0738d6ed1fefd"})
    author = json.loads(author_bytes)
    binding_bytes = read("AUTHOR_BINDING.json")
    pin("fixed author binding", binding_bytes, {"bytes": 54490, "sha256": "437c6fc6f35d87def2bd1612a480de7bf2a1997e43266ea2557bf3a9e05657a2"})
    pin("map binding identity", binding_bytes, author["binding_identity"])
    check("map contains complete exact binding", author["binding_text"].encode() == binding_bytes and author["all_file_texts_complete"] is True)
    binding = json.loads(binding_bytes)
    section_keys = {(s, p) for s, files in author["sections"].items() for p in files}
    check("complete 116-file section inventory", len(section_keys) == 116 and section_keys == {(x["section"],x["path"]) for x in binding["files"]})
    total = 0
    for row in binding["files"]:
        rel = row["section"] + "/" + row["path"]
        data = read(rel)
        pin("bound author file " + rel, data, row)
        check("full text map equals file " + rel, data == author["sections"][row["section"]][row["path"]].encode())
        total += len(data)
    check("author file totals", binding["file_count"] == 116 and binding["total_bytes"] == total == 8581483)
    for section in ("provider", "controls", "preparation"):
        manifest = obj(section + "/SECTION_MANIFEST.json")
        expected = set(author["sections"][section]) - {"SECTION_MANIFEST.json"}
        check(section + " section membership", expected == {x["path"] for x in manifest["files"]} and len(expected) == manifest["file_count"])
        for row in manifest["files"]:
            pin(section + " section pin " + row["path"], read(section + "/" + row["path"]), row)
        check(section + " section byte total", manifest["bytes"] == sum(x["bytes"] for x in manifest["files"]))
    check("51 proposed sparse siblings", len(binding["candidate_sparse_files"]) == binding["candidate_sparse_file_count"] == 51)
    for row in binding["candidate_sparse_files"]:
        data = read("sparse_snapshot/" + row["path"])
        pin("actual sparse sibling " + row["path"], data, row)
        check("sparse exact section source " + row["path"], data == read(row["section"] + "/" + row["relative"]))
    readback = read("LOCAL_READBACK.json")
    pin("author local readback identity", readback, {"bytes": 51563, "sha256": "7a1e0bf8291517675ec5accf90f5d09052196115b12113e728c89549104af577"})
    for row in obj("preparation/subject_pins.json")["files"]:
        pin("fixed subject " + row["path"], read(row["path"]), row)
    snap = obj("preparation/baseline_snapshot.json")
    for rel, expected in snap["files"].items():
        pin("saved executed635 baseline " + rel, baseline(rel), expected)
    executable_paths = {
        "run_new_targets.py": ("controls/run_new_targets.py", "controls/run_new_targets.py"),
        "restore_runtime36.py": ("controls/restore_runtime36.py", "controls/restore_runtime36.py"),
        "workflow.template.yml.txt": ("controls/workflow.template.yml.txt", "controls/workflow.template.yml.txt"),
        "copy_original635_selected317.py": ("provider/copy_original634_selected313.py", "provider/copy_original635_selected317.py")}
    executable_delta = obj("preparation/execution_delta.json")
    check("all four complete executable deltas", set(executable_delta["records"]) == set(executable_paths))
    for name, (old_path, new_path) in executable_paths.items():
        exact_delta("executable " + name, baseline(old_path), read(new_path), executable_delta["records"][name])
    provider_delta = obj("provider/source_delta.json")
    check("provider delta matches full executable record", provider_delta == executable_delta["records"]["copy_original635_selected317.py"])
    metadata_delta = obj("preparation/metadata_delta.json")
    check("all twelve metadata inverses present", len(metadata_delta["records"]) == 12)
    for record in metadata_delta["records"]:
        exact_delta("metadata " + record["current_path"], baseline(record["baseline_path"]), read(record["current_path"]), record)

    # Full current bodies were read independently; these checks bind the literal reused APIs.
    provider = read("provider/copy_original635_selected317.py")
    harness = read("controls/run_new_targets.py")
    runtime = read("controls/restore_runtime36.py")
    workflow = read("controls/workflow.template.yml.txt")
    for name, data, expected in [("provider",provider,12),("harness",harness,17),("runtime",runtime,7)]:
        check(name + " complete top-level function inventory", len(ast_functions(data)) == expected)
    prior_functions = ast_functions(baseline("provider/copy_original634_selected313.py"))
    current_functions = ast_functions(provider)
    for name in ["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"]:
        check("literal provider utility " + name, prior_functions[name] == current_functions[name])
    for name in ["trusted_build.py","validate_static.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json"]:
        check("literal executed control " + name, read("controls/"+name) == baseline("controls/"+name))
    check("one identical downloader in both current sections", read("provider/historical_inventory_downloader.py") == read("controls/historical_inventory_downloader.py"))
    pin("literal pinned downloader904ed", read("provider/historical_inventory_downloader.py"), {"sha256":"904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb","bytes":19237})
    controls_manifest = obj("controls/controls_manifest.json")
    provider_manifest = obj("controls/provider_inputs/original635.json")
    for section, manifest in [("controls", controls_manifest),("provider",provider_manifest)]:
        for row in manifest["files"]:
            pin("execution input " + section + "/" + row["path"], read(section+"/"+row["path"]), row)
        for relative in manifest["python_asts"]:
            ast.parse(read(section+"/"+relative).decode())
            check("AST only " + section+"/"+relative, True)
    check("complete reviewed executable manifest sizes", len(controls_manifest["files"]) == 25 and len(provider_manifest["files"]) == 22)

    validate_selection(provider, harness, runtime, workflow)

def validate_selection(provider, harness, runtime, workflow):
    plan = obj("controls/target_plan.json")
    old_plan = json.loads(baseline("controls/target_plan.json"))
    spec = obj("provider/copy635_spec.json")
    old_spec = json.loads(baseline("provider/copy634_spec.json"))
    core = obj("provider/core652.json")
    old_core = json.loads(baseline("provider/core648.json"))
    closure = obj("controls/accepted317_closure.json")
    selected = obj("provider/selected317_pairs.json")
    old_selected = json.loads(baseline("provider/selected313_pairs.json"))
    accepted = obj("provider/original635_acceptance.json")
    scope = obj("controls/root_authority/ROOT_SCOPE.json")
    catalog = obj("controls/provider_catalog.json")
    pc, hc, rc = constants(provider), constants(harness), constants(runtime)
    source_selection = obj("controls/source_selection.json")

    check("Root accepted652 base and tree", scope["authority_count"] == 652 and scope["candidate_base"] == "9df3bf616add0d8539184959d627095923b93bb9" and scope["candidate_base_tree"] == "57a89605138472eed9e0bce7ab668d06495c1f43")
    check("both full current core texts identical", read("provider/core652.json") == read("controls/core652.json"))
    check("both exact closure texts identical", read("controls/accepted317_closure.json") == read("provider/root_authority/accepted317_closure.json"))
    check("both Root scope texts identical", read("controls/root_authority/ROOT_SCOPE.json") == read("provider/root_authority/ROOT_SCOPE.json"))
    check("complete accepted prefix literal", core["accepted_count"] == len(core["pairs"]) == 652 and core["pairs"][:648] == old_core["pairs"])
    check("new authority is exactly original four-prefix acceptance", accepted["status"] == "ACCEPTED_EXACT_FOUR_ORIGINAL_PREFIX_BATCH_FAILED" and accepted["previous_accepted_count"] == 648 and accepted["accepted_count"] == 652 and accepted["accepted_ordinals"] == [649,650,651,652])
    check("no whole-batch promotion", accepted["whole_batch_passed"] is False and accepted["whole_batch_acceptance"] is False and core["new_original_batch_complete"] is False and core["new_original_success_prefix_count"] == 4)
    check("new four accepted tuples match full core", accepted["new_pairs"] == core["pairs"][648:652])
    check("source acceptance file exact in both sections", read("provider/original635_acceptance.json") == read("controls/adopted_authority/current_native_acceptance.json"))
    check("current target set is only repaired failed old target5", len(plan["targets"]) == 1 and plan["targets"][0]["module"] == old_plan["targets"][4]["module"] and len(old_plan["targets"]) == 5)
    target = plan["targets"][0]
    check("nine bodies eight audits", target["theorem_body_count"] == 9 and len(target["expected_audits"]) == 8 and scope["target_count"] == 1 and scope["audits"] == 8)
    check("only repair fields change from former target", all(target[k] == old_plan["targets"][4][k] for k in target if k not in {"source_sha256","source_git_blob","source_bytes","source_review"}))
    check("ordered source-selection records exactly plan", source_selection["ordered_targets"] == plan["targets"] and source_selection["target_count"] == 1 and source_selection["expected_audits"] == 8 and source_selection["accepted_input_count"] == 317 and source_selection["additional_research_targets"] == 0)
    source_bytes = read("controls/"+target["source_file"])
    pin("exact repaired target4ba50", source_bytes, {"bytes":12688,"sha256":"4ba50cfdf25d8a2a35672e7a0879fdbaccd99d062a9f566acf899d54e2c31797","git_blob":"600e9d3588a96160c290abd7ed29e4b83e0eccc1"})
    pin("target plan source identity", source_bytes, {"bytes":target["source_bytes"],"sha256":target["source_sha256"],"git_blob":target["source_git_blob"]})
    source = source_bytes.decode()
    imports = re.findall(r"^import\s+([A-Za-z_][A-Za-z_0-9.']*)\s*$",source,re.M)
    audits = re.findall(r"^#print axioms (\S+)\s*$",source,re.M)
    namespaces = re.findall(r"^namespace (\S+)\s*$",source,re.M)
    prefix = ".".join(namespaces)
    check("whole target imports and short/qualified audits", imports == target["direct_imports"] and [prefix+"."+n for n in audits] == target["expected_audits"])
    check("target body inventory and frozen options", len(re.findall(r"^(?:private )?theorem\s",source,re.M)) == 9 and "set_option maxHeartbeats 4000000" in source and "set_option autoImplicit false" in source and "set_option Elab.async false" in source)
    check("accepted target excluded from all saved inputs", target["module"] not in {x["module"] for x in core["pairs"]} and target["module"] not in {x["module"] for x in selected})
    repair_map = obj("preparation/source_repair/COMPLETE_AUTHOR_MAP.json")
    check("source equals full sealed repair-map source", repair_map["files"]["RootEightPhaseFortyThreeSevenFiveExclusion.lean"].encode() == source_bytes)

    by_module = {x["module"]:x for x in core["pairs"]}
    ordinal_by_module = {x["module"]:i+1 for i,x in enumerate(core["pairs"])}
    check("all core module names unique", len(by_module) == 652)
    check("exact317 list and old313 identities", len(selected) == len(closure["pairs"]) == 317 and len(old_selected) == 313 and [x["ordinal"] for x in selected[:313]] == [x["ordinal"] for x in old_selected])
    check("strict ascending unique selected ordinals", [x["ordinal"] for x in selected] == sorted({x["ordinal"] for x in selected}))
    check("last four and no614", [x["ordinal"] for x in selected[313:]] == [649,650,651,652] and 614 not in [x["ordinal"] for x in selected] and closure["accepted614_included"] is False)
    check("exact catalog provider selection", set(catalog["providers"]) == {"original635"} and catalog["providers"]["original635"] == selected and catalog["union_pairs"] == catalog["selected_pairs"] == 317 and catalog["excluded_superset_modules"] == [])
    check("closure target and authority exact", closure["authority_count"] == 652 and closure["authority_commit"] == scope["candidate_base"] and closure["target_modules"] == [target["module"]] and closure["exact_old313_plus_ordinals"] == [649,650,651,652] and closure["accepted_replay"] is False)
    original_root = old_plan["paths"]["new_target_work_child"] + "/" + old_plan["paths"]["accepted_staging"]
    check("actual original635 saved proof root", original_root == pc["MAIN_ROOT"] == "p196_native635_five_ten_sources_remaining/lean")
    members, proof_bytes, seen = set(), 0, set()
    for i, row in enumerate(selected):
        module, ordinal = row["module"], row["ordinal"]
        check("selected current tuple " + str(ordinal), tuple4(row) == core["pairs"][ordinal-1] and ordinal_by_module[module] == ordinal)
        check("complete closure row " + str(ordinal), closure["pairs"][i] == {"ordinal":ordinal,**tuple4(row)})
        check("selected topological imports " + str(ordinal), all(not dep.startswith("P196.") or dep in seen for dep in row["imports"]))
        seen.add(module)
        check("selected original root " + str(ordinal), row["original_location"] == original_root)
        if i < 313:
            prior = old_selected[i]
            check("old saved tuple unchanged " + str(ordinal), tuple4(row) == tuple4(prior) and row["provenance"] == "ORIGINAL635_SELECTED313_INPUT")
        else:
            prev = old_plan["targets"][i-313]
            result = accepted["successful_targets"][i-313]
            check("new saved-prefix input " + str(ordinal), row["module"] == prev["module"] == result["module"] and row["source_sha256"] == prev["source_sha256"] == result["source_sha256"] and row["object_sha256"] == result["object_sha256"] and row["provenance"] == "ORIGINAL635_ACCEPTED_PREFIX_TARGET" and result["position"] == i-312 and result["original_builder_result"]["passed"] is True)
        for kind, extension in [("source",".lean"),("object",".olean")]:
            item = row[kind]
            relative = module.replace(".","/") + extension
            suffix = original_root + "/" + relative
            check(f"member path and future observation {ordinal} {kind}", item["relative"] == relative and item["archive_suffix"] == suffix and item["original_absolute_path"] == "/home/runner/work/_temp/"+suffix and item["full_archive_member"] is None and suffix not in members)
            members.add(suffix)
            check(f"member size hash mode {ordinal} {kind}", type(item["bytes"]) is int and 0 < item["bytes"] <= 67108864 and item["sha256"] == row[kind+"_sha256"] and re.fullmatch(r"[0-9a-f]{64}",item["sha256"]) is not None and item["mode"] == "0444")
            if i < 313:
                check(f"old member payload identity {ordinal} {kind}", all(item[k] == prior[kind][k] for k in ("relative","bytes","sha256","mode")))
            elif kind == "source":
                check("new source byte provenance " + str(ordinal), item["bytes"] == prev["source_bytes"])
            else:
                check("new object byte/path provenance " + str(ordinal), item["bytes"] == result["object_bytes"] and item["original_absolute_path"] == result["object_path"])
            proof_bytes += item["bytes"]
    reachable, active = set(), set()
    def visit(module):
        if not module.startswith("P196.") or module in reachable:
            return
        if module in active or module not in by_module:
            raise ValueError("Invalid full closure at " + module)
        active.add(module)
        for dep in by_module[module]["imports"]:
            visit(dep)
        active.remove(module)
        reachable.add(module)
    for dep in target["direct_imports"]:
        visit(dep)
    check("independently rebuilt full exact dependency closure", reachable == seen and len(reachable) == 317)
    check("proof body and byte sums", len(members) == 634 and proof_bytes == 230679447 == spec["selected_pair_bytes"] == scope["selected_proof_bytes"])
    check("selected provenance counts", Counter(x["provenance"] for x in selected) == spec["selected_groups"] == {"ORIGINAL635_SELECTED313_INPUT":313,"ORIGINAL635_ACCEPTED_PREFIX_TARGET":4})
    validate_paths_and_limits(plan,old_plan,spec,old_spec,accepted,scope,pc,hc,rc,provider,harness,runtime,workflow,proof_bytes)

def validate_paths_and_limits(plan,old_plan,spec,old_spec,accepted,scope,pc,hc,rc,provider,harness,runtime,workflow,proof_bytes):
    runtime_archive = spec["auxiliary_runtime_archive"]
    provider_record = plan["providers"][0]
    expected = provider_record["receipt_expected"]
    check("single selected provider", len(plan["providers"]) == 1 and provider_record["id"] == "original635" and provider_record["pairs"] == 317 and provider_record["bytes"] == proof_bytes)
    check("actual historical runtime work child", old_plan["paths"]["provider_work_children"]["original634"] == "p196_native635_original634_copy313")
    runtime_suffix = old_plan["paths"]["provider_work_children"]["original634"] + "/" + runtime_archive["relative"]
    check("exact same saved runtime suffix", runtime_suffix == runtime_archive["archive_suffix"] == pc["RUNTIME_SUFFIX"] == "p196_native635_original634_copy313/runtime/P196_Completion36_Runtime_51818078399.zip" and runtime_archive["original_absolute_path"] == "/home/runner/work/_temp/"+runtime_suffix)
    check("runtime archive identity and observation boundary", runtime_archive["bytes"] == pc["RUNTIME_BYTES"] == rc["ZIP_BYTES"] == 560416578 and runtime_archive["sha256"] == pc["RUNTIME_SHA"] == rc["ZIP_SHA"] == plan["runtime"]["zip_sha256"] and runtime_archive["full_archive_member"] is None and runtime_archive["mode"] == "0444")
    check("635 selected bodies and exact aggregate bytes", spec["selected_pairs"] == 317 and spec["selected_source_object_members"] == 634 and spec["opened_member_body_limit"] == scope["selected_bodies"] == 635 and spec["selected_total_bytes"] == pc["MAX_TOTAL"] == proof_bytes + runtime_archive["bytes"] == 791096025)
    check("receipt totals bind all copied output", expected["copied_pairs"] == expected["copied_source_files"] == expected["copied_object_files"] == 317 and expected["copied_runtime_archives"] == 1 and expected["opened_archive_member_bodies"] == 635 and expected["selected_pair_bytes"] == proof_bytes and expected["selected_bytes"] == spec["selected_total_bytes"])
    check("copy remains bytes only without gate acceptance", expected["new_acceptance_claim"] is False and expected["original635_gate_or_intake_reexecuted"] is False and expected["ready_for_new_proof_gate"] is False and expected["archive_prefix_previously_observed"] is False and expected["prior_authority_reused_without_reassessment"] is True)
    check("all forbidden copy execution counters enforced", set(provider_record["zero_counters"]) == {"compiler_calls","checker_calls","installer_calls","runtime_builds","old_intake_calls","acceptance_assessments","accepted_replays","original_evidence_mutations","original_log_reads"})
    metadata = obj("provider/retained_artifact_metadata.json")["artifacts"]
    check("one retained original artifact metadata record", len(metadata) == 1)
    artifact = metadata[0]
    check("original artifact hash size identity", artifact["id"] == spec["artifact"]["id"] == pc["ARTIFACT_ID"] == expected["artifact_id"] == 17947780056 and artifact["size_in_bytes"] == spec["artifact"]["size_in_bytes"] == pc["ARTIFACT_BYTES"] == expected["expected_zip_bytes"] == 1026860409 and artifact["digest"] == "sha256:"+pc["ARTIFACT_SHA"] and spec["artifact"]["sha256"] == expected["expected_zip_sha256"] == expected["actual_zip_sha256"] == pc["ARTIFACT_SHA"])
    check("actual executed635 identity", artifact["workflow_run"] == spec["artifact"]["workflow_run"] and artifact["workflow_run"]["id"] == accepted["run"] == spec["original"]["run"] == 52037595427 and accepted["job"] == spec["original"]["job"] == 160898581164 and accepted["attempt"] == spec["original"]["attempt"] == 1 and accepted["original_candidate"] == artifact["workflow_run"]["head_sha"] == pc["ORIGINAL_HEAD"] == "4a4d07c5fa53e70c05009dd16b7774d251cf9864" and accepted["original_tree"] == spec["original"]["tree"] == "15e09a8c9d585ccf818b8b92f061ad8acf74647a")
    check("failed original target5 remains excluded", accepted["failed_target"]["position"] == spec["original"]["failed_target_position"] == 5 and accepted["failed_target"]["module"] == plan["targets"][0]["module"] and accepted["failed_target"]["source_sha256"] == "b8479090b9adda5017fce1e66aff4eec8a505fcc80bdedbf8463d4c400330af3" and accepted["unattempted_targets"] == [])
    check("original endpoint remains closed metadata only", accepted["console"]["console_closed"] is True and accepted["console"]["acquisition_count"] == 1 and spec["original"]["original_log_acquisition"] == "PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER")
    for relative, expected_pin in spec["input_pins"].items():
        pin("provider transitive input " + relative, read("provider/"+relative), expected_pin)
    check("plan and literal subject core pins", hc["CORE_SHA"] == pc["CORE_SHA"] == plan["authority"]["core_sha256"] == spec["authority"]["core_sha256"] == identity(read("controls/core652.json"))["sha256"])
    check("plan self-pins in harness/runtime", hc["PLAN_SHA"] == rc["PLAN_SHA"] == identity(read("controls/target_plan.json"))["sha256"])
    check("provider code and input manifest pins", provider_record["script_sha256"] == identity(provider)["sha256"] and provider_record["input_manifest_sha256"] == identity(read("controls/"+provider_record["input_manifest_file"]))["sha256"])
    check("spec self-pin in provider and receipt", pc["SPEC_SHA"] == expected["copy_spec_sha256"] == identity(read("provider/copy635_spec.json"))["sha256"])
    check("whole accepted closure self-pins", plan["authority"]["closure_sha256"] == identity(read("controls/accepted317_closure.json"))["sha256"] and plan["authority"]["closure_git_blob"] == identity(read("controls/accepted317_closure.json"))["git_blob"])
    check("catalog self-pin", plan["provider_catalog"]["sha256"] == identity(read("controls/provider_catalog.json"))["sha256"])
    check("current acceptance self-pin", plan["authority"]["current_native_acceptance_sha256"] == spec["original"]["acceptance_sha256"] == identity(read("provider/original635_acceptance.json"))["sha256"])
    resource_keys = {"rlimit_as_bytes","rlimit_cpu_seconds","subprocess_wall_timeout_seconds","lean_threads","lean_flag","cpu_affinity_slots","max_heartbeats","pre_install_memory_available_bytes","pre_install_tmpfs_free_bytes","pre_install_disk_free_bytes","pre_build_memory_available_bytes","guards_changed"}
    check("entire resources dictionary literal", set(plan["resources"]) == resource_keys and plan["resources"] == old_plan["resources"] == accepted["resources"] == scope["resources"])
    check("4M 8GiB 1200s -j1 unchanged", plan["resources"]["max_heartbeats"] == 4000000 and plan["resources"]["rlimit_as_bytes"] == 8589934592 and plan["resources"]["rlimit_cpu_seconds"] == plan["resources"]["subprocess_wall_timeout_seconds"] == 1200 and plan["resources"]["lean_flag"] == "-j1" and plan["resources"]["lean_threads"] == plan["resources"]["cpu_affinity_slots"] == 1 and plan["resources"]["guards_changed"] is False)
    for key in ("max_archive_members","max_accepted_source_or_object_member_bytes","runtime_archive_exact_size_exception","download_attempts","fresh_work","single_posix_root","no_symlink_ancestry","no_overwrite","source_object_mode","runtime_archive_mode","partial_evidence_retained","original_proof_or_intake_reexecution","all_archive_member_names_canonical_and_unique","all_archive_member_types_regular_or_directory","encrypted_members_allowed"):
        check("unchanged provider guard " + key, spec["guards"][key] == old_spec["guards"][key])
    check("10k and64MiB guards", spec["guards"]["max_archive_members"] == 10000 and spec["guards"]["max_accepted_source_or_object_member_bytes"] == 67108864)
    check("specific expansion bound and free-space derivation", spec["guards"]["max_archive_expanded_bytes"] == pc["ARTIFACT_BYTES"] and spec["guards"]["transport_disk_free_minimum_bytes"] == pc["ARTIFACT_BYTES"] + spec["selected_total_bytes"] + 67108864 == 1885065298)
    check("explicit artifact-specific bound history", spec["explicit_transport_bound_delta"]["prior_expanded_bytes"] == old_spec["guards"]["max_archive_expanded_bytes"] and spec["explicit_transport_bound_delta"]["new_expanded_bytes"] == pc["ARTIFACT_BYTES"] and spec["explicit_transport_bound_delta"]["executed_upload_compression_level"] == 0)
    check("same runtime tools installer and data constants", all(plan["runtime"][k] == old_plan["runtime"][k] for k in plan["runtime"] if k != "transport") and rc["INSTALLER_SHA"] == plan["runtime"]["installer_sha256"] and rc["LEAN_SHA"] == plan["runtime"]["lean_sha256"] and rc["CHECKER_SHA"] == plan["runtime"]["checker_sha256"] and rc["MANIFEST_SHA"] == plan["runtime"]["manifest_sha256"] and rc["FILE_BYTES"] == plan["runtime"]["regular_file_bytes"])
    runtime_metadata = obj("controls/runtime_provider_metadata.json")
    check("runtime metadata full equality", runtime_metadata["runtime"] == plan["runtime"] and runtime_metadata["transport"] == plan["runtime"]["transport"] and plan["runtime"]["transport"]["additional_downloads"] == 0)
    check("builder saved identity and one attempted target", plan["builder"]["sha256"] == identity(read("controls/trusted_build.py"))["sha256"] and plan["builder"]["invocation_count"] == 1 and plan["builder"]["import_argv_targets"] == [] and plan["builder"]["globals_explicitly_rebound"] == old_plan["builder"]["globals_explicitly_rebound"])
    check("entire acceptance guard dictionary literal", plan["acceptance"] == old_plan["acceptance"] and plan["acceptance"]["automatic_catalog_append"] is False and plan["acceptance"]["accepted_compile_or_checker_targets"] == [] and plan["acceptance"]["replay_accepted"] is False)
    validate_ancestry_and_reviews(plan,old_plan,scope,provider,harness,runtime,workflow)

def validate_ancestry_and_reviews(plan,old_plan,scope,provider,harness,runtime,workflow):
    publication = obj("preparation/actual_base_publication_authentication.json")
    current_inventory = obj("controls/inherited68_workflow_inventory.json")
    old_inventory = json.loads(baseline("controls/inherited67_workflow_inventory.json"))
    check("exact Root base observation adopted", publication["commit"] == scope["candidate_base"] and publication["tree"] == scope["candidate_base_tree"] and publication["accepted_count"] == 652 and publication["actual68_workflow_inventory"] == current_inventory)
    pin("Root publication observation identity", read("preparation/actual_base_publication_authentication.json"), scope["publication_authentication"])
    current_rows = {x["path"]:(x["sha"],x["size"]) for x in current_inventory}
    old_rows = {x["path"]:(x["git_blob"],x["bytes"]) for x in old_inventory["files"]}
    check("actual68 and literal prior67 workflows", len(current_rows) == len(current_inventory) == 68 and len(old_rows) == old_inventory["count"] == 67 and all(current_rows.get(k) == v for k,v in old_rows.items()))
    added = set(current_rows)-set(old_rows)
    old_workflow = baseline("controls/workflow.template.yml.txt")
    check("only executed635 workflow was added to inherited67", len(added) == 1 and current_rows[next(iter(added))] == (identity(old_workflow)["git_blob"],len(old_workflow)))
    check("proposed636 absent from all inherited workflows", scope["workflow"] not in current_rows and scope["actual_inherited_workflows"] == 68)
    wf = workflow.decode()
    check("single repository branch attempt guard", wf.count("\n  push:\n") == 1 and "workflow_dispatch:" not in wf and "schedule:" not in wf and "github.repository == 'taco-jpg/p196-algorithm'" in wf and "github.ref == 'refs/heads/"+scope["branch"]+"'" in wf and "github.run_attempt == 1" in wf and scope["branch"] == plan["activation_branch"])
    check("unchanged exact checkout and upload commits", "actions/checkout@11d5960a326750d5838078e36cf38b85af677262" in wf and "actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02" in wf and wf.count("uses:") == 2)
    check("readonly token permissions and exact checkout", "permissions:\n  contents: read\n  actions: read\n" in wf and "ref: ${{ github.sha }}" in wf and "persist-credentials: false" in wf and "fetch-depth: 1" in wf and "cancel-in-progress: false" in wf)
    check("all workflow step timeout guards unchanged", re.findall(r"timeout-minutes: (\d+)",wf) == re.findall(r"timeout-minutes: (\d+)",old_workflow.decode()))
    manifest_hash = identity(read("controls/controls_manifest.json"))["sha256"]
    check("workflow preflight exact manifest", wf.count("--manifest-sha "+manifest_hash) == 1 and wf.index("validate_static.py") < wf.index("copy_original635_selected317.py") < wf.index("restore_runtime36.py") < wf.index("run_new_targets.py"))
    exclusion = obj("preparation/upload_exclusion.json")
    exclusions = [line.strip() for line in wf.splitlines() if line.lstrip().startswith("!")]
    check("sole exact new enclosing ZIP upload exclusion", exclusions == [exclusion["exact_line"]] == ["!${{ runner.temp }}/p196_native636_original635_copy317/P196_Original635_52037595427.zip"])
    check("full future partial evidence upload retained", "if: always()" in wf and "include-hidden-files: true" in wf and "compression-level: 0" in wf and "retention-days: 90" in wf and exclusion["deletion"] is False)
    for child in [plan["paths"]["preflight_work_child"],plan["paths"]["provider_work_children"]["original635"],plan["paths"]["runtime_work_child"],plan["paths"]["new_target_work_child"]]:
        check("current invocation and upload work root "+child, "$RUNNER_TEMP/"+child in wf and "${{ runner.temp }}/"+child in wf)
    check("typed provider receipt checks preserved", "type(receipt.get(key)) is type(expected) and receipt[key] == expected" in harness.decode() and "type(copy_receipt.get(key)) is type(expected) and" in runtime.decode() and "copy_receipt[key] == expected" in runtime.decode())
    for rel,expected in [
        ("controls/adopted_peers/native635_cap_full_review.json",{"bytes":29852,"sha256":"76ef7a3feea69b3e42dcfd3d9a3e973e5c5160deb9493c5d0f79c0d7d5dec9d4","git_blob":"58c9a62f07d050171649d0fc10310066119d6685"}),
        ("controls/adopted_peers/native635_cap_binding.json",{"bytes":9445,"sha256":"23d380f64ebaa7c843cb90e606ec52fbec1fadda76e5f40340570738815d2843"}),
        ("controls/adopted_peers/target_01_repair_tail53.json",{"bytes":10064,"sha256":"67234b76ba72292751d8ce12bb82cc6eb3290a3e1f8d198f1b7b893ea512411a","git_blob":"5e06b4a3d33697c98b178efc926148afd1f6f1b9"}),
        ("controls/adopted_peers/target_01_prior_cap366.json",{"bytes":10650,"sha256":"2eda619b4a1b240c3eae1eb2f283cf53ec7bebd10c1e3c01b417f049e372bce6","git_blob":"1956c9ac55f825dc13302061b26fafd4419e3f21"})]:
        pin("complete adopted peer "+rel,read(rel),expected)
    source_peer = plan["targets"][0]["source_review"]
    pin("exact plan repair peer",read("controls/"+source_peer["path"]),source_peer)
    pin("exact plan old complete source peer",read("controls/"+source_peer["prior_full_source_review"]["path"]),source_peer["prior_full_source_review"])
    pin("complete repair author map",read("preparation/"+source_peer["author_packet"]["preparation_path"]),source_peer["author_packet"])
    check("repair scope source-only preserved", source_peer["checks"] == 53 and source_peer["changed_bodies"] == 1 and source_peer["changed_fragments"] == 3 and source_peer["prior_failed_source"]["accepted"] is False and source_peer["prior_failed_source"]["checker"] == "UNSTARTED")
    history = obj("preparation/history/provider_draft_a4155/correction.json")
    draft = read("preparation/history/provider_draft_a4155/copy_original635_selected317.py.txt")
    pin("unexecuted a415 draft retained", draft, history["identity"])
    check("exact sole stale historical dictionary accessor repair", draft.decode().count(history["exact_old"]) == 1 and draft.decode().replace(history["exact_old"],history["exact_new"]) == provider.decode() and history["subject_execution"] is False)
    check("correct original634 key present", 'plan["paths"]["provider_work_children"]["original634"]' in provider.decode() and 'plan["paths"]["provider_work_children"]["original633"]' not in provider.decode())
    qualification = obj("preparation/history/data_validator_qualification/correction.json")
    check("audit qualification was metadata only", qualification["subject_edits"] == 0 and qualification["provider_or_native_actions"] == 0)
    validation = obj("preparation/author_validation.json")
    check("separate author validation evidence retained", validation["check_count"] == 4333 and validation["status"] == "PASS_CURRENT_SUBJECTS_STATIC_ONLY" and all(x == 0 for x in validation["execution"].values()))

if __name__ == "__main__":
    status, error = "PASS", None
    try:
        main()
    except Exception as exc:
        status, error = "FAIL_REVIEW_NOT_COMPLETE", repr(exc)
    result = {"schema":"p196-native636-cap-independent-static-validation/v1", "status":status,
              "check_count":len(CHECKS), "passed":sum(x["pass"] for x in CHECKS), "checks":CHECKS,
              "read_inputs":READS, "error":error,
              "execution":{"subject_import":0,"subject_execution":0,"provider":0,"runtime_restore":0,
                           "native":0,"archive":0,"original_endpoint":0,"ref":0}}
    (OUT / "independent_validation.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:result[k] for k in ["status","check_count","passed","error"]}))
    if error:
        raise SystemExit(1)
