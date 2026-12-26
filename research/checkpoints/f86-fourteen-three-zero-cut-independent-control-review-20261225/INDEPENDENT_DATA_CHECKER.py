#!/usr/bin/env python3
"""Independent DATA-only review. Never imports or executes a candidate file."""
import hashlib
import json
import re
import sys
from pathlib import Path

SCOPE = {"accepted_inputs": 54, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
LIMITS = {"memory_bytes": 8589934592, "cpu_seconds": 1200, "wall_seconds": 1200, "cpus": 1, "stack_bytes": 67108864}
SOURCE_REVIEW = "51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2"
SOURCE_CONTEXT = "71e55aad60f3b8c26dd03ad7d1184a0469f1d754"
SOURCE_SELECTED = "82c2649cc94a021cc34a76c3a9a6e56c414fdda9"
ADMISSION = "f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3"
BASELINE = "cfda06fa3779c6067bacbcefa00816abbfbdb824"
RUNTIME = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_RECORDS = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
PREFIX = "P196.Actual196NongrowthAdjacency."
MODULES = [PREFIX + "ZeroGapGrowingNineMirrorTailForcesHighCut", PREFIX + "OuterElevenTenEightSeventeenFourteenThreeZeroCut"]
ARGUMENTS = [
    ["v", "q", "V", "Q", "s", "hv", "hq", "hvG", "hWidth", "hvq", "hs", "hsV", "hHead", "hPrevious", "hLow", "hHigh"],
    ["t", "ht", "d", "L", "hcan", "hL", "hcU", "hcT", "hcR", "hQ", "hg", "h0", "h1", "h2", "hpal", "hQone", "hUthree"]]
HELPERS = {
    "runtime_helpers.py": "9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429",
    "restore_imports.py": "0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802",
    "consumer_runtime_hydrate.py": "801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867"}
CODE = ["run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original51/run_gate.py", "original51/original50/run_gate.py"]


def fingerprint(value):
    data = value.encode("utf-8") if isinstance(value, str) else value
    return {"mode": "100644", "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def tree_hash(rows):
    root = {}
    for row in rows:
        node = root
        pieces = row["path"].split("/")
        for part in pieces[:-1]:
            node = node.setdefault(part, {})
        if pieces[-1] in node:
            raise ValueError("Duplicate tree path: " + row["path"])
        node[pieces[-1]] = row
    def build(node):
        body = b""
        entries = []
        for name, item in node.items():
            is_blob = "git_blob_sha1" in item
            entries.append((name, is_blob, item))
        for name, is_blob, item in sorted(entries, key=lambda x: (x[0] + ("" if x[1] else "/")).encode()):
            mode = item["mode"] if is_blob else "40000"
            sha = item["git_blob_sha1"] if is_blob else build(item)
            body += mode.encode() + b" " + name.encode() + b"\0" + bytes.fromhex(sha)
        return hashlib.sha1(b"tree " + str(len(body)).encode() + b"\0" + body).hexdigest()
    return build(root)


def verify(data):
    files, rows, config = data["files"], data["rows"], data["candidate"]
    checks = []
    def ck(label, value):
        checks.append({"check": label, "passed": bool(value)})
    def eq(label, left, right):
        ck(label, left == right)
    def read(name):
        return json.loads(files[name])
    def same_pin(label, text, wanted):
        actual = fingerprint(text)
        ck(label, all(actual[k] == wanted[k] for k in ("mode", "bytes", "sha256", "git_blob_sha1")))
    rowmap = {r["path"]: r for r in rows}
    eq("unique_actual_current_paths", len(rowmap), len(rows))
    eq("actual_current_packet_tree", tree_hash(rows), config["packet_tree"])
    for path in sorted(rowmap):
        row = rowmap[path]
        ck("safe_actual_path:" + path, not path.startswith("/") and all(x not in ("", ".", "..") for x in path.split("/")) and "\\" not in path)
        ck("actual_regular_git_binding:" + path, row["mode"] == "100644" and isinstance(row["bytes"], int) and row["bytes"] >= 0 and bool(re.fullmatch("[0-9a-f]{40}", row["git_blob_sha1"])) and bool(re.fullmatch("[0-9a-f]{64}", row["sha256"])))
    for path in sorted(files):
        ck("whole_current_text_present:" + path, path in rowmap)
        same_pin("whole_current_text_identity:" + path, files[path], rowmap[path])

    pins = read("gate_pins.json")
    eq("current_scope", pins["new_scope"], SCOPE)
    eq("unchanged_limits", pins["limits"], LIMITS)
    eq("inactive_flag", pins["enabled"], False)
    ck("explicit_activation_blockers", bool(pins["activation_blockers"]))
    eq("all_current_pin_paths", set(pins["files"]), set(rowmap) - {"gate_pins.json"})
    for path, sha in sorted(pins["files"].items()):
        eq("current_pin_identity:" + path, sha, rowmap[path]["sha256"])
    eq("current_review_descriptor", pins["control_review"], {"file": "INDEPENDENT_CONTROL_REVIEW.json", "sha256": rowmap["INDEPENDENT_CONTROL_REVIEW.json"]["sha256"]})
    eq("current_closure_descriptor", pins["closure"], {"file": "accepted_imports.json", "sha256": rowmap["accepted_imports.json"]["sha256"], "expected_import_count": 54})
    ck("placeholder_not_genuine_approval", read("INDEPENDENT_CONTROL_REVIEW.json").get("status") != "PASS_FOURTEEN_THREE_ZERO_CUT54_SOURCE_CONTROL_REVIEW_INACTIVE")
    eq("exact_current_claim", read("ACTUAL_NATIVE_CLAIM.json")["task"], config["issued_task"])
    eq("strict_current_fence", pins["native_task_fence"], 1)
    task = read("ACTUAL_NATIVE_CLAIM.json")["task"]
    eq("claim_exact_owner_scope", [task["taskId"], task["agentNumber"], task["owner"], task["fence"], task["status"], task["resultEventId"]], ["p196-r64-fourteen-three-zero-cut-native-54-2-2", 64, "bowen", 1, "active", None])
    eq("claim_actual_issuance_window", task["expiresAt"] - task["updatedAt"], 900000)
    eq("dedicated_route", [pins["proposed_branch"], pins["proposed_workflow"]], ["research/f86-fourteen-three-zero-cut-native-20261225", ".github/workflows/research-f86-fourteen-three-zero-cut-native-20261225.yml"])
    eq("fixed_toolchain", pins["toolchain"], "leanprover/lean4:v4.19.0")

    for delta_name, before_name, after_name, count in [
        ("CONTROLLER_DELTA.json", "original51/run_gate.py", "run_gate.py", 9),
        ("WORKFLOW_DELTA.json", "original51/WORKFLOW.yml", "WORKFLOW.yml", 8),
        ("CURRENT_SOURCE_REVIEW_BINDING_DELTA.json", "history/unfinalized54/run_gate.py", "run_gate.py", 5)]:
        delta = read(delta_name)
        eq(delta_name + ":group_count", len(delta["groups"]), count)
        same_pin(delta_name + ":before_identity", files[before_name], delta["before"])
        same_pin(delta_name + ":after_identity", files[after_name], delta["after"])
        text = files[before_name]
        for index, group in enumerate(delta["groups"]):
            label = delta_name + ":group:" + str(index)
            same_pin(label + ":before", group["before"], group["before_identity"])
            same_pin(label + ":after", group["after"], group["after_identity"])
            eq(label + ":forward_occurrences", text.count(group["before"]), group["occurrences"])
            text = text.replace(group["before"], group["after"])
        eq(delta_name + ":whole_forward", text, files[after_name])
        text = files[after_name]
        for index, group in reversed(list(enumerate(delta["groups"]))):
            eq(delta_name + ":inverse_occurrences:" + str(index), text.count(group["after"]), group["occurrences"])
            text = text.replace(group["after"], group["before"])
        eq(delta_name + ":whole_inverse", text, files[before_name])
    native = read("NATIVE_BODY_BINDING.json")
    spans = []
    for name in ("original51/run_gate.py", "run_gate.py"):
        text = files[name]
        ck("unique_native_span_start:" + name, text.count(native["start"]) == 1)
        start = text.index(native["start"])
        span = text[start:text.index(native["end"], start)]
        same_pin("native_span_pin:" + name, span, native["identity"])
        spans.append(span)
    eq("native_span_whole_equality", spans[0], spans[1])
    eq("native_span_exact_published_unit", [native["identity"]["bytes"], native["identity"]["sha256"]], [3921, "cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4"])
    for name, sha in HELPERS.items():
        eq("unchanged_helper:" + name, files[name], files["original51/" + name])
        eq("exact_helper_pin:" + name, fingerprint(files[name])["sha256"], sha)
    eq("whole_runtime_inventory_reuse", files["runtime_manifest.json"], files["original51/runtime_manifest.json"])
    eq("runtime_inventory_pin", fingerprint(files["runtime_manifest.json"])["sha256"], RUNTIME)

    preservation = read("BASELINE51_PRESERVATION.json")
    eq("actual_baseline_commit", preservation["baseline_commit"], BASELINE)
    eq("baseline_body_count", len(preservation["files"]), 2392)
    oldrows = []
    for record in preservation["files"]:
        path = record["current_path"]
        eq("baseline_exact_path:" + record["original_path"], path, "original51/" + record["original_path"])
        eq("baseline_actual_git_identity:" + record["original_path"], {k:rowmap[path][k] for k in ("mode", "bytes", "sha256", "git_blob_sha1")}, {k:record[k] for k in ("mode", "bytes", "sha256", "git_blob_sha1")})
        oldrows.append({"path": record["original_path"], **{k:record[k] for k in ("mode", "bytes", "sha256", "git_blob_sha1")}})
    eq("baseline_reconstructed_tree", tree_hash(oldrows), "08972354fc6233d505e7478869e0ecee3512d046")
    eq("complete_baseline_subtree_paths", {r["current_path"] for r in preservation["files"]}, {p for p in rowmap if p.startswith("original51/")})
    prior_pins = read("original51/gate_pins.json")
    prior_review = read("original51/INDEPENDENT_CONTROL_REVIEW.json")
    eq("genuine_baseline_review_pin", fingerprint(files["original51/INDEPENDENT_CONTROL_REVIEW.json"])["sha256"], "0d2a917ac9a5de61481a90542d785d83babb6f7b362bba1fa9942e02487d5a43")
    eq("baseline_actual_review_scope", prior_review["approved_scope"], {"accepted_inputs":51,"new_modules":3,"new_endpoints":3,"native_stages":9})
    eq("baseline_actual_immutable_approval", prior_review["approved_immutable_input_sha256"], {k:v for k,v in prior_pins["files"].items() if k != "INDEPENDENT_CONTROL_REVIEW.json"})
    eq("baseline_actual_review_status", prior_review["status"], "PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE")
    eq("baseline_actual_review_candidate", prior_review["candidate"]["commit"], "f487785ca322247a5619571dd81078dc2d433a60")

    oldmanifest, manifest = read("original51/accepted_imports.json"), read("accepted_imports.json")
    component, admission, original_run = read("THREE_ACCEPTED_COMPONENTS.json"), read("admitted_three/ROOT_NATIVE_ACCEPTANCE.json"), read("admitted_three/run.json")
    eq("original51_record_count", len(oldmanifest["imports"]), 51)
    eq("accepted54_record_count", len(manifest["imports"]), 54)
    eq("complete_manifest_extension", manifest["imports"], oldmanifest["imports"] + component["rows"])
    eq("unchanged_old_providers", manifest["providers"], oldmanifest["providers"])
    eq("unchanged_old_records", manifest["records"], oldmanifest["records"])
    changed = {"purpose", "accepted_roots", "imports", "authority", "three_extension_authority"}
    eq("whole_other_manifest_fields_unchanged", {k:v for k,v in manifest.items() if k not in changed}, {k:v for k,v in oldmanifest.items() if k not in changed})
    for old, current in zip(oldmanifest["imports"], manifest["imports"]):
        eq("exact_old_source_object_provenance:" + old["module"], old, current)
    eq("genuine_three_admission_body", component["root_acceptance"], admission)
    eq("genuine_three_admission_commit", component["root_acceptance_commit"], ADMISSION)
    eq("genuine_three_admission_pin", fingerprint(files["admitted_three/ROOT_NATIVE_ACCEPTANCE.json"])["sha256"], "a76e9fd4eae66995badc2e44fc30368d69cac6b597141600fa6ecf9188e020d8")
    eq("genuine_admission_integer_counts", [admission["accepted_modules"], admission["accepted_endpoints"], admission["accepted_inputs_before"], admission["branch_closure_count_after"]], [3,3,51,54])
    ck("genuine_admission_counts_not_lists", type(admission["accepted_modules"]) is int and type(admission["accepted_endpoints"]) is int)
    eq("genuine_original_identity", [admission["original_run"][k] for k in ("head","run","job","attempt","workflow_id")], [BASELINE,52013113350,160819869876,1,469633120])
    eq("saved_nine_stage_success", [original_run["status"],original_run["native_processes_started"],original_run["native_launch_attempts"],len(original_run["stages"])], ["passed",9,9,9])
    eq("saved_original_run_pin", fingerprint(files["admitted_three/run.json"])["sha256"], "970a697c13523ad176a0f335c2e08b3112a2c0bab0df435ee722c29e1d4b383a")
    eq("original_run_pin_joins_old_active_pins", original_run["pins_sha256"], fingerprint(files["original51/gate_pins.json"])["sha256"])
    eq("old_closed_log_qualification", admission["original_run"]["log_outcome"], "Transport closed, no complete raw log string; no retry.")
    for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes"):
        eq("original_no_old_reexecution:"+k, original_run[k], 0)
    eq("original_input_snapshot", original_run["accepted_import_snapshot"], {r["module"].replace(".","/")+".olean":r["object"]["sha256"] for r in oldmanifest["imports"]})
    eq("runtime_metadata_whole_join", original_run["runtime"], admission["runtime"])
    eq("runtime_current_join", pins["runtime"], admission["runtime"])
    for i, record in enumerate(component["rows"]):
        accepted = admission["targets"][i]
        eq("newly_admitted_module_order:"+str(i), record["module"], accepted["module"])
        eq("newly_admitted_original_object:"+str(i), record["object"], accepted["object"])
        eq("newly_admitted_original_source:"+str(i), record["source"], accepted["source"])
        eq("newly_admitted_full_original_type:"+str(i), record["original_acceptance"]["full_public_type"], accepted["complete_source_type"])
        eq("newly_admitted_full_original_audit:"+str(i), record["original_acceptance"]["full_audit_type"], accepted["complete_literal_audit_type"])
        for role in ("source","audit","object"):
            provider = accepted[role]
            eq("saved_three_immutable_provider:"+str(i)+":"+role, [provider["kind"],provider["repository"],provider["commit"],provider["mode"],provider["original_zip_mode"],provider["original_permission_mode"]], ["repository_file","taco-jpg/p196-algorithm","995217f497f6863b875322cf1db2f0be5c6da6e3","100644",33188,420])
        for role, folder in (("source","sources"),("audit","audits")):
            name = "admitted_three/"+folder+"/"+accepted["label"]+".lean.txt"
            same_pin("whole_saved_accepted_text:"+name, files[name], accepted[role])
    for i, stage in enumerate(original_run["stages"]):
        label = "original_stage:"+str(i)
        eq(label+":order", [stage["module"],stage["stage"]], [component["rows"][i//3]["module"],["compile","official_replay","imported_audit"][i%3]])
        eq(label+":success", [stage["status"],stage["returncode"]], ["passed",0])
        expected = admission["exact_native_commands"][i]
        eq(label+":full_command", {k:stage[k] for k in expected}, expected)
        text = files["admitted_three/logs/"+stage["log"]]
        eq(label+":whole_log", fingerprint(text)["sha256"], stage["log_sha256"])
        if i%3 == 1:
            eq(label+":empty_replay", text, "")
        else:
            ck(label+":no_sorry_diagnostic", "sorryAx" not in text)
            match = re.fullmatch(r"'([^']+)' depends on axioms:\s*\[(.*?)\]\s*", text, re.S)
            ck(label+":full_axioms", match is not None and [a.strip() for a in match.group(2).split(",")] == ["propext","Classical.choice","Quot.sound"])
        pc = stage["postcheck"]
        eq(label+":old51_postguard", [pc["status"],pc["accepted_import_count"],pc["actual_link_count"],pc["failures"],pc["mode_failures"]], ["passed",51,51,[],[]])
        eq(label+":preceding_object_preservation", pc["new_object_hashes"], {r["module"].replace(".","/")+".olean":r["object"]["sha256"] for r in admission["targets"][:i//3+1]})
        eq(label+":runtime_guard", [pc["runtime"][k] for k in ("status","actual_entries","declared_records","manifest_sha256","expected_records_sha256","actual_records_sha256","missing","extra","changed")], ["passed",5151,5145,RUNTIME,RUNTIME_RECORDS,RUNTIME_RECORDS,[],[],[]])

    targets, endpoints = read("SELECTED_TARGETS.json"), read("ENDPOINTS.json")["endpoints"]
    eq("exact_two_current_modules", [t["module"] for t in targets], MODULES)
    eq("pins_exact_selected_targets", pins["targets"], targets)
    eq("exact_two_endpoint_order", [e["module"] for e in endpoints], MODULES)
    authority = read("SOURCE_REVIEW_AUTHORITIES.json")
    eq("genuine_current_source_review_commit", authority["current_review"]["commit"], SOURCE_REVIEW)
    eq("pins_exact_genuine_source_authorities", pins["source_authorities"], authority["authorities"])
    eq("aggregate_current_review_status", read("source_review/INDEPENDENT_SOURCE_REVIEW.json")["status"], "PASS_UNCOMPILED")
    review_pins = ["aea5430c8bb824afa8cfe38411109ba2ee51754e5a24209cdccdd7fe1d9e3220","9b152d6de8835b1cc724dfdd97ba1f090b522fd743b1529e8e7333f50be259da"]
    for i, (target, endpoint) in enumerate(zip(targets, endpoints)):
        name = target["module"]
        auth = authority["authorities"][name]
        review = read(auth["file"])
        eq("genuine_per_target_review_pin:"+str(i), fingerprint(files[auth["file"]])["sha256"], review_pins[i])
        eq("actual_source_candidate_selection:"+str(i), [review["candidate"]["commit"],review["candidate"]["selected_source_commit"]], [SOURCE_CONTEXT,SOURCE_SELECTED])
        eq("actual_per_target_scope:"+str(i), review["exact_source_scope"], {"new_modules":1,"endpoints":1})
        source, audit = files[target["source_file"]], files[target["audit_file"]]
        short = endpoint["endpoint"].split(".")[-1]
        marker = "theorem "+short
        eq("unique_source_endpoint:"+str(i), source.count(marker), 1)
        eq("unique_literal_audit:"+str(i), audit.count("\nexample\n"), 1)
        full = source.split(marker,1)[1].split(" := by",1)[0]
        literal = audit.split("\nexample",1)[1].split(" :=",1)[0]
        eq("full_source_type_three_way:"+str(i), [full,full], [endpoint["literal_type"],review["complete_source_type"]])
        eq("full_audit_type_three_way:"+str(i), [literal,literal], [endpoint["audit_literal_type"],review["complete_literal_audit_type"]])
        ck("complete_type_initial_LF:"+str(i), full.startswith("\n") and literal.startswith("\n"))
        eq("actual_full_type_aliases:"+str(i), [review["full_type"],review["full_literal_type"]], [full,literal])
        eq("actual_telescope_scope:"+str(i), [endpoint["explicit_arguments"],endpoint["proof_premises"],endpoint["conclusion_implications"]], [[16,11,0],[17,14,5]][i])
        names = [n for group in re.findall(r"\(([^()\n:]+)\s*:",endpoint["public_telescope"]) for n in group.split()]
        eq("every_explicit_argument_name:"+str(i), names, ARGUMENTS[i])
        eq("exact_review_telescope_object:"+str(i), review["public_telescope"], {"original_binders":[16,17][i],"original_premises":[11,14][i],"conclusion_implications":[0,5][i],"text":endpoint["public_telescope"]+" "})
        eq("full_source_type_hash:"+str(i), fingerprint(full)["sha256"], endpoint["literal_type_sha256"])
        eq("full_audit_type_hash:"+str(i), fingerprint(literal)["sha256"], endpoint["audit_literal_type_sha256"])
        for role, text in (("source",source),("audit",audit)):
            fp = fingerprint(text)
            eq("selected_complete_text_size:"+str(i)+":"+role, fp["bytes"], target[role+"_bytes"])
            eq("selected_complete_text_sha:"+str(i)+":"+role, fp["sha256"], target[role+"_sha256"])
            eq("actual_complete_review_text_binding:"+str(i)+":"+role, review[role], {"file":target[role+"_file"].split("/")[-1],**fp,"selected_commit":SOURCE_SELECTED})
            eq("actual_imports:"+str(i)+":"+role, re.findall(r"(?m)^import\s+(\S+)\s*$",text), target[role+"_imports"])
        source_prints = re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",source)
        audit_prints = re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit)
        eq("exact_source_print_mapping:"+str(i), source_prints, [short])
        eq("exact_literal_audit_print_mapping:"+str(i), audit_prints, [short if i == 0 else endpoint["endpoint"]])
        eq("explicit_short_axiom_alias:"+str(i), target["audit_print_names"], {endpoint["endpoint"]:audit_prints[0]})
        eq("source_not_native_approval:"+str(i), [review["native_acceptance"],review["new_object"],review["static_verification"]["exact_native_scope_approved"]], [None,None,False])
        qualification = review["qualifications"]
        eq("old_combined_review_not_relabelled:"+str(i), [qualification["prior_combined_generic_review"]["blob"],qualification["prior_combined_generic_review"]["status"],qualification["prior_combined_generic_review"]["not_relabelled"]], ["27edb8612aa9e6896ab2b0ec86d7556f6573decf","PASS_SOURCE_REVIEW_WITH_KNOWN_FAILED_IMPORTED_DEPENDENCY",True])
        eq("actual_generic_execution_delegation:"+str(i), qualification["generic_execution_ownership"], {"historical_owner":179,"delegation_event":9935,"current_delegated_owner":64,"new_execution_observed_by_review":False})
    eq("generic_Foundation_only", targets[0]["source_imports"], ["P196.Foundations.LychrelDigitSums"])
    eq("consumer_only_current_dependencies", targets[1]["source_imports"], [PREFIX+"OuterElevenTenEightSeventeenFourteenFifthColumnSupport",MODULES[0]])
    source_bindings = read("SOURCE_CURRENT_BINDINGS.json")
    eq("source_review_all_complete_bodies", len(source_bindings["files"]), 33)
    for row in source_bindings["files"]:
        same_pin("complete_source_authority:"+row["current_path"], files[row["current_path"]], row)
    eq("source_review_completed_count", source_bindings["complete_review_additions"], 12)

    closure = read("EXACT_SOURCE_CLOSURE.json")
    graph = closure["graph"]
    eq("accepted_graph_exact", closure["accepted_graph"], {r["module"]:r["imports"] for r in manifest["imports"]})
    eq("target_graph_exact", closure["target_graph"], {r["module"]:r["source_imports"] for r in targets})
    eq("complete_graph_exact", graph, {**closure["accepted_graph"],**closure["target_graph"]})
    eq("current_exact_graph_counts", [len(graph),sum(d.startswith("P196.") for ds in graph.values() for d in ds),sum(d == "Std" for ds in graph.values() for d in ds)], [56,93,5])
    reached, active = set(), set()
    def visit(name):
        if name == "Std":
            return
        ck("reachable_project_node:"+name, name in graph)
        ck("acyclic_project_node:"+name, name not in active)
        if name in reached or name in active or name not in graph:
            return
        active.add(name)
        for dep in graph[name]: visit(dep)
        active.remove(name);reached.add(name)
    visit(MODULES[-1])
    eq("no_extra_project_nodes", reached, set(graph))
    ordered = closure["topological_order"]
    eq("full_topological_inventory", set(ordered), set(graph))
    for name,deps in graph.items():
        ck("topological_order:"+name, all(d == "Std" or ordered.index(d) < ordered.index(name) for d in deps))
    context = read("source_context/CURRENT_SOURCE_CLOSURE.json")
    eq("genuine_source_context_graph", graph, dict(context["graph"]))
    context_records = {r["module"]:r for r in context["accepted_records"]}
    eq("genuine_source_context_module_set", set(context_records), {r["module"] for r in manifest["imports"]})
    for record in manifest["imports"]:
        expected = context_records[record["module"]]
        eq("genuine_source_context_exact_providers:"+record["module"], {k:record[k] for k in ("module","imports","source","object")}, {k:expected[k] for k in ("module","imports","source","object")})
    eq("genuine_context_source_receipt", read("source_context/ACCEPTED_THREE_ORIGINAL_RECEIPT.json"), admission)

    controller, workflow = files["run_gate.py"], files["WORKFLOW.yml"]
    for label, snippet in data["reviewed_code_markers"]["controller"].items():
        ck("reviewed_controller_semantic_boundary:"+label, snippet in controller)
    for label, snippet in data["reviewed_code_markers"]["workflow"].items():
        ck("reviewed_workflow_semantic_boundary:"+label, snippet in workflow)
    policy = read("OUTPUT_AND_PRESERVATION_POLICY.json")
    eq("output_scope", policy["scope"], SCOPE)
    eq("sequential_target_order", policy["new_target_order"], MODULES)
    eq("stage_order", policy["stage_order"], ["compile","official_replay","imported_audit"])
    eq("maximum_six_processes", policy["maximum_new_native_launches"], 6)
    ck("stop_at_first_failure", policy["stop_at_first_failed_target_or_stage"] is True)
    eq("restore_only_accepted_count", policy["already_accepted_inputs_restore_only"], 54)
    eq("no_old_compilation_or_replay", [policy["old_source_compilations"],policy["old_replays"]], [0,0])
    ck("retain_earlier_objects_without_admission", policy["keep_all_completed_target_objects_and_receipts_for_separate_original_admission"] is True and policy["partial_success_is_not_automatic_admission"] is True)
    eq("current_projection_census", len(policy["exact_projection"]), 15)
    eq("projection_outer_wall_limit", policy["outer_job_minutes"], 150)
    eq("projection_resources", policy["resources"], LIMITS)
    eq("original_transport_failure_preserved", policy["prior_original_log_transport_failure_preserved"], "Transport closed, no complete raw log string; no retry.")
    eq("author_execution_zero", policy["execution_performed_by_author"], 0)

    config_delta = read("CONFIG_DELTA.json")
    eq("complete_config_inverse_group_count", len(config_delta["groups"]), 18)
    old_config = {k:v for k,v in prior_pins.items() if k != "files"}
    new_config = {k:v for k,v in pins.items() if k != "files"}
    state = dict(old_config)
    for group in config_delta["groups"]:
        key = group["key"]
        eq("config_forward_presence:"+key, key in state, group["had_before"])
        if group["had_before"]:
            eq("config_forward_old_value:"+key, state[key], group["before"])
        if group["had_after"]:
            state[key] = group["after"]
        else:
            state.pop(key, None)
    eq("complete_nonfile_config_forward", state, new_config)
    for group in reversed(config_delta["groups"]):
        key = group["key"]
        eq("config_inverse_presence:"+key, key in state, group["had_after"])
        if group["had_after"]:
            eq("config_inverse_new_value:"+key, state[key], group["after"])
        if group["had_before"]:
            state[key] = group["before"]
        else:
            state.pop(key, None)
    eq("complete_nonfile_config_inverse", state, old_config)
    requirements = read("CONTROL_REVIEW_REQUIREMENTS.json")
    eq("actual_current_required_status", requirements["required_status"], "PASS_FOURTEEN_THREE_ZERO_CUT54_SOURCE_CONTROL_REVIEW_INACTIVE")
    eq("actual_required_scope", requirements["approved_scope"], SCOPE)
    eq("actual_required_limits", requirements["limits"], LIMITS)
    eq("actual_required_claim", requirements["current_claim"], task)
    eq("actual_required_code_paths", requirements["code_files"], CODE)
    eq("actual_required_code_hashes", requirements["approved_code_sha256"], {p:pins["files"][p] for p in CODE})
    eq("actual_required_source_authorities", requirements["source_authorities"], pins["source_authorities"])
    eq("actual_required_counts", [requirements["current_file_count"],requirements["pin_count"],requirements["immutable_approval_count"]], [len(rows),len(pins["files"]),len(pins["files"])-1])
    eq("actual_required_approval_exclusion", requirements["immutable_approval_excludes_only"], "INDEPENDENT_CONTROL_REVIEW.json")
    eq("actual_required_descriptor_keys", requirements["descriptor_exact_keys"], ["file","sha256"])
    eq("actual_required_whole_inverse_counts", [requirements[k] for k in ("controller_inverse_groups","workflow_inverse_groups","config_inverse_groups","source_binding_inverse_groups")], [9,8,18,5])
    eq("actual_required_handoff", requirements["approved_handoff_file"], "ACCEPTED54_HANDOFF.json")
    body_map = read("BODY_BINDINGS.json")
    eq("whole_manifest_alias", files["BODY_BINDINGS.json"], files["SOURCE_MANIFEST.json"])
    eq("explicit_map_self_exclusions", body_map["excluded"], ["SOURCE_MANIFEST.json","BODY_BINDINGS.json","gate_pins.json"])
    eq("whole_body_map_count", [len(body_map["rows"]),body_map["current_total_files"]], [len(rows)-3,len(rows)])
    eq("whole_body_map_paths", {r["path"] for r in body_map["rows"]}, set(rowmap)-set(body_map["excluded"]))
    for row in body_map["rows"]:
        eq("whole_body_map_actual_git_identity:"+row["path"], row, rowmap[row["path"]])
    retained = read("UNFINALIZED54_RETENTION.json")
    eq("preserved_unfinalized_commit", retained["baseline_commit"], "cfc7f7b912fa93b53f3491ec7897a7e7712e807e")
    eq("preserved_unfinalized_tree", retained["baseline_packet_tree"], "72dc31a2d94676afae13619b25223682d0cd2e1b")
    ck("pending_history_not_relabelled", retained["historical_pending_labels_preserved"] is True)
    moved = {r["original_path"]:r for r in retained["current_changed_original_copies"]}
    prior_map = read("PREPARATION_BODY_BINDINGS.json")
    for row in prior_map["rows"]:
        current_path = moved.get(row["path"], {}).get("current_path",row["path"])
        actual = rowmap[current_path]
        eq("unfinalized_whole_body_preserved:"+row["path"], {k:row[k] for k in ("mode","bytes","sha256","git_blob_sha1")}, {k:actual[k] for k in ("mode","bytes","sha256","git_blob_sha1")})
    finalization = read("FINALIZATION_CONTRACT.json")
    ck("root_only_finalization_intake", finalization["root_only_dispatch_and_intake"] is True)
    ck("strict_new_fence_requires_amendment", finalization["claim_recovery_requires_explicit_current_authority_amendment"] is True)
    eq("finalization_current_review_pending", finalization["status"], "PENDING_GENUINE_CURRENT_INDEPENDENT_CONTROL_REVIEW")
    eq("provider_availability_not_overclaimed", read("READINESS.json")["later_repository_provider_availability"], "UNKNOWN_NOT_PROBED_BY_AUTHOR")
    eq("source_context_old_manifest_whole", files["source_context/ORIGINAL_ACCEPTED51_MANIFEST.json"], files["original51/accepted_imports.json"])

    failed = [r for r in checks if not r["passed"]]
    return {"schema":1,"status":"PASS_CURRENT54_CONTROL_DATA_REVIEW_INACTIVE" if not failed else "FAIL_CURRENT54_CONTROL_DATA_REVIEW",
            "candidate":config,"check_count":len(checks),"failed":len(failed),"checks":checks,
            "scope":SCOPE,"limits":LIMITS,"reviewed_code_paths":CODE,
            "project_code_executed":False,"native_or_model_executed":False,"original_acquisitions":0,"ref_mutations":0}


if __name__ == "__main__":
    source = json.loads(Path(sys.argv[1]).read_text())
    result = verify(source)
    Path(sys.argv[2]).write_text(json.dumps(result,indent=2,ensure_ascii=False)+"\n")
    print(json.dumps({k:result[k] for k in ("status","check_count","failed")}))
    sys.exit(bool(result["failed"]))
