def validate_primitive_plan(c, bundle, new):
    need(accepted_metadata(c) == ACCEPTED, "Actual LEFT624 metadata changed")
    old_path = regular(c["source_repo"], SOURCE_PLAN_PATH)
    need(sha(old_path) == SOURCE_PLAN_SHA and old_path.stat().st_size == SOURCE_PLAN_BYTES,
         "Original LocalColumns source plan changed")
    old = read_json(old_path)
    need(old["native_input"] == PARENT and old["target_order"] == [STAGING["accepted_parent_module"]],
         "Original LocalColumns parent or target changed")
    allowed = {"status", "branch", "proposal_parent_commit", "target_order", "modules", "target_counts",
               "scope", "native_input", "intake_path", "intake_sha256", "actual_intake_control",
               "source_restoration_policy", "evidence", "support_files", "required_result_intake",
               "historical_required_result_intake", "historical_Crop_native_required_result_intake",
               "seam_heads_left624_staging"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE and
         new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the fixed Seam then Heads source plan is allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == INPUT_VALIDATOR_SHA and
         new["intake_path"] == INPUT_VALIDATOR_PATH and new["utility_sha256"] == UTILITY and
         new["historical_required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258} and
         new["required_result_intake"] == NATIVE_RESULT_INTAKE,
         "Original gate or current LEFT624 validator differs")
    need(new["historical_Crop_native_required_result_intake"] ==
         {"path": INPUT_VALIDATOR_PATH,
          "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
          "bytes": 73969}, "Historical Crop native controller changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 624, "intake_source_sha256": INPUT_VALIDATOR_SHA,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual LEFT624 validation authority differs")
    extra = [{key: item[key] for key in ("path", "sha256", "bytes")}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    controls = [{key: item[key] for key in ("path", "sha256", "bytes")}
                for item in SOURCE_CONTROL_BINDINGS]
    need(len(old["evidence"]) == 465 and new["evidence"] == old["evidence"] + extra and
         len(old["support_files"]) == 21 and new["support_files"] == old["support_files"] + controls,
         "Original465 evidence or original21 support dictionaries changed")
    stage = new["seam_heads_left624_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_LEFT624_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 101 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["original_dependency_count"] == 100 and stage["accepted_crop_count"] == 0 and
         stage["accepted_LEFT_count"] == 1 and stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] ==
         [{"module": TARGET_ORDER[1], "imports": [TARGET_ORDER[0]]}] and
         stage["endpoint_counts"] == [3, 3] and stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all101_required_imports_must_equal_actual_restored_map"] is True and
         stage["no_accepted_proof_repetition"] is True and stage["all_public_types_preserved"] is True and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_API"] == STAGING["source_api"] and
         stage["actual_input_admission"] == STAGING["root_admission"],
         "Exact accepted101 and ordered pending pair binding differs")
    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, api, deps, history = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_api",
         "source_dependencies", "historical_source_descriptor"))
    need(specification["schema"] == "p196.e8.seam-heads-left624-runtime-source-descriptor.v1" and
         specification["status"] == "EXACT_SOURCE_GENUINE_REUSED_ACTUAL_LEFT624_BOUND_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 2 and
         specification["scope"]["target_count"] == 2 and
         specification["scope"]["endpoint_count"] == 6 and
         specification["scope"]["endpoint_counts"] == [3, 3] and
         specification["scope"]["union_dependency_count"] == 101 and
         specification["scope"]["original_dependency_count"] == 100 and
         specification["scope"]["accepted_crop_count"] == 0 and
         specification["scope"]["preserved_accepted_crop_count"] == 1 and
         specification["scope"]["accepted_LEFT_count"] == 1 and
         specification["scope"]["pending_external_source_dependencies"] == [] and
         specification["scope"]["LEFT_recompile"] is False and
         specification["scope"]["LEFT_replay"] is False and
         specification["historical_source_descriptor"] == text_pin("historical_source_descriptor") and
         specification["actual_source_freeze"] is None and specification["native_result"] is None,
         "Closed source-pair descriptor or exact101 scope differs")
    need(peer["schema"] == "p196.e8.left-successor-pair.root-genuine-review.v1" and
         peer["status"] == "PASS_SOURCE_PAIR_READY_RUNTIME_INPUT_PENDING" and
         peer["source_packet"] == specification["source_packet"] == text_pin("source_packet") and
         peer["source_API"] == specification["source_api"] == text_pin("source_api") and
         peer["dependencies"] == specification["source_dependencies"] == text_pin("source_dependencies") and
         peer["interface_checks"] == 693 and peer["whole_checks"] == 527 and
         peer["total_checks"] == 1220 and peer["failures"] == 0 and
         peer["blockers"] == peer["source_changes_requested"] == [] and
         peer["compiled"] is False and peer["newly_accepted_endpoints"] == 0 and
         peer["proof_replay"] == peer["original_requests"] == peer["opaque_reads"] == peer["ref_writes"] == 0 and
         peer["checks"] == text_pin("source_review_checks") and
         specification["current_source_review"] == text_pin("source_review"),
         "Exact genuine source-pair authority differs")
    peer_checks = bound("source_review_checks")
    need(peer_checks["failures"] == [] and peer_checks["check_count"] == len(peer_checks["checks"]) == 693 and
         all(item["pass"] is True for item in peer_checks["checks"]),
         "Closed source-interface review checks differ")
    need(packet["schema"] == "p196.e8.left-seam-heads-successor02.source-packet.v1" and
         packet["status"] == "CLOSED_CURRENT_SOURCE_PAIR_UNCOMPILED_RUNTIME_INPUT_PENDING" and
         packet["target_order"] == TARGET_ORDER and packet["target_count"] == 2 and
         packet["endpoint_count"] == 6 and packet["endpoint_counts"] == [3, 3] and
         packet["source_API"] == text_pin("source_api") and
         packet["dependencies"] == text_pin("source_dependencies") and
         packet["source_target_descriptor"] == text_pin("historical_source_descriptor") and
         packet["exact_inverses"] == text_pin("source_inverse") and
         packet["supplier_attachment"] == text_pin("supplier_attachment") and
         packet["source_edits_by_this_author"] == 0 and
         packet["all_12_own_headers_unchanged"] is True and packet["all_6_public_types_unchanged"] is True and
         packet["complete_current_supplier_declarations"] == 89 and
         packet["complete_current_private_aliases"] == 14 and
         packet["current_LEFT_reuse"]["accepted_object"] is None and
         packet["current_LEFT_reuse"]["root_native_acceptance"] is None and
         packet["actual_source_freeze"] is None and packet["actual_native_result"] is None,
         "Preserved historical source-pair packet differs")
    need(api["target_order"] == TARGET_ORDER and api["endpoint_count"] == 6 and
         api["endpoint_counts"] == [3, 3] and api["current_dependencies"] == text_pin("source_dependencies") and
         api["source_target_descriptor"] == text_pin("historical_source_descriptor") and
         len(api["modules"]) == 2 and deps["accepted_required_original_count"] ==
         len(deps["complete_accepted_original_records"]) == 100 and
         deps["required_external_logical_count"] == 101 and deps["logical_module_count"] == 103 and
         deps["source_target_count"] == 2 and deps["source_endpoint_count"] == 6 and
         deps["accepted_object_union_created"] is False,
         "Complete source API or historical logical dependency inventory differs")
    admission, left_root, bindings, complete, parent623 = (bound(key) for key in
        ("root_admission", "left_root", "input_bindings", "complete101_binding", "parent623_authority"))
    left = STAGING["accepted_LEFT_module"]
    need(admission["schema"] == "p196.e8.root-actual-left-on-crop624-admission.v1" and
         admission["status"] == "ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_LEFT" and
         admission["actual"]["count"] == 624 and admission["parent"]["count"] == 623 and
         admission["actual"]["complete_existing_records_unchanged"] == 623 and
         admission["actual"]["added_module"] == left and
         admission["actual"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         admission["actual"]["receipt"]["sha256"] == ACCEPTED["intake_receipt_sha256"] and
         admission["actual"]["plan"]["sha256"] == ACCEPTED["source_plan_sha256"] and
         admission["actual"]["required101"] == text_pin("complete101_binding") and
         admission["actual"]["accepted_theorem_root"] == text_pin("left_root") and
         admission["actual"]["source_pair_review"] == text_pin("source_review") and
         admission["verification"]["failed"] == 0 and
         admission["verification"]["all_original623_records_exact"] is True and
         admission["verification"]["current_accepted_LEFT_source_and_object_exact"] is True and
         admission["verification"]["excluded_modules"] == TARGET_ORDER and
         bindings["input"] == ACCEPTED and bindings["actual_admission"] ==
         specification["root_admission"] == text_pin("root_admission") and
         bindings["required101"] == specification["required101"] == text_pin("complete101_binding") and
         bindings["parent_map"] == text_pin("parent623_authority") and
         bindings["no_input_union"] is True and bindings["no_accepted_proof_repetition"] is True and
         bindings["target_order"] == TARGET_ORDER and bindings["endpoint_counts"] == [3, 3] and
         bindings["required_accepted_count"] == 101 and bindings["current_required_Crop_count"] == 0 and
         bindings["actual_new_source_freeze"] is None,
         "Exact actual LEFT624 input admission differs")
    need(left_root["schema"] == "p196.e8.left-native01.root-accepted-prefix-v1" and
         left_root["status"] == "ACCEPTED_EXACT_PASSED_PREFIX_ONE_MODULE_FIVE_ENDPOINTS" and
         left_root["module"] == left and left_root["accepted_module_count"] == 1 and
         left_root["accepted_endpoint_count"] == len(left_root["endpoints"]) == 5 and
         left_root["source"] == packet["current_LEFT_reuse"]["source"] == deps["left_predecessor"]["source"] and
         left_root["source"] == bindings["accepted_LEFT_source"] and
         left_root["object"] == bindings["accepted_LEFT_object"] and
         left_root["strict_object_and_replayed_object_identical"] is True and
         left_root["source_and_object_unchanged"] is True and
         left not in TARGET_BINDINGS and STAGING["accepted_LEFT_input_only"] is True,
         "Accepted LEFT proof authority or input-only boundary differs")
    accepted_root = c["root"] / "accepted_left624/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 624 and len(parent623) == 623 and
         set(accepted) - set(parent623) == {left} and
         all(accepted.get(name) == record for name, record in parent623.items()) and
         not set(TARGET_ORDER) & set(accepted),
         "Original623 preservation, LEFT sole addition or target exclusion differs")
    need(complete["schema"] == "p196.e8.left-actual624-required101.v1" and
         complete["record_count"] == len(complete["records"]) == 101 and
         complete["actual_map"] == admission["actual"]["map"] and
         complete["added_accepted_module"] == left and complete["accepted_root"] == text_pin("left_root") and
         complete["future_target_order"] == TARGET_ORDER and complete["future_targets_compiled"] is False and
         complete["new_input_union_inferred"] is False and
         set(complete["records"]) == set(deps["complete_accepted_original_records"]) | {left} and
         all(complete["records"][name] == record for name, record in deps["complete_accepted_original_records"].items()),
         "Complete101 records do not extend the exact original100")
    for name, record in complete["records"].items():
        need(accepted.get(name) == record, "Complete accepted record changed: " + name)
    record = accepted[left]
    need(record == admission["actual"]["added_record"] == bindings["accepted_LEFT_complete_record"] and
         record["source_sha256"] == left_root["source"]["sha256"] and
         record["object_sha256"] == left_root["object"]["sha256"] and
         record["imports"] == packet["current_LEFT_reuse"]["imports"] and
         record["endpoints"] == left_root["endpoints"],
         "Accepted LEFT source/object/import/endpoint identity differs")
    for kind in ("source", "object"):
        pinned(accepted_root / "payload",
            {"path": record[kind], "sha256": record[kind + "_sha256"], "bytes": left_root[kind]["bytes"]})
    texts = {}
    for position, (original, source_api, reviewed) in enumerate(zip(specification["targets"], api["modules"], peer["sources"])):
        name, target = TARGET_ORDER[position], TARGET_BINDINGS[TARGET_ORDER[position]]
        source_pin = {key: original[key] for key in ("git_blob", "sha256", "bytes")}
        old_target = history["targets"][position]
        need(original["module"] == source_api["module"] == reviewed["module"] == name and
             source_pin == source_api["source"] == reviewed["source"] == deps["targets"][position]["source"] and
             all(original[key] == target[key] for key in ("module", "path", "sha256", "bytes",
                 "imports", "endpoints", "options", "classification", "definition_only")) and
             all(original[key] == old_target[key] for key in set(original) | set(old_target)
                 if key not in ("required_project_dependency_names", "required_project_dependency_count")) and
             original["actual_acceptance"] is False and target["new_mathematical_credit"] is True and
             source_api["imports"] == target["imports"] and
             [row["name"] for row in reviewed["endpoints"]] == target["endpoints"] and
             original["pending_same_cohort"] == ([] if position == 0 else [TARGET_ORDER[0]]),
             "Fixed source descriptor or pending ancestor differs")
        source_path = regular(bundle, "source/" + name.replace(".", "/") + ".lean")
        need(sha(source_path) == target["sha256"] and source_path.stat().st_size == target["bytes"],
             "Mathematical source bytes differ")
        text = source_path.read_text(encoding="utf-8")
        texts[name] = text
        need(all(ord(char) <= 65535 for char in text), "Unexpected UTF16 coordinate width")
        need(re.findall(r"^import (\S+)$", text, re.M) == target["imports"] and
             re.findall(r"^set_option .+$", text, re.M) == target["options"] and
             re.findall(r"^namespace (\S+)$", text, re.M) == [original["namespace"]],
             "Source imports, options or namespace differ")
        scoped_endpoints(text, target["endpoints"], False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
             "Unacceptable source token")
        need(len(source_api["declarations"]) == (5 if position == 0 else 7) and
             len(source_api["public_types"]) == 3 and
             [item["name"] for item in source_api["public_types"]] ==
             source_api["printed_endpoints"] == target["endpoints"] and
             [item["type"] for item in source_api["public_types"]] ==
             [item["source_header"] for item in original["intended_types"]] ==
             [item["type"] for item in reviewed["endpoints"]] and
             [item["type_pin"] for item in source_api["public_types"]] ==
             [item["statement_pin"] for item in original["intended_types"]] ==
             [item["type_pin"] for item in reviewed["endpoints"]],
             "Exact declaration inventory or complete public statement differs")
        for item in source_api["declarations"]:
            need(0 <= item["start_utf16"] <= item["type_end_utf16"] <= item["end_utf16"] <= len(text) and
                 text[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
                 text[item["start_utf16"]:item["type_end_utf16"]] == item["header"] and
                 item["definition"].startswith(item["header"]) and text.count(item["definition"]) == 1,
                 "Complete source declaration header/body differs")
        for item in source_api["public_types"]:
            need(text[item["start_utf16"]:item["type_end_utf16"]] == item["type"] and
                 item["type_end_utf16"] <= item["end_utf16"] <= len(text),
                 "Complete public type coordinates differ")
        suppliers = {}
        for item in source_api["supplier_source_files"]:
            source_pin = {key: item[key] for key in ("git_blob", "sha256", "bytes")}
            candidates = [module for module, row in accepted.items() if row["source_sha256"] == source_pin["sha256"]]
            candidates += [module for module in TARGET_ORDER[:position]
                           if TARGET_BINDINGS[module]["sha256"] == source_pin["sha256"]]
            need(len(candidates) == 1 and item["role"] not in suppliers, "Supplier source identity is not unique")
            module = candidates[0]
            if module in texts:
                source_text = texts[module]
            else:
                row = accepted[module]
                source_path = pinned(accepted_root / "payload",
                    {"path": row["source"], "sha256": row["source_sha256"], "bytes": source_pin["bytes"]})
                source_text = source_path.read_text(encoding="utf-8")
            suppliers[item["role"]] = (module, source_pin, source_text)
        need(len(suppliers) == (9 if position == 0 else 10) and
             len(source_api["complete_supplier_declarations"]) == (41 if position == 0 else 48),
             "Complete supplier inventory differs")
        for item in source_api["complete_supplier_declarations"]:
            module, source_pin, provider = suppliers[item["role"]]
            need(item["source"] == source_pin and provider.count(item["definition"]) == 1 and
                 item["definition"].startswith(item["header"]) and
                 0 <= item["start_utf16"] <= item["type_end_utf16"] <= item["end_utf16"] <= len(provider) and
                 provider[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
                 provider[item["start_utf16"]:item["type_end_utf16"]] == item["header"],
                 "Complete exact supplier declaration differs")
        need(len(source_api["private_aliases"]) == 7, "Private alias inventory differs")
        for item in source_api["private_aliases"]:
            module, source_pin, provider = suppliers[item["role"]]
            owners = [row for row in source_api["complete_supplier_declarations"]
                      if row["role"] == item["role"] and row["qualified_name"] == item["target"]]
            need(len(owners) == 1 and owners[0]["private"] is True and
                 owners[0]["header"] == item["header"] and owners[0]["header_pin"] == item["header_pin"] and
                 owners[0]["definition_pin"] == item["complete_definition_pin"] and
                 text[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
                 text.count(item["definition"]) == 1 and item["source"] == source_pin and item["module"] == module and
                 re.search(r'macro "' + re.escape(item["token"]) + r'" : term =>\s+pure \(Lean.mkIdent \(Lean.mkPrivateNameCore\s+' +
                           re.escape(chr(96) + module) + r'\s+' + re.escape(chr(96) + item["target"]) + r'\)\)', item["definition"]),
                 "Exact bound private alias differs")
    seen, per_source = set(), {}
    positions = {name: index for index, name in enumerate(TARGET_ORDER)}
    observed_edges = []
    for name in TARGET_ORDER:
        local_seen, local_pending = set(), set()
        def local_visit(child):
            if child in TARGET_BINDINGS:
                need(positions[child] < positions[name], "Same-cohort imports require an earlier pending target")
                if child in local_pending:
                    return
                local_pending.add(child)
                for dependency in TARGET_BINDINGS[child]["imports"]:
                    need(dependency.startswith("P196."), "Unexpected standard same-cohort dependency")
                    local_visit(dependency)
                return
            need(child in accepted, "External dependency must be an original accepted project module")
            if child in local_seen:
                return
            local_seen.add(child)
            for dependency in accepted[child]["imports"]:
                if dependency.startswith("P196."):
                    local_visit(dependency)
        direct_internal = []
        for child in TARGET_BINDINGS[name]["imports"]:
            need(child.startswith("P196."), "No standard direct import is allowed")
            if child in TARGET_BINDINGS:
                direct_internal.append(child)
            local_visit(child)
        if direct_internal:
            observed_edges.append({"module": name, "imports": direct_internal})
        descriptor = next(item for item in specification["targets"] if item["module"] == name)
        need(local_pending == set(descriptor["pending_same_cohort"]) ==
             (set() if positions[name] == 0 else {TARGET_ORDER[0]}) and
             sorted(local_seen) == descriptor["required_project_dependency_names"] and
             len(local_seen) == descriptor["required_project_dependency_count"] == 101,
             "Per-source exact accepted/pending ancestor closure differs")
        seen.update(local_seen)
        per_source[name] = len(local_seen)
    need(observed_edges == STAGING["same_cohort_imports"] ==
         [{"module": TARGET_ORDER[1], "imports": [TARGET_ORDER[0]]}] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 101,
         "Exact accepted101 closure and single pending edge differ")
    need(STAGING["accepted_LEFT_module"] in seen and
         STAGING["context_only_Crop_module"] not in seen and
         STAGING["context_only_Crop_module"] in accepted,
         "Required101 must be original100 plus LEFT, with Crop preserved context-only")
    old_parent = old["modules"][STAGING["accepted_parent_module"]]
    need(old_parent["sha256"] == accepted[STAGING["accepted_parent_module"]]["source_sha256"] ==
         STAGING["accepted_parent_source_sha256"], "Accepted LocalColumns source differs")
    for item in list(old["modules"].values()) + old["evidence"] + old["support_files"]:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    for path, key in ((new["runner_path"], "runner_sha256"), (new["intake_path"], "intake_sha256"),
                      (new["utility_path"], "utility_sha256")):
        need(sha(regular(c["source_repo"], path)) == new[key], "Exact control bytes changed")
    for item in SOURCE_CONTROL_BINDINGS:
        pinned(c["source_repo"], {key: item[key] for key in ("path", "sha256", "bytes")})
    pinned(c["source_repo"], NATIVE_RESULT_INTAKE)
    return {name: accepted[name] for name in sorted(seen)}

