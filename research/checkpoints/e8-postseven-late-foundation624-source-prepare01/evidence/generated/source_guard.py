def validate_primitive_plan(c, bundle, new):
    need(accepted_metadata(c) == ACCEPTED, "Actual Foundation624 metadata changed")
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
               "postseven_late_foundation624_staging"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE and
         new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the fixed PostSeven then Late source plan is allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == INPUT_VALIDATOR_SHA and
         new["intake_path"] == INPUT_VALIDATOR_PATH and new["utility_sha256"] == UTILITY and
         new["historical_required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258} and
         new["required_result_intake"] == NATIVE_RESULT_INTAKE,
         "Original gate or current Foundation624 validator differs")
    need(new["historical_Crop_native_required_result_intake"] ==
         {"path": INPUT_VALIDATOR_PATH,
          "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
          "bytes": 73969}, "Historical Crop native controller changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 624, "intake_source_sha256": INPUT_VALIDATOR_SHA,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual Foundation624 validation authority differs")
    extra = [{key: item[key] for key in ("path", "sha256", "bytes")}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    controls = [{key: item[key] for key in ("path", "sha256", "bytes")}
                for item in SOURCE_CONTROL_BINDINGS]
    need(len(old["evidence"]) == 465 and new["evidence"] == old["evidence"] + extra and
         len(old["support_files"]) == 21 and new["support_files"] == old["support_files"] + controls,
         "Original465 evidence or original21 support dictionaries changed")
    stage = new["postseven_late_foundation624_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_FOUNDATION624_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 102 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["original_dependency_count"] == 100 and stage["accepted_crop_count"] == 1 and
         stage["accepted_foundation_count"] == 1 and stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] ==
         [{"module": TARGET_ORDER[1], "imports": [TARGET_ORDER[0]]}] and
         stage["endpoint_counts"] == [2, 2] and stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all102_required_imports_must_equal_actual_restored_map"] is True and
         stage["no_accepted_proof_repetition"] is True and stage["all_public_types_preserved"] is True and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_API"] == STAGING["source_api"] and
         stage["actual_input_admission"] == STAGING["root_admission"],
         "Exact accepted102 and ordered pending pair binding differs")
    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, api, deps = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_api", "source_dependencies"))
    need(specification["schema"] == "e8-postseven-late-foundation624-closed-source-descriptor-v1" and
         specification["status"] == "EXACT_SOURCE_AND_GENUINE_REVIEW_CLOSED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 2 and
         specification["scope"] == {
            "target_count": 2, "endpoint_count": 4, "endpoint_counts": [2, 2],
            "same_cohort_imports": [{"module": TARGET_ORDER[1], "imports": [TARGET_ORDER[0]]}],
            "union_dependency_count": 102, "original_dependency_count": 100,
            "accepted_crop_count": 1, "accepted_foundation_count": 1,
            "pending_external_source_dependencies": [], "all_original_hypotheses_preserved": True,
            "accepted_foundation_is_not_target": True} and
         specification["actual_source_freeze"] is None and specification["native_result"] is None,
         "Closed source-pair descriptor differs")
    need(peer["schema"] == "p196.e8.postseven-late.root-context-review.v1" and
         peer["status"] == "PASS_CURRENT_CONTEXT_API_AND_CUSTODY_REUSING_PRIOR_GENUINE_UNCOMPILED" and
         peer["packet"] == specification["source_packet"] == text_pin("source_packet") and
         peer["complete_API"] == specification["source_api"] == text_pin("source_api") and
         peer["dependencies"] == specification["source_dependencies"] == text_pin("source_dependencies") and
         peer["root_checks"] == 228 and peer["author_checks_reproduced"] == 978 and
         peer["fresh_tree_checks"] == 426 and peer["total_current_checks"] == 1632 and peer["failed"] == 0 and
         peer["blockers"] == peer["source_changes_requested"] == peer["metadata_changes_requested"] == [] and
         peer["compiler_calls"] == peer["kernel_replays"] == peer["original_calls"] == peer["opaque_reads"] ==
         peer["local_source_gets"] == peer["refs"] == 0 and
         peer["author_manifest"] == text_pin("source_author_manifest") and
         peer["author_custody"] == text_pin("source_author_custody") and
         peer["prior_genuine_reuse"] == text_pin("prior_pair_review") and
         specification["current_source_review"] == text_pin("source_review"),
         "Genuine source-pair authority or its exact scope differs")
    need(packet["schema"] == "p196.postseven-late.accepted-foundation-source-pair-packet.v1" and
         packet["status"] == "SOURCE_API_DEPENDENCY_PAIR_UNCOMPILED" and
         packet["target_order"] == TARGET_ORDER and packet["target_count"] == 2 and
         packet["endpoint_count"] == 4 and packet["endpoint_counts"] == [2, 2] and
         packet["complete_API"] == text_pin("source_api") and
         packet["complete_dependencies"] == text_pin("source_dependencies") and
         packet["accepted_foundation_record"] == text_pin("foundation_record") and
         packet["accepted_foundation_root"] == text_pin("foundation_root") and
         packet["source_edits"] == packet["public_statement_edits"] == packet["proof_body_edits"] == 0,
         "Frozen source-pair packet differs")
    need(api["ordered_modules"] == TARGET_ORDER and api["target_count"] == 2 and
         api["public_endpoint_count"] == 4 and api["endpoint_counts"] == [2, 2] and
         api["dependency_packet"] == text_pin("source_dependencies") and
         api["accepted_foundation_record"] == text_pin("foundation_record") and
         len(api["targets"]) == 2 and deps["original_required_count"] == 101 and
         deps["current_accepted_logical_suppliers"] == 102 and
         deps["pending_targets"] == 2 and deps["current_total"] == 104 and
         deps["no_input_union"] is True,
         "Complete API or logical dependency inventory differs")
    need(bound("post_source_inverse")["after"] == api["targets"][0]["source"] and
         bound("late_source_inverse")["current"] == api["targets"][1]["source"],
         "Exact unchanged source-repair inverses differ")
    admission, foundation_root, foundation_record, bindings, complete, parent623 = (bound(key) for key in
        ("root_admission", "foundation_root", "foundation_record", "input_bindings",
         "complete102_binding", "parent623_authority"))
    foundation = STAGING["accepted_foundation_module"]
    need(admission["schema"] == "p196.e8.root-actual-foundation-on-crop624-admission.v1" and
         admission["status"] == "ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_FOUNDATION" and
         admission["actual"]["count"] == 624 and admission["parent"]["count"] == 623 and
         admission["actual"]["complete_existing_records_unchanged"] == 623 and
         admission["actual"]["added_module"] == foundation and
         admission["actual"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         admission["actual"]["receipt"]["sha256"] == ACCEPTED["intake_receipt_sha256"] and
         admission["actual"]["plan"]["sha256"] == ACCEPTED["source_plan_sha256"] and
         admission["actual"]["required102"] == text_pin("complete102_binding") and
         admission["actual"]["accepted_theorem_root"] == text_pin("foundation_root") and
         admission["verification"]["failed"] == 0 and
         admission["verification"]["all_original623_records_exact"] is True and
         admission["verification"]["current_accepted_foundation_source_and_object_exact"] is True and
         admission["verification"]["excluded_modules"] == TARGET_ORDER and
         bindings["input"] == ACCEPTED and bindings["actual_admission"] ==
         specification["root_admission"] == text_pin("root_admission") and
         bindings["required102"] == text_pin("complete102_binding") and
         bindings["parent_map"] == text_pin("parent623_authority") and
         bindings["no_input_union"] is True and bindings["no_accepted_proof_repetition"] is True and
         bindings["target_order"] == TARGET_ORDER and bindings["actual_new_source_freeze"] is None,
         "Exact actual Foundation624 input admission differs")
    need(foundation_root["schema"] == "p196.e8.seven-eight-foundation.native02.root-acceptance.v1" and
         foundation_root["status"] == "ACCEPTED_EXACT_PASSED_PREFIX_ONE_MODULE_ONE_ENDPOINT" and
         foundation_root["module"] == foundation and foundation_root["accepted_module_count"] == 1 and
         foundation_root["accepted_endpoint_count"] == 1 and
         foundation_root["source"] == packet["accepted_foundation_source"] and
         foundation_root["object"] == packet["accepted_foundation_object"] and
         foundation_root["strict_object_and_replayed_object_identical"] is True and
         foundation_root["source_and_object_unchanged"] is True and
         foundation not in TARGET_BINDINGS and STAGING["accepted_foundation_input_only"] is True and
         foundation_record["module"] == foundation and
         foundation_record["root_acceptance"] == text_pin("foundation_root"),
         "Accepted Foundation proof authority or input-only boundary differs")
    accepted_root = c["root"] / "accepted_foundation624/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 624 and len(parent623) == 623 and
         set(accepted) - set(parent623) == {foundation} and
         all(accepted.get(name) == record for name, record in parent623.items()) and
         not set(TARGET_ORDER) & set(accepted),
         "Original623 preservation, Foundation sole addition or target exclusion differs")
    need(complete["schema"] == "p196.e8.foundation-actual624-required102.v1" and
         complete["record_count"] == len(complete["records"]) == 102 and
         complete["actual_map"] == admission["actual"]["map"] and
         complete["added_accepted_module"] == foundation and complete["accepted_root"] == text_pin("foundation_root") and
         complete["future_target_order"] == TARGET_ORDER and complete["future_targets_compiled"] is False and
         complete["new_input_union_inferred"] is False and
         set(complete["records"]) == set(deps["original_required_records"]) | {foundation} and
         all(complete["records"][name] == record for name, record in deps["original_required_records"].items()),
         "Complete102 records do not extend the exact historical101")
    for name, record in complete["records"].items():
        need(accepted.get(name) == record, "Complete accepted record changed: " + name)
    record = accepted[foundation]
    need(record == admission["actual"]["added_record"] and
         record["source_sha256"] == foundation_root["source"]["sha256"] and
         record["object_sha256"] == foundation_root["object"]["sha256"] and
         record["imports"] == foundation_record["complete_original_source_binding"]["imports"] and
         record["endpoints"] == foundation_record["endpoints"],
         "Accepted Foundation source/object/import/endpoint identity differs")
    for kind in ("source", "object"):
        pinned(accepted_root / "payload",
            {"path": record[kind], "sha256": record[kind + "_sha256"], "bytes": foundation_root[kind]["bytes"]})
    texts = {}
    for position, (original, source_api, reviewed) in enumerate(zip(specification["targets"], api["targets"], peer["sources"])):
        name, target = TARGET_ORDER[position], TARGET_BINDINGS[TARGET_ORDER[position]]
        source_pin = {key: original[key] for key in ("git_blob", "sha256", "bytes")}
        need(original["module"] == source_api["module"] == reviewed["module"] == name and
             source_pin == source_api["source"] == reviewed["source"] and
             all(original[key] == target[key] for key in ("module", "path", "sha256", "bytes",
                 "imports", "endpoints", "options", "classification", "definition_only")) and
             original["actual_acceptance"] is False and target["new_mathematical_credit"] is True and
             source_api["imports"] == reviewed["imports"] == target["imports"] and
             reviewed["endpoints"] == target["endpoints"] and
             reviewed["pending_ancestors"] == original["pending_same_cohort"] ==
             ([] if position == 0 else [TARGET_ORDER[0]]),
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
        need(len(source_api["declarations"]) == (13 if position == 0 else 15) and
             len(source_api["public_types"]) == 2 and
             [original["namespace"] + "." + item["name"] for item in source_api["public_types"]] ==
             source_api["printed_endpoints"] == target["endpoints"] and
             [item["header"] for item in source_api["public_types"]] ==
             [item["source_header"] for item in original["intended_types"]],
             "Exact declaration inventory or public statement differs")
        for item in source_api["declarations"]:
            need(text[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
                 text[item["start_utf16"]:item["type_end_utf16"]] == item["header"] and
                 text.count(item["definition"]) == 1,
                 "Complete source declaration header/body differs")
        suppliers = {}
        for item in source_api["supplier_source_files"]:
            candidates = [module for module, row in accepted.items() if row["source_sha256"] == item["pin"]["sha256"]]
            candidates += [module for module in TARGET_ORDER[:position]
                           if TARGET_BINDINGS[module]["sha256"] == item["pin"]["sha256"]]
            need(len(candidates) == 1 and item["role"] not in suppliers, "Supplier source identity is not unique")
            module = candidates[0]
            if module in texts:
                source_text = texts[module]
            else:
                row = accepted[module]
                source_path = pinned(accepted_root / "payload",
                    {"path": row["source"], "sha256": row["source_sha256"], "bytes": item["pin"]["bytes"]})
                source_text = source_path.read_text(encoding="utf-8")
            suppliers[item["role"]] = (module, item["pin"], source_text)
        need(len(suppliers) == 9 and len(source_api["complete_supplier_declarations"]) ==
             (31 if position == 0 else 26), "Complete supplier inventory differs")
        for item in source_api["complete_supplier_declarations"]:
            module, source_pin, provider = suppliers[item["role"]]
            need(item["source"] == source_pin and provider.count(item["definition"]) == 1 and
                 item["definition"].startswith(item["header"]),
                 "Complete exact supplier declaration differs")
        need(len(source_api["private_aliases"]) == 6, "Private alias inventory differs")
        for item in source_api["private_aliases"]:
            supplier = item["supplier"]
            module, source_pin, provider = suppliers[supplier["role"]]
            need(text[item["start_utf16"]:item["end_utf16"]] == item["text"] and
                 text.count(item["text"]) == 1 and supplier["source"] == source_pin and
                 supplier["private"] is True and provider.count(supplier["definition"]) == 1 and
                 item["supplier_module"] == module,
                 "Exact bound private alias differs")
        if position == 0:
            need(len(source_api["projection_aliases"]) == 6, "Private projection inventory differs")
            for item in source_api["projection_aliases"]:
                need(text[item["start_utf16"]:item["end_utf16"]] == item["text"] and
                     text.count(item["text"]) == 1 and item["supplier_module"] == foundation and
                     item["expected_qualified_projection"] == "_private." + foundation + ".0." +
                     "NeutralNineCap.EightBulkSevenEightPrefixExclusion.PrefixTrace." + item["field"] and
                     ('.str "' + item["field"] + '"') in item["text"],
                     "Exact Foundation private projection macro differs")
        else:
            need(len(source_api["inherited_aliases"]) == 1, "Inherited alias inventory differs")
            item = source_api["inherited_aliases"][0]
            owners = [row for row in suppliers.values() if row[1] == item["defining_source"]]
            provider = suppliers[item["supplier"]["role"]][2]
            need(len(owners) == 1 and
                 owners[0][2].count('macro "' + item["name"] + '"') == 1 and
                 provider.count(item["supplier"]["definition"]) == 1 and
                 item["supplier"]["private"] is True and item["inherited_unchanged"] is True,
                 "Inherited accepted private alias differs")
    need([item["header"] for item in peer["exact_public_types"]] ==
         [item["header"] for source_api in api["targets"] for item in source_api["public_types"]],
         "Root-reviewed complete public types differ")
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
             len(local_seen) == descriptor["required_project_dependency_count"] == 102,
             "Per-source exact accepted/pending ancestor closure differs")
        seen.update(local_seen)
        per_source[name] = len(local_seen)
    need(observed_edges == STAGING["same_cohort_imports"] ==
         [{"module": TARGET_ORDER[1], "imports": [TARGET_ORDER[0]]}] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 102,
         "Exact accepted102 closure and single pending edge differ")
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

