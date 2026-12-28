    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, checks = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_checks"))
    source_api, source_dependencies = bound("source_api"), bound("source_dependencies")
    author_custody = bound("source_author_custody")
    need(specification["schema"] == "e8-upper-tail-ten-sixth625-closed-source-descriptor-v1" and
         specification["status"] == "EXACT_SOURCE_AND_GENUINE_REVIEW_CLOSED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 1 and
         specification["scope"] == {
            "target_count": 1, "endpoint_count": 2, "endpoint_counts": [2], "same_cohort_imports": [],
            "union_dependency_count": 105, "original_dependency_count": 102, "accepted_tail_count": 1,
            "accepted_carry_count": 1, "accepted_sixth_count": 1,
            "pending_external_source_dependencies": [], "all_original_hypotheses_preserved": True,
            "accepted_tail_is_not_target": True, "accepted_carry_is_not_target": True,
            "accepted_sixth_is_not_target": True} and
         specification["actual_source_freeze"] is None and specification["native_result"] is None,
         "Closed UpperTail source descriptor differs")
    source_pin = {key: specification["targets"][0][key] for key in ("git_blob", "sha256", "bytes")}
    need(packet["schema"] == "p196.e8-upper-tail-ten-refinement-source-packet.v1" and
         packet["status"] == "FROZEN_SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW" and
         packet["selected_module"] == TARGET_ORDER[0] and
         packet["selected_source"] == source_api["source"] == peer["source"] ==
         author_custody["source"] == source_pin and
         len(source_api["own_declarations"]) == 8 and
         packet["complete_supplier_spans"] == len(source_api["supplier_declarations"]) == 93 and
         packet["private_aliases"] == len(source_api["private_aliases"]) == 25 and
         packet["source_api"] == text_pin("source_api") and
         packet["dependencies"] == text_pin("source_dependencies") and
         source_api["schema"] == "p196.e8-upper-tail-ten-refinement-source-api.v1" and
         source_api["status"] == "COMPLETE_EXACT_TEXT_INTERFACES_SOURCE_ONLY_UNCOMPILED" and
         source_api["module"] == TARGET_ORDER[0] and
         source_api["imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         source_api["options"] == TARGET_BINDINGS[TARGET_ORDER[0]]["options"] and
         source_api["public_endpoint_names"] == packet["public_endpoints"] ==
         TARGET_BINDINGS[TARGET_ORDER[0]]["endpoints"] and
         source_api["compile_executed"] is False and source_api["new_accepted_theorems"] == 0 and
         all(packet["actions"][key] is False for key in
             ("Lean_compile", "accepted_recompile", "accepted_replay", "runtime", "original_acquisition",
              "opaque_body_read", "LOCAL_body_get", "refs")),
         "Exact original UpperTail source packet or complete API differs")
    public_headers = [{"name": item["name"], "header": item["header"]}
                      for item in source_api["own_declarations"]
                      if item["kind"] == "theorem" and item["private"] is False]
    need(peer["schema"] == "p196.e8-upper-tail-ten-genuine-source-review.v1" and
         peer["status"] ==
         "PASS_GENUINE_MATHEMATICS_SOURCE_API_DEPENDENCY_TREE_AND_FULL_AUTHOR_CUSTODY_UNCOMPILED" and
         peer["reviewer"] == "periodic_gluing" and
         peer["source_packet"] == text_pin("source_packet") and
         peer["source_api"] == packet["source_api"] and peer["dependencies"] == packet["dependencies"] and
         peer["module"] == TARGET_ORDER[0] and
         peer["public_endpoints"] == source_api["public_endpoint_names"] and
         peer["exact_public_headers"] == public_headers and
         peer["scope"]["compiled"] is False and peer["scope"]["new_kernel_acceptance"] is False and
         peer["scope"]["no_map_union"] is True and
         peer["blockers"] == peer["source_changes_requested"] == peer["metadata_changes_requested"] == [] and
         peer["check_count"] == 3319 and peer["failed_check_count"] == 0 and
         all(type(peer["actions"][key]) is int and peer["actions"][key] == 0 for key in
             ("compiler_invocations", "checker_invocations", "accepted_proof_replays", "runtime_actions",
              "original_requests", "log_requests", "opaque_body_reads",
              "local_source_commit_gets", "ref_actions")),
         "Exact complete UpperTail genuine source review differs")
    need(checks["schema"] == "p196.e8-upper-tail-ten-genuine-independent-checks.v1" and
         checks["status"] == "PASS_ALL_CURRENT_INDEPENDENT_CHECKS" and
         checks["pass"] == len(checks["checks"]) == 3319 and checks["fail"] == 0 and
         checks["compiler_invocations"] == 0 and all(item["pass"] is True for item in checks["checks"]) and
         checks["source"] == source_pin and checks["api"] == text_pin("source_api") and
         checks["dependencies"] == text_pin("source_dependencies") and
         peer["independent_checks"] == specification["current_source_checks"] == text_pin("source_checks") and
         specification["current_source_review"] == text_pin("source_review") and
         specification["source_packet"] == text_pin("source_packet") and
         specification["source_api"] == text_pin("source_api") and
         specification["source_dependencies"] == text_pin("source_dependencies") and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_checks"] == STAGING["source_checks"],
         "Complete source-review checks or current source bindings differ")
    need(author_custody["schema"] == "p196.e8-upper-tail-ten-refinement-author-custody.v1" and
         author_custody["status"] == "CLOSED_FULL_ORDINARY_SOURCE_UNIT_UNCOMPILED" and
         author_custody["packet"] == peer["source_packet"] and
         author_custody["api"] == peer["source_api"] and author_custody["dependencies"] == peer["dependencies"] and
         author_custody["scope"]["new_target_uncompiled"] is True and
         author_custody["candidate"]["commit"] == peer["candidate"]["commit"] and
         author_custody["candidate"]["tree"] == peer["candidate"]["tree"] and
         author_custody["candidate"]["parent"] == peer["candidate"]["sole_parent"] and
         specification["source_author_custody"] == text_pin("source_author_custody") and
         isinstance(specification["source_peer_final_custody_locator"], dict) and
         set(specification["source_peer_final_custody_locator"]) == {"git_blob", "sha256", "bytes"},
         "Exact historical author custody or final peer custody binding differs")
    admission, parent_admission, sixth_proof, carry_proof, tail_proof, bindings = (bound(key) for key in
        ("root_admission", "parent_admission", "Sixth_root_proof",
         "Carry_root_proof", "Tail_root_proof", "input_bindings"))
    sixth_module = "P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"
    carry_module = "P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement"
    tail_module = "P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction"
    need(admission["schema"] == "p196.e8.sixth-on-carry625-actual-input-root-admission.v1" and
         admission["status"] ==
         "ACCEPTED_EXACT_ACTUAL625_INPUT_EXTENDING_ACTUAL_CARRY624_WITH_PREVIOUSLY_ACCEPTED_SIXTH03" and
         admission["actual_input"]["kind"] == "ACTUAL_SIXTH_ON_CARRY625" and
         admission["actual_input"]["pairs"] == 625 and
         admission["actual_input"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         admission["actual_input"]["receipt"]["sha256"] == ACCEPTED["intake_receipt_sha256"] and
         admission["actual_input"]["plan"]["sha256"] == ACCEPTED["source_plan_sha256"] and
         admission["parent"]["all624_complete_records_unchanged"] is True and
         admission["parent"]["admission"] == text_pin("parent_admission") and
         admission["added"]["module"] == sixth_module and
         admission["added"]["prior_lean_admission"] == text_pin("Sixth_root_proof") and
         admission["added"]["proof_reused_without_recompilation"] is True and
         admission["added"]["new_mathematical_credit"] == 0 and
         bindings["input"] == ACCEPTED and bindings["root_admission"] == text_pin("root_admission") and
         bindings["no_input_union"] is True and bindings["accepted_Sixth"] == admission["added"] and
         bindings["current_controller"] ==
         {"git_blob": "279f66538bac846a5d49278ae81989fc8f0a1c80",
          "sha256": INPUT_VALIDATOR_SHA, "bytes": NATIVE_RESULT_INTAKE["bytes"]} and
         specification["root_admission"] == specification["historical_runtime_obligation_resolved_by"] ==
         text_pin("root_admission"),
         "Exact actual625 source/object admission differs")
    need(parent_admission["schema"] == "p196.e8-actual-carry-tail624-original-intake-root-admission.v1" and
         parent_admission["status"] == "ACCEPTED_DISTINCT_CARRY_DERIVED_TAIL624_FROM_EXACT_ORIGINAL_OUTPUT" and
         parent_admission["actual_input"]["pairs"] == 624 and
         parent_admission["actual_input"]["map"] == admission["parent"]["map"] and
         parent_admission["actual_input"]["receipt"] == admission["parent"]["receipt"] and
         parent_admission["predecessor"]["all623_complete_records_unchanged"] is True and
         parent_admission["added_module"]["module"] == carry_module and
         parent_admission["added_module"]["established_acceptance"] == text_pin("Carry_root_proof") and
         carry_proof["schema"] == "p196.e8-carry08-root-passed-prefix-admission.v1" and
         carry_proof["status"] == "ACCEPTED_EXACT_ONE_MODULE_SIX_ENDPOINT_PREFIX" and
         carry_proof["accepted_module"] == carry_module and
         carry_proof["accepted_source"] == parent_admission["added_module"]["source"] and
         carry_proof["accepted_object"] == parent_admission["added_module"]["object"] and
         tail_proof["schema"] == "e8-tail-original-passed-prefix-root-acceptance-v1" and
         tail_proof["status"] == "LEAN_VERIFIED_THREE_CONDITIONAL_TAIL_ENDPOINTS" and
         sixth_proof["status"] == "ACCEPTED_LEAN_KERNEL_VERIFIED_EXACT_ONE_MODULE_ONE_ENDPOINT" and
         sixth_proof["module"] == sixth_module and
         sixth_proof["source"] == admission["added"]["source"] and
         sixth_proof["object"] == admission["added"]["object"] and
         sixth_proof["endpoint"] == admission["added"]["endpoint"] and
         not {sixth_module, carry_module, tail_module}.intersection(TARGET_BINDINGS),
         "Accepted Sixth, Carry or Tail proof identities differ")
    need(source_dependencies["schema"] == "p196.e8-upper-tail-ten-refinement-source-dependencies.v1" and
         source_dependencies["status"] == "COMPLETE_LOGICAL_SOURCE_CLOSURE_WITH_SEPARATE_ACCEPTED_SIXTH_HISTORY" and
         source_dependencies["separately_accepted_Sixth"]["source"] == sixth_proof["source"] and
         source_dependencies["separately_accepted_Sixth"]["object"] == sixth_proof["object"] and
         source_dependencies["separately_accepted_Sixth"]["root_acceptance"] == text_pin("Sixth_root_proof") and
         source_api["actual_sixth_attachment_reuse"]["source"] == sixth_proof["source"] and
         source_dependencies["pending_provider_count"] == 0 and
         len(source_dependencies["complete_accepted_base_records"]) == 104,
         "Source-reviewed Sixth import differs from accepted exact input")
    for name, original in zip(TARGET_ORDER, specification["targets"]):
        target = TARGET_BINDINGS[name]
        need(all(original[key] == target[key] for key in ("module", "path", "sha256", "bytes",
                 "imports", "endpoints", "options", "classification", "definition_only")) and
             original["actual_acceptance"] is False and target["new_mathematical_credit"] is True,
             "Fixed mathematical source descriptor differs")
        source_path = regular(bundle, "source/" + name.replace(".", "/") + ".lean")
        need(sha(source_path) == target["sha256"] and source_path.stat().st_size == target["bytes"],
             "Mathematical source bytes differ")
        text = source_path.read_text(encoding="utf-8")
        need(re.findall(r"^import (\S+)$", text, re.M) == target["imports"] and
             re.findall(r"^set_option .+$", text, re.M) == target["options"] and
             re.findall(r"^namespace (\S+)$", text, re.M) == [original["namespace"]],
             "Source imports, options or namespace differ")
        scoped_endpoints(text, target["endpoints"], False)
        need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
             "Unacceptable source token")
        need([item["endpoint"] for item in original["intended_types"]] == target["endpoints"] and
             [item["header"] for item in peer["exact_public_headers"]] ==
             [item["source_header"] for item in original["intended_types"]] and
             all(text.count(item["source_header"]) == 1 for item in original["intended_types"]) and
             all(text.count(item["header"]) == text.count(item["text"]) == 1
                 for item in source_api["own_declarations"]),
             "Complete source declarations or public statement differ")
    accepted_root = c["root"] / "accepted_sixth_carry625/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 625 and not set(TARGET_ORDER) & set(accepted), "Accepted target repetition")
    complete = bound("complete105_binding")
    need(complete["schema"] == "p196.e8-upper-tail-ten-sixth625-complete105.v1" and
         complete["count"] == len(complete["records"]) == 105 and
         complete["original_record_count"] == 102 and
         complete["accepted_tail_count"] == complete["accepted_carry_count"] ==
         complete["accepted_sixth_count"] == 1 and
         complete["canonical_map_created"] is False and complete["input_union"] is False and
         complete["input"] == ACCEPTED and complete["all_original104_records_exact"] is True and
         complete["admission"] == text_pin("root_admission") and
         complete["compiler_imports"] == ["Lean.PrivateName", "Std"] and
         specification["complete105"] == bindings["complete105"] == text_pin("complete105_binding"),
         "Exact accepted105 record scope differs")
    ordered = complete["ordered_required_modules"]
    positions = {module: index for index, module in enumerate(ordered)}
    need(len(ordered) == len(positions) == 105 and set(ordered) == set(complete["records"]) and
         all(not child.startswith("P196.") or
             child in positions and positions[child] < positions[module]
             for module, record in complete["records"].items() for child in record["imports"]) and
         source_dependencies["full_logical_order"] == ordered + TARGET_ORDER,
         "Required105 dependency-before-consumer order differs")
    for name, record in complete["records"].items():
        need(name in accepted and accepted[name] == record, "Complete accepted record changed: " + name)
    need(all(complete["records"].get(name) == record for name, record in
             source_dependencies["complete_accepted_base_records"].items()) and
         accepted[sixth_module] == admission["added"]["exact_record"],
         "Original104 source records or the sole accepted Sixth supplement changed")
    for module, proof, source_key, object_key in (
            (sixth_module, sixth_proof, "source", "object"),
            (carry_module, carry_proof, "accepted_source", "accepted_object"),
            (tail_module, tail_proof, "source", "object")):
        record = accepted[module]
        need(record["source_sha256"] == proof[source_key]["sha256"] and
             record["object_sha256"] == proof[object_key]["sha256"],
             "Accepted source/object identity differs: " + module)
        pinned(accepted_root / "payload",
            {"path": record["source"], "sha256": record["source_sha256"], "bytes": proof[source_key]["bytes"]})
        pinned(accepted_root / "payload",
            {"path": record["object"], "sha256": record["object_sha256"], "bytes": proof[object_key]["bytes"]})
    supplier_texts, supplier_keys, source_pool = {}, {}, {TARGET_ORDER[0]: text}
    for item in source_api["complete_supplier_files"]:
        record = accepted[item["module"]]
        need(record["source_sha256"] == item["pin"]["sha256"], "Accepted API source differs")
        path = pinned(accepted_root / "payload",
            {"path": record["source"], "sha256": record["source_sha256"], "bytes": item["pin"]["bytes"]})
        supplier_texts[item["module"]] = path.read_text(encoding="utf-8")
        supplier_keys[item["role"]] = item["module"]
        source_pool[item["module"]] = supplier_texts[item["module"]]
    need(len(supplier_texts) == 16 and len(supplier_keys) == 16 and
         all(supplier_texts[item["module"]].count(item["text"]) == 1 and
             supplier_texts[item["module"]].count(item["header"]) == 1
             for item in source_api["supplier_declarations"]) and
         all(supplier_texts[carry_module].count(item["statement"]) == 1
             for item in carry_proof["public_statements"]),
         "Complete accepted supplier bodies or Carry interface differs")
    declarations = source_api["own_declarations"] + source_api["supplier_declarations"]
    for item in source_api["private_aliases"]:
        private_declarations = [entry for entry in source_api["supplier_declarations"]
            if entry["module"] == item["supplier_module"] and
               entry["name"] == item["supplier_declaration"] and
               entry["complete_body_computed_pin"] == item["supplier_body_computed_pin"]]
        need(len(private_declarations) == 1, "Private-name supplier declaration is not unique")
        declaration = private_declarations[0]
        need(item["supplier_module"] in supplier_texts and
             declaration["source"] == item["supplier_source"] and declaration["private"] is True and
             supplier_texts[item["supplier_module"]].count(declaration["text"]) == 1 and
             re.search(r"(?m)^private (?:theorem|def) " +
                       re.escape(item["private_name"].split(".")[-1]) + r"\b", declaration["text"]) and
             item["defining_module"] in source_pool,
             "Exact private-name declaration supplier differs")
        macros = [entry for entry in declarations
            if entry["kind"] == "macro" and entry["name"] == item["alias"] and
               entry["complete_body_computed_pin"] == item["complete_alias_computed_pin"]]
        need(len(macros) == 1 and
             source_pool[item["defining_module"]].count(macros[0]["text"]) == 1 and
             re.findall(r"\x60([A-Za-z0-9_.]+)", macros[0]["text"]) ==
             [item["supplier_module"], item["private_name"]],
             "Complete private-name macro body or module binding differs")
