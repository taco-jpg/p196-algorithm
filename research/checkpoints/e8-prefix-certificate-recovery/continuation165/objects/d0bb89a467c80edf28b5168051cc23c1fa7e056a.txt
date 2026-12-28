    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, checks = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_checks"))
    source_api, source_dependencies = bound("source_api"), bound("source_dependencies")
    author_custody = bound("source_author_custody")
    need(specification["schema"] == "e8-phase-nine-seventh-carry625-closed-source-descriptor-v1" and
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
         "Closed Seventh source descriptor differs")
    source_pin = {key: specification["targets"][0][key] for key in ("git_blob", "sha256", "bytes")}
    labelled_source = {"label": "PHASE_NINE_SEVENTH_PROFILE_SOURCE_DRAFT", **source_pin}
    need(packet["schema"] == "e8-phase-nine-seventh-profile-source-packet-v1" and
         packet["status"] == "AUTHOR_SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW" and
         packet["module"] == TARGET_ORDER[0] and
         packet["source"] == source_api["source"] == peer["source"] == author_custody["source"] ==
         labelled_source and
         packet["complete_own_declarations"] == len(source_api["own_declarations"]) == 17 and
         packet["complete_supplier_spans"] == len(source_api["supplier_spans"]) == 55 and
         packet["private_alias_bindings"] == len(source_api["complete_private_macro_bindings"]) == 15 and
         packet["source_api"] == {"label": "SEVENTH_SOURCE_API", **text_pin("source_api")} and
         packet["dependencies"] == {"label": "SEVENTH_DEPENDENCIES", **text_pin("source_dependencies")} and
         source_api["schema"] == "e8-phase-nine-seventh-profile-source-api-v1" and
         source_api["status"] == "SOURCE_ONLY_UNCOMPILED" and
         source_api["module"] == TARGET_ORDER[0] and
         source_api["imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         source_api["options"] == TARGET_BINDINGS[TARGET_ORDER[0]]["options"] and
         len(source_api["public_endpoints"]) == 2 and
         all(type(packet["actions"][key]) is int and packet["actions"][key] == 0 for key in
             ("finite_search", "compiler", "proof_replay", "runtime", "original_acquisition",
              "opaque_body_reads", "local_commit_gets", "refs")),
         "Exact original Seventh source packet or complete API differs")
    need(peer["schema"] == "p196.e8.seventh-profile.genuine-independent-source-review.v1" and
         peer["status"] == "PASS_GENUINE_SOURCE_REVIEW_UNCOMPILED" and
         peer["reviewer"] == "frontier_audit" and
         peer["source_packet"] == {"label": "SEVENTH_PACKET", **text_pin("source_packet")} and
         peer["source_api"] == packet["source_api"] and peer["dependencies"] == packet["dependencies"] and
         peer["public_endpoints"] == source_api["public_endpoints"] and
         peer["compiler_status"] == "UNCOMPILED" and peer["native_result"] is None and
         peer["blockers"] == peer["source_changes_requested"] == peer["api_changes_requested"] ==
         peer["metadata_changes_requested"] == [] and
         peer["check_count"] == peer["passed"] == 2156 and peer["failed"] == 0 and
         all(type(peer["actions"][key]) is int and peer["actions"][key] == 0 for key in
             ("compiler", "replay", "runtime", "originals", "opaque_reads",
              "local_source_commits_or_trees", "refs")),
         "Exact complete Seventh genuine source review differs")
    need(checks["schema"] == "p196.e8.seventh-profile.genuine-independent-checks.v1" and
         checks["status"] == "PASS_SOURCE_API_DEPENDENCIES_AND_CUSTODY_ONLY" and
         checks["check_count"] == checks["passed"] == len(checks["checks"]) == 2156 and
         checks["failed"] == 0 and all(item["result"] == "PASS" for item in checks["checks"]) and
         peer["independent_checks"] == specification["current_source_checks"] == text_pin("source_checks") and
         specification["current_source_review"] == text_pin("source_review") and
         specification["source_packet"] == text_pin("source_packet") and
         specification["source_api"] == text_pin("source_api") and
         specification["source_dependencies"] == text_pin("source_dependencies") and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_checks"] == STAGING["source_checks"],
         "Complete source-review checks or current source bindings differ")
    need(author_custody["schema"] == "e8-phase-nine-seventh-profile-repository-custody-v1" and
         author_custody["status"] == "FULL_AUTHOR_CUSTODY_CLOSED_SOURCE_ONLY_UNCOMPILED" and
         author_custody["packet"] == peer["source_packet"] and
         author_custody["api"] == peer["source_api"] and
         author_custody["dependencies"] == peer["dependencies"] and
         author_custody["compile_status"] == "UNCOMPILED" and
         specification["source_author_custody"] == text_pin("source_author_custody") and
         specification["source_peer_final_custody_locator"] is None,
         "Exact historical author custody or missing peer locator qualification differs")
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
    need(source_dependencies["schema"] == "e8-phase-nine-seventh-profile-logical-dependencies-v1" and
         source_dependencies["accepted_supplement"]["source"] == sixth_proof["source"] and
         source_dependencies["accepted_supplement"]["object"] == sixth_proof["object"] and
         source_dependencies["accepted_supplement"]["root_acceptance"] == text_pin("Sixth_root_proof") and
         source_api["accepted_direct_provider"]["acceptance"] == text_pin("Sixth_root_proof") and
         peer["accepted_direct_provider"]["acceptance"] == text_pin("Sixth_root_proof") and
         len(source_dependencies["complete_required104_records"]) == 104,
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
             [item["header"] for item in peer["public_endpoints"]] ==
             [item["statement"] for item in original["intended_types"]] and
             all(text.count(item["source_header"]) == 1 for item in original["intended_types"]) and
             all(text.count(item["header"]) == text.count(item["text"]) == 1
                 for item in source_api["own_declarations"]),
             "Complete source declarations or public statement differ")
    accepted_root = c["root"] / "accepted_sixth_carry625/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 625 and not set(TARGET_ORDER) & set(accepted), "Accepted target repetition")
    complete = bound("complete105_binding")
    need(complete["schema"] == "e8-seventh-actual-sixth-carry625-complete105-v1" and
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
    for name, record in complete["records"].items():
        need(name in accepted and accepted[name] == record, "Complete accepted record changed: " + name)
    need(all(complete["records"].get(name) == record for name, record in
             source_dependencies["complete_required104_records"].items()) and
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
    supplier_texts, supplier_keys, source_pool = {}, {}, {source_pin["git_blob"]: text}
    for item in source_api["complete_provider_sources"]:
        record = accepted[item["module"]]
        need(record["source_sha256"] == item["pin"]["sha256"], "Accepted API source differs")
        path = pinned(accepted_root / "payload",
            {"path": record["source"], "sha256": record["source_sha256"], "bytes": item["pin"]["bytes"]})
        supplier_texts[item["module"]] = path.read_text(encoding="utf-8")
        supplier_keys[item["key"]] = item["module"]
        source_pool[item["pin"]["git_blob"]] = supplier_texts[item["module"]]
    need(len(supplier_texts) == 9 and len(supplier_keys) == 9 and
         all(supplier_texts[supplier_keys[item["provider_key"]]].count(item["text"]) == 1
             for item in source_api["supplier_spans"]) and
         all(supplier_texts[carry_module].count(item["statement"]) == 1
             for item in carry_proof["public_statements"]),
         "Complete accepted supplier bodies or Carry interface differs")
    declarations = source_api["own_declarations"] + source_api["supplier_spans"]
    for item in source_api["complete_private_macro_bindings"]:
        declaration = item["declaration"]
        need(item["module"] in supplier_texts and item["source"]["git_blob"] in source_pool and
             source_pool[item["source"]["git_blob"]].count(declaration["text"]) == 1 and
             declaration["private"] is True and
             re.search(r"(?m)^private (?:theorem|def) " +
                       re.escape(item["qualified_declaration"].split(".")[-1]) + r"\b",
                       declaration["text"]) and
             item["macro_source"]["git_blob"] in source_pool,
             "Exact private-name declaration supplier differs")
        macros = [entry for entry in declarations
                  if entry["kind"] == "macro" and entry["pin"] == item["macro_declaration_pin"]]
        need(len(macros) == 1 and
             source_pool[item["macro_source"]["git_blob"]].count(macros[0]["text"]) == 1 and
             re.findall(r"\x60([A-Za-z0-9_.]+)", macros[0]["text"]) ==
             [item["module"], item["qualified_declaration"]],
             "Complete private-name macro body or module binding differs")
