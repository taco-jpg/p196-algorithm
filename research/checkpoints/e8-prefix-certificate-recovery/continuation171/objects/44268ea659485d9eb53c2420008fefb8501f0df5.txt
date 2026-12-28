def validate_primitive_plan(c, bundle, new):
    need(accepted_metadata(c) == ACCEPTED, "Actual Sixth-on-Carry625 metadata changed")
    old_path = regular(c["source_repo"], SOURCE_PLAN_PATH)
    need(sha(old_path) == SOURCE_PLAN_SHA and old_path.stat().st_size == SOURCE_PLAN_BYTES,
         "Original LocalColumns source plan changed")
    old = read_json(old_path)
    need(old["native_input"] == PARENT and old["target_order"] == [STAGING["accepted_parent_module"]],
         "Original LocalColumns parent or target changed")
    allowed = {"status", "branch", "proposal_parent_commit", "target_order", "modules", "target_counts",
               "scope", "native_input", "intake_path", "intake_sha256", "actual_intake_control",
               "source_restoration_policy", "evidence", "support_files", "required_result_intake",
               "historical_required_result_intake", "historical_Tail_native_required_result_intake",
               "fourteen_seventh_boundary_carry625_staging"}
    need(all(old.get(key) == new.get(key) for key in set(old) | set(new) if key not in allowed),
         "Unsupported original proof-plan change")
    need(new["status"] == "SOURCE_READY_NOT_RUN" and new["native_input"] == ACCEPTED and
         new["branch"] == LOCAL_BRANCH and new["proposal_parent_commit"] == SOURCE and
         new["target_order"] == TARGET_ORDER and new["modules"] == TARGET_BINDINGS and
         new["target_counts"] == EXPECTED_COUNTS and new["scope"] == EXPECTED_SCOPE,
         "Only the fixed Fourteen source plan is allowed")
    need(new["runner_sha256"] == old["runner_sha256"] == NEW_GATE and
         new["runner_path"] == old["runner_path"] == NEW_GATE_PATH and
         old["intake_sha256"] == B00 and new["intake_sha256"] == INPUT_VALIDATOR_SHA and
         new["intake_path"] == INPUT_VALIDATOR_PATH and new["utility_sha256"] == UTILITY and
         new["historical_required_result_intake"] == old["required_result_intake"] ==
         {"path": RESULT_INTAKE_PATH, "sha256": RESULT_INTAKE, "bytes": 55258} and
         new["required_result_intake"] == NATIVE_RESULT_INTAKE,
         "Original gate or current Sixth-on-Carry625 validator differs")
    need(new["historical_Tail_native_required_result_intake"] ==
         {"path": INPUT_VALIDATOR_PATH,
          "sha256": "ebb3076341e7c565131e893d14e77f4d9577433e9edb264465c7ba8bb1afcbc2",
          "bytes": 73969}, "Historical Tail native controller changed")
    actual_control = {"status": INTAKE_STATUS, "pairs": 625, "intake_source_sha256": INPUT_VALIDATOR_SHA,
        "source_plan_sha256": ACCEPTED["source_plan_sha256"],
        "intake_receipt_sha256": ACCEPTED["intake_receipt_sha256"],
        "modules_sha256": ACCEPTED["modules_sha256"],
        "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0}
    need(new["actual_intake_control"] == actual_control, "Actual Sixth-on-Carry625 validation authority differs")
    extra = [{key: item[key] for key in ("path", "sha256", "bytes")}
             for item in STAGING["evidence_copies"] + STAGING["actual_metadata"]]
    controls = [{key: item[key] for key in ("path", "sha256", "bytes")}
                for item in SOURCE_CONTROL_BINDINGS]
    need(len(old["evidence"]) == 465 and new["evidence"] == old["evidence"] + extra and
         len(old["support_files"]) == 21 and new["support_files"] == old["support_files"] + controls,
         "Original465 evidence or original21 support dictionaries changed")
    stage = new["fourteen_seventh_boundary_carry625_staging"]
    need(stage["status"] == "SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_SIXTH_CARRY625_BOUND" and
         stage["original_source_commit"] == SOURCE and stage["original_source_tree"] == SOURCE_TREE and
         stage["original_source_plan_sha256"] == SOURCE_PLAN_SHA and
         stage["accepted_dependency_modules_sha256"] == ACCEPTED["modules_sha256"] and
         stage["accepted_dependency_count"] == STAGING["required_project_dependency_count"] == 105 and
         stage["accepted_dependency_names"] == STAGING["required_project_dependency_names"] and
         stage["original_dependency_count"] == 102 and
         stage["accepted_tail_count"] == stage["accepted_carry_count"] == stage["accepted_sixth_count"] == 1 and
         stage["actual_metadata"] == STAGING["actual_metadata"] and
         stage["pending_external_source_dependencies"] == [] and
         stage["same_cohort_imports"] == STAGING["same_cohort_imports"] == [] and
         stage["endpoint_counts"] == [2] and stage["source_control_installations"] == SOURCE_CONTROL_BINDINGS and
         stage["all105_required_imports_must_equal_actual_restored_map"] is True and
         stage["no_accepted_proof_repetition"] is True and stage["all_public_types_preserved"] is True,
         "Exact accepted105 and sole Fourteen binding differs")
    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, checks = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_checks"))
    source_api, source_dependencies = bound("source_api"), bound("source_dependencies")
    author_custody = bound("source_author_custody")
    need(specification["schema"] == "e8-fourteen-seventh-boundary-carry625-closed-source-descriptor-v1" and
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
         "Closed Fourteen source descriptor differs")
    source_pin = {key: specification["targets"][0][key] for key in ("git_blob", "sha256", "bytes")}
    need(packet["schema"] == "p196.e8.fourteen-seventh-boundary-source02.packet.v1" and
         packet["status"] == "SOURCE_ONLY_UNCOMPILED" and packet["module"] == TARGET_ORDER[0] and
         packet["source"] == source_api["source"] == peer["subject"]["source"] ==
         author_custody["source"] == source_pin and
         packet["api"] == peer["subject"]["api"] == text_pin("source_api") and
         packet["dependencies"] == peer["subject"]["dependencies"] == text_pin("source_dependencies") and
         packet["counts"] == {
             "modules": 1, "endpoints": 2, "old_complete_declarations_unchanged": 20,
             "new_declarations": 4, "complete_declarations": 24, "accepted_records": 105,
             "pending_records": 0, "supplier_declarations": 83, "complete_supplier_files": 16,
             "private_aliases": 21} and
         source_api["schema"] == "p196.e8.fourteen-seventh-boundary-source02.api.v1" and
         source_api["status"] == "COMPLETE_SOURCE_ONLY_UNCOMPILED" and
         source_api["module"] == TARGET_ORDER[0] and
         source_api["imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         source_api["options"] == TARGET_BINDINGS[TARGET_ORDER[0]]["options"] and
         len(source_api["own_declarations"]) == 24 and
         len(source_api["supplier_declarations"]) == 83 and
         len(source_api["complete_supplier_files"]) == 16 and
         len(source_api["inherited_private_aliases"]) == 20 and
         len(source_api["public_endpoints"]) == 2 and source_api["compiled"] is False and
         source_api["pending_mathematical_providers"] == [] and
         source_api["new_accepted_theorems"] == 0 and
         all(type(packet["actions"][key]) is int and packet["actions"][key] == 0 for key in
             ("compiler", "checker", "accepted_proof_replay", "original", "ownlog",
              "opaque", "local_source_get", "refs", "main")),
         "Exact Fourteen SOURCE02 packet or complete source API differs")
    whole_checks, detached_checks = (bound(key) for key in
        ("source_whole_checks", "source_detached_checks"))
    need(peer["schema"] == "p196.e8.fourteen-seventh-boundary-source02.genuine-review.v1" and
         peer["status"] == "PASS_GENUINE_SOURCE02_REVIEW_UNCOMPILED" and
         peer["reviewer"] == "periodic_gluing" and
         peer["subject"]["packet"] == text_pin("source_packet") and
         peer["public_endpoints"] == source_api["public_endpoints"] and
         peer["accepted_input"] == packet["accepted_input"] == source_dependencies["accepted_input"] and
         peer["scope"] == {
             "direct_imports": ["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"],
             "accepted_required_records": 105, "pending_required_records": 0,
             "logical_target_closure": 106, "new_target_modules": 1, "public_endpoints": 2,
             "source_status": "UNCOMPILED", "actual_new_map": None, "kernel_acceptance": None,
             "explicit_phase9_inlet_zero": True, "explicit_phase10_inlet_one": True} and
         peer["source_correction_required"] is False and peer["remaining_subject_blockers"] == [] and
         peer["independent_checks"]["total"] == peer["independent_checks"]["passed"] == 3839 and
         peer["independent_checks"]["failed"] == 0 and
         peer["independent_checks"]["combined"] == text_pin("source_checks") and
         peer["finding_count"] == 27 and
         all(type(peer["actions"][key]) is int and peer["actions"][key] == 0 for key in
             ("compiler", "checker", "accepted_proof_replay", "original", "ownlog",
              "opaque_body", "local_source_get", "ref", "runtime")),
         "Exact complete Fourteen SOURCE02 genuine source review differs")
    need(checks["schema"] == "p196.e8.q14-source02-genuine-complete-checks.v1" and
         checks["status"] == "PASS_ALL_INDEPENDENT_SOURCE_INTERFACE_CANONICAL_CUSTODY_CHECKS" and
         checks["counts"] == {"passed": 3839, "failed": 0, "total": 3839} and
         len(checks["checks"]) == 3839 and all(item["pass"] is True for item in checks["checks"]) and
         checks["candidate"] == peer["subject"]["candidate"] == author_custody["candidate"] and
         checks["source"] == source_pin and checks["api"] == text_pin("source_api") and
         checks["dependencies"] == text_pin("source_dependencies") and
         checks["source_status"] == "UNCOMPILED" and
         checks["runtime_actions"] == checks["original_actions"] == checks["ref_actions"] == 0,
         "Complete current source/interface/canonical/custody checks differ")
    need(whole_checks["schema"] == detached_checks["schema"] ==
         "p196.e8.additive-canonical-source-evidence.v1" and
         whole_checks["status"] == detached_checks["status"] == "PASS_COMPLETE_ADDITIVE_CANONICAL_TREE" and
         whole_checks["counts"] == {
             "passed": 533, "failed": 0, "pending_nodes": 0, "canonical_nodes": 13,
             "additions": 63, "overwrites": 0, "deletions": 0} and
         detached_checks["counts"] == {
             "passed": 451, "failed": 0, "pending_nodes": 0, "canonical_nodes": 5,
             "additions": 13, "overwrites": 0, "deletions": 0} and
         len(whole_checks["checks"]) == 533 and len(detached_checks["checks"]) == 451 and
         all(item["pass"] is True for item in whole_checks["checks"] + detached_checks["checks"]) and
         whole_checks["pending"] == detached_checks["pending"] == [] and
         whole_checks["candidate"] == peer["subject"]["candidate"] ==
         {"commit": "c62d03e03233a7a283e0d0443d4ecaa97cceb419",
          "tree": "9b114141df36f7840bc904f5e6853614894f6df7",
          "parent": "bac01355ba6bbbbdf80469b90efa2fc28e2b4ac5"} and
         detached_checks["candidate"] ==
         {"commit": "9bbc2dfcacfd1069383256a4b75ba5268fe6a1d6",
          "tree": "0559b8fb6291618fe829315735e5cbdc42e8f230",
          "parent": "c62d03e03233a7a283e0d0443d4ecaa97cceb419"},
         "Complete source subject and detached canonical checks differ")
    need(specification["current_source_checks"] == text_pin("source_checks") and
         specification["current_source_whole_checks"] == text_pin("source_whole_checks") and
         specification["current_source_detached_checks"] == text_pin("source_detached_checks") and
         specification["current_source_review"] == text_pin("source_review") and
         specification["source_packet"] == text_pin("source_packet") and
         specification["source_api"] == text_pin("source_api") and
         specification["source_dependencies"] == text_pin("source_dependencies") and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_checks"] == STAGING["source_checks"] and
         stage["current_source_whole_checks"] == STAGING["source_whole_checks"] and
         stage["current_source_detached_checks"] == STAGING["source_detached_checks"],
         "Complete current source review and all check bindings differ")
    need(author_custody["schema"] == "p196.e8.fourteen-seventh-boundary-source02.custody.v1" and
         author_custody["status"] == "CLOSED_AUTHOR_SOURCE_UNIT_UNCOMPILED" and
         author_custody["packet"] == text_pin("source_packet") and
         author_custody["api"] == text_pin("source_api") and
         author_custody["dependencies"] == text_pin("source_dependencies") and
         author_custody["source_status"] == "UNCOMPILED" and
         author_custody["pending_canonical_readbacks"] == [] and
         author_custody["accepted_required_records"] == 105 and
         author_custody["pending_required_records"] == 0 and
         peer["author_custody"]["custody"] == text_pin("source_author_custody") and
         peer["author_custody"]["manifest"] == author_custody["manifest"] and
         specification["source_author_custody"] == text_pin("source_author_custody") and
         specification["source_peer_final_custody_locator"] ==
         {"git_blob": "bae42adc46667065ada9531f6b0401b49ea22fc4",
          "sha256": "1784675458f14a9f74942df383e9c9f338471f6c051754b9149d3eb256320940",
          "bytes": 3146},
         "Exact current author custody or full genuine peer locator differs")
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
    need(source_dependencies["schema"] == "p196.e8.fourteen-seventh-boundary-source02.dependencies.v1" and
         source_dependencies["status"] == "EXACT_ACCEPTED105_ONLY_NEW_TARGET_UNCOMPILED" and
         source_dependencies["target"] == TARGET_ORDER[0] and source_dependencies["source"] == source_pin and
         source_dependencies["imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         source_dependencies["direct_provider"]["module"] == sixth_module and
         source_dependencies["direct_provider"]["source"] == sixth_proof["source"] and
         source_dependencies["direct_provider"]["object"] == sixth_proof["object"] and
         source_dependencies["direct_provider"]["root"] == text_pin("Sixth_root_proof") and
         source_dependencies["phase17_supplier"]["module"] == carry_module and
         source_dependencies["phase17_supplier"]["source"] == carry_proof["accepted_source"] and
         source_dependencies["phase17_supplier"]["root"] == text_pin("Carry_root_proof") and
         source_dependencies["count"] == len(source_dependencies["records"]) == 105 and
         source_dependencies["all105_complete_records_equal_actual625"] is True and
         source_dependencies["pending_source_dependencies"] == [] and
         source_dependencies["input_union"] is False and
         source_dependencies["accepted_sources_recompiled"] is False and
         source_dependencies["accepted_proofs_replayed"] is False,
         "Source-reviewed accepted Sixth/Carry imports or complete105 closure differ")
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
             all(text.count(item["header"]) == text.count(item["full"]) == 1
                 for item in source_api["own_declarations"]),
             "Complete source declarations or public statement differ")
    accepted_root = c["root"] / "accepted_sixth_carry625/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 625 and not set(TARGET_ORDER) & set(accepted), "Accepted target repetition")
    complete = bound("complete105_binding")
    need(complete["schema"] == "e8-fourteen-seventh-boundary-actual-sixth-carry625-complete105-v1" and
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
    need(complete["records"] == source_dependencies["records"] and
         accepted[sixth_module] == admission["added"]["exact_record"] and
         complete["current_source_dependencies"] == text_pin("source_dependencies"),
         "All105 source records or the sole accepted Sixth supplement changed")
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
    for item in source_api["complete_supplier_files"]:
        record = accepted[item["module"]]
        need(record["source_sha256"] == item["pin"]["sha256"], "Accepted API source differs")
        path = pinned(accepted_root / "payload",
            {"path": record["source"], "sha256": record["source_sha256"], "bytes": item["pin"]["bytes"]})
        supplier_texts[item["module"]] = path.read_text(encoding="utf-8")
        supplier_keys[item["role"]] = item["module"]
        source_pool[item["pin"]["git_blob"]] = supplier_texts[item["module"]]
    need(len(supplier_texts) == 16 and len(supplier_keys) == 16 and
         all(supplier_texts[item["module"]].count(item["text"]) == 1 and
             supplier_texts[item["module"]].count(item["header"]) == 1 and
             source_pool[item["source"]["git_blob"]] == supplier_texts[item["module"]]
             for item in source_api["supplier_declarations"]) and
         all(supplier_texts[carry_module].count(item["statement"]) == 1
             for item in carry_proof["public_statements"]),
         "Complete accepted supplier bodies or Carry interface differs")
    own_alias = source_api["own_private_alias"]
    own_suppliers = [item for item in source_api["supplier_declarations"]
        if item["module"] == own_alias["supplier_module"] and item["private"] is True and
        item["name"] == own_alias["private_name"].split(".")[-1] and
        item["complete_body_computed_pin"] == own_alias["supplier_body_computed_pin"]]
    need(len(own_suppliers) == 1 and
         own_suppliers[0]["source"] == own_alias["supplier_source"] and
         own_suppliers[0]["header"] == own_alias["supplier_header"] and
         text.count(own_alias["complete_alias"]) == 1 and
         re.findall(r"\x60([A-Za-z0-9_.]+)", own_alias["complete_alias"]) ==
         [own_alias["supplier_module"], own_alias["private_name"]] and
         own_alias["accepted_root"] == text_pin("Carry_root_proof") and
         own_alias["accepted_target_receipt"] == source_dependencies["phase17_supplier"]["target_receipt"],
         "Complete current phase17 private alias or accepted supplier differs")
    for item in source_api["inherited_private_aliases"]:
        suppliers = [entry for entry in source_api["supplier_declarations"]
            if entry["module"] == item["supplier_module"] and entry["private"] is True and
            entry["name"] == item["supplier_declaration"] == item["private_name"].split(".")[-1] and
            entry["complete_body_computed_pin"] == item["supplier_body_computed_pin"]]
        macros = [entry for entry in source_api["supplier_declarations"]
            if entry["module"] == item["defining_module"] and entry["kind"] == "macro" and
            entry["name"] == item["alias"] and
            entry["complete_body_computed_pin"] == item["complete_alias_computed_pin"]]
        need(len(suppliers) == len(macros) == 1 and
             suppliers[0]["source"] == item["supplier_source"] and
             supplier_texts[item["supplier_module"]].count(suppliers[0]["text"]) == 1 and
             re.search(r"(?m)^private (?:theorem|def) " +
                       re.escape(item["supplier_declaration"]) + r"\b", suppliers[0]["text"]) and
             supplier_texts[item["defining_module"]].count(macros[0]["text"]) == 1 and
             re.findall(r"\x60([A-Za-z0-9_.]+)", macros[0]["text"]) ==
             [item["supplier_module"], item["private_name"]],
             "Complete inherited private macro and accepted supplying declaration differ")
    seen = set()
    def visit(name):
        if name in seen:
            return
        need(name in accepted, "Dependency missing from actual Sixth-on-Carry625")
        seen.add(name)
        for child in accepted[name]["imports"]:
            if child.startswith("P196."):
                visit(child)
    per_source = {}
    positions = {name: index for index, name in enumerate(TARGET_ORDER)}
    observed_edges = []
    for name in TARGET_ORDER:
        local_seen = set()
        local_pending = set()
        def local_visit(child):
            if child in TARGET_BINDINGS:
                need(positions[child] < positions[name],
                     "Same-cohort imports require an earlier pending target")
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
        for child in local_seen:
            visit(child)
        need(local_pending == set(TARGET_ORDER[:positions[name]]) == set(),
             "Fourteen has no pending same-cohort supplier")
        descriptor = next(item for item in specification["targets"] if item["module"] == name)
        need(sorted(local_seen) == descriptor["required_project_dependency_names"] and
             len(local_seen) == descriptor["required_project_dependency_count"],
             "Per-source project dependency closure differs")
        per_source[name] = len(local_seen)
    need(observed_edges == STAGING["same_cohort_imports"] == [] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         per_source == STAGING["per_source_project_dependency_counts"] and
         sorted(seen) == STAGING["required_project_dependency_names"] and
         set(complete["records"]) == seen and len(seen) == 105,
         "Exact accepted105 closure and zero pending edges differ")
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

