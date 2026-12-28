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
    need(packet["schema"] == "p196.e8-upper-tail-source03-preparation-source-binding.v1" and
         packet["status"] == "EXACT_ROOT_ADOPTED_SOURCE_REPAIR_UNCOMPILED" and
         packet["selected_module"] == TARGET_ORDER[0] and
         packet["selected_source"] == source_api["source"] == peer["source"] == source_pin and
         packet["complete_own_declarations"] == len(source_api["own_declarations"]) == 11 and
         packet["complete_supplier_files"] == len(source_api["complete_supplier_files"]) == 16 and
         packet["complete_supplier_spans"] == len(source_api["supplier_declarations"]) == 93 and
         packet["private_aliases"] == len(source_api["private_aliases"]) == 25 and
         packet["source_api"] == peer["source_api"] == text_pin("source_api") and
         packet["dependencies"] == peer["dependencies"] == text_pin("source_dependencies") and
         packet["current_source_peer"] == text_pin("source_review") and
         packet["review_evidence"] == text_pin("source_checks") and
         packet["source_peer_custody"] == text_pin("source_author_custody") and
         source_api["schema"] == "p196.e8.upper-tail-ten-source03-complete-interface.v1" and
         source_api["status"] == "AUTHOR_CLOSED_SOURCE_ONLY_UNCOMPILED" and
         source_api["module"] == TARGET_ORDER[0] and
         source_api["imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         source_api["options"] == TARGET_BINDINGS[TARGET_ORDER[0]]["options"] and
         source_api["public_endpoint_names"] == packet["public_endpoints"] ==
         TARGET_BINDINGS[TARGET_ORDER[0]]["endpoints"] and
         source_api["public_types"] == packet["public_types"] == peer["public_types"] and
         source_api["compile_executed"] is False and source_api["new_accepted_theorems"] == 0 and
         packet["first_preparation_branch"] == BRANCH and
         packet["actual_source_freeze"] is None and packet["native_result"] is None and
         packet["performance_measured"] is False and packet["OOM_location"] is None and
         packet["accepted105_unchanged"] is True and
         all(packet["actions"][key] is False for key in
             ("Lean_compile", "accepted_recompile", "accepted_replay", "runtime", "original_acquisition",
              "opaque_body_read", "LOCAL_body_get", "refs")),
         "Exact current UpperTail SOURCE03 source packet or complete API differs")
    need(checks["schema"] == "p196.e8-upper-tail-source03-exact-review-evidence-capsule.v1" and
         checks["status"] == "EXACT_3021_GENUINE_CHECKS_AND_14_ROOT_BINDINGS_SOURCE_ONLY_UNCOMPILED" and
         checks["source"] == source_pin and checks["peer"] == text_pin("source_review") and
         checks["independent_checks"] == 3021 and checks["root_binding_checks"] == 14 and
         checks["author_reproduction_separate"] == {"static": 1219, "local_scalar": 41} and
         set(checks["documents"]) == {"author_packet", "source_inverse", "full_peer_checks",
                                      "root_adoption", "peer_manifest", "peer_handoff"} and
         checks["original_author_packet_preserved"] is True and
         checks["performance_measured"] is False and
         all(type(checks[key]) is int and checks[key] == 0 for key in
             ("compiler_calls", "accepted_proof_replay", "original_requests", "opaque_body_reads",
              "LOCAL_GET", "refs", "runtime")),
         "Exact current source review evidence capsule scope differs")
    documents = {}
    for key, item in checks["documents"].items():
        raw = item["text"].encode("utf-8")
        identity = {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
                    "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
        need(set(item) == {"pin", "text"} and item["pin"] == identity,
             "Embedded ordinary source-evidence identity differs: " + key)
        documents[key] = json.loads(item["text"], object_pairs_hook=unique, parse_constant=reject_constant)
    author_packet, inverse, peer_checks, adoption, peer_manifest, peer_handoff = (
        documents[key] for key in ("author_packet", "source_inverse", "full_peer_checks",
                                  "root_adoption", "peer_manifest", "peer_handoff"))
    document_pins = {key: item["pin"] for key, item in checks["documents"].items()}
    need(peer["schema"] == "p196.upper-tail-source03-genuine-source-review.v1" and
         peer["status"] == "PASS_GENUINE_SOURCE_REPAIR_REVIEW_UNCOMPILED" and
         peer["source_packet"] == packet["root_source_packet"] == document_pins["author_packet"] and
         peer["exact_source_inverse"] == packet["source_inverse"] == document_pins["source_inverse"] and
         peer["checks"] == packet["full_source_peer_checks"] == document_pins["full_peer_checks"] and
         peer["subject"] == packet["source_candidate"] and
         peer["counts"]["independent_passed"] == 3021 and peer["counts"]["independent_failed"] == 0 and
         peer["counts"]["old_headers_preserved"] == 9 and peer["counts"]["current_declarations"] == 11 and
         peer["counts"]["public_types"] == 2 and peer["counts"]["private_helpers_added"] == 2 and
         peer["counts"]["supplier_spans"] == 93 and peer["counts"]["private_aliases"] == 25 and
         peer["counts"]["full_provider_files"] == 16 and peer["counts"]["accepted_required_records"] == 105 and
         peer["counts"]["actual_input_pairs"] == 625 and peer["counts"]["pending_providers"] == 0 and
         peer["source_changes_requested"] == peer["metadata_changes_requested"] == 0 and
         peer["remaining_source_blockers"] == [] and peer["source_status"] == "UNCOMPILED" and
         peer["actual_source03_freeze"] is None and peer["actual_source03_native"] is None and
         peer["new_accepted_theorems"] == 0 and peer["performance_claim"] is False and
         all(type(value) is int and value == 0 for value in peer["actions"].values()),
         "Complete independent SOURCE03 review differs")
    need(peer_checks["schema"] == "p196.upper-tail-source03-genuine-complete-checks.v1" and
         peer_checks["status"] == "PASS" and peer_checks["source"] == source_pin and
         peer_checks["subject"] == peer["subject"] and
         peer_checks["passed"] == len(peer_checks["rows"]) == 3021 and peer_checks["failed"] == 0 and
         all(row["status"] == "PASS" for row in peer_checks["rows"]) and
         peer_checks["source_status"] == "UNCOMPILED" and peer_checks["new_accepted_theorems"] == 0 and
         author_packet["schema"] == "p196.e8.upper-tail-ten-source03-source-packet.v1" and
         author_packet["status"] == "AUTHOR_CLOSED_SOURCE_ONLY_UNCOMPILED" and
         author_packet["source"] == inverse["current"] == source_pin and
         author_packet["api"] == text_pin("source_api") and
         author_packet["dependencies"] == text_pin("source_dependencies") and
         author_packet["exact_source_inverse"] == document_pins["source_inverse"] and
         author_packet["current_actuals"] == packet["original_author_actuals_unchanged"] and
         all(value is None for value in author_packet["current_actuals"].values()) and
         inverse["change_groups"] == 7 and inverse["forward_exact"] is True and
         inverse["reverse_exact"] is True and inverse["unchanged_public_types"] == 2 and
         inverse["no_import_or_option_change"] is True,
         "Full source checks, immutable author packet or inverse differs")
    need(adoption["schema"] == "p196.upper-tail-source03-root-adoption.v1" and
         adoption["status"] == "EXACT_SOURCE03_AUTHOR_AND_GENUINE_REVIEW_ADOPTED_UNCOMPILED" and
         packet["root_adoption"] == document_pins["root_adoption"] and
         adoption["source"] == source_pin and adoption["API"] == text_pin("source_api") and
         adoption["dependencies"] == text_pin("source_dependencies") and
         adoption["packet"] == document_pins["author_packet"] and
         adoption["source_inverse"] == document_pins["source_inverse"] and
         adoption["metadata_inverse"] == author_packet["exact_metadata_inverse"] == peer["metadata_inverse"] and
         {key: adoption["candidate"][key] for key in ("commit", "tree", "parent")} == peer["subject"] and
         adoption["peer_report"] == text_pin("source_review") and
         adoption["peer_checks"] == document_pins["full_peer_checks"] and
         adoption["peer_custody"] == text_pin("source_author_custody") and
         adoption["peer_manifest"] == packet["source_peer_manifest"] == document_pins["peer_manifest"] and
         adoption["peer_handoff"] == packet["source_peer_handoff"] == document_pins["peer_handoff"] and
         adoption["public_types"] == source_api["public_types"] and
         adoption["independent_source_checks"] == 3021 and
         adoption["passed"] == len(adoption["checks"]) == 14 and adoption["failed"] == 0 and
         all(row["pass"] is True for row in adoption["checks"]) and
         adoption["full_reviewed_bodies"] == 78 and adoption["full_reviewed_bytes"] == 7871871 and
         adoption["supplier_binding"] == {"accepted_records": 105, "complete_files": 16,
             "complete_spans": 93, "pending_providers": 0, "private_aliases": 25} and
         adoption["required105"] == text_pin("complete105_binding") and
         adoption["accepted_input"] == packet["accepted_input"] and
         adoption["accepted_input"]["admission"] == text_pin("root_admission") and
         adoption["first_preparation_branch"] == BRANCH and
         adoption["runtime_input_family"] == "279f/39b5/c6b/c458 actual Sixth625" and
         adoption["no_accepted_reproof"] is True and adoption["new_kernel_credit"] == 0 and
         adoption["actual_source_freeze"] is None and adoption["actual_native_acceptance"] is None and
         adoption["performance_claim"] is False and
         all(type(value) is int and value == 0 for value in adoption["root_actions"].values()),
         "Exact SOURCE03 root adoption differs")
    need(author_custody["schema"] == "p196.upper-tail-source03-genuine-full-custody.v1" and
         author_custody["status"] == "CLOSED_GENUINE_SOURCE_REPAIR_REVIEW_UNCOMPILED" and
         author_custody["source"] == source_pin and author_custody["subject"] == peer["subject"] and
         author_custody["source_packet"] == document_pins["author_packet"] and
         author_custody["source_api"] == text_pin("source_api") and
         author_custody["dependencies"] == text_pin("source_dependencies") and
         author_custody["review"] == text_pin("source_review") and
         author_custody["checks"] == document_pins["full_peer_checks"] and
         author_custody["manifest"] == document_pins["peer_manifest"] and
         author_custody["primary_payload_count"] == peer_manifest["primary_payload_count"] == 78 and
         author_custody["primary_payload_bytes"] == peer_manifest["primary_payload_bytes"] == 7871871 and
         author_custody["identity_passed"] == 234 and author_custody["identity_failed"] == 0 and
         author_custody["independent_passed"] == 3021 and author_custody["independent_failed"] == 0 and
         author_custody["all_primary_bodies_fully_read_back"] is True and
         author_custody["source_status"] == "UNCOMPILED" and author_custody["new_accepted_theorems"] == 0 and
         author_custody["actual_source03_freeze"] is None and author_custody["actual_source03_native"] is None and
         author_custody["performance_claim"] is False and
         peer_handoff["review"] == text_pin("source_review") and
         peer_handoff["checks"] == document_pins["full_peer_checks"] and
         peer_handoff["manifest"] == document_pins["peer_manifest"] and
         peer_handoff["custody"] == text_pin("source_author_custody") and
         specification["source_author_custody"] == specification["source_peer_final_custody_locator"] ==
         text_pin("source_author_custody") and
         specification["source_peer_manifest"] == document_pins["peer_manifest"] and
         specification["current_source_review"] == text_pin("source_review") and
         specification["current_source_checks"] == text_pin("source_checks") and
         specification["source_packet"] == text_pin("source_packet") and
         specification["source_api"] == text_pin("source_api") and
         specification["source_dependencies"] == text_pin("source_dependencies") and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_checks"] == STAGING["source_checks"],
         "Complete current source peer custody or staging bindings differ")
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
    need(source_dependencies["schema"] == "p196.e8.upper-tail-ten-source03-complete-dependencies.v1" and
         source_dependencies["status"] == "AUTHOR_CLOSED_SOURCE_ONLY_UNCOMPILED" and
         source_dependencies["separately_accepted_Sixth"]["source"] == sixth_proof["source"] and
         source_dependencies["separately_accepted_Sixth"]["object"] == sixth_proof["object"] and
         source_dependencies["separately_accepted_Sixth"]["root_acceptance"] == text_pin("Sixth_root_proof") and
         source_api["historical_source01_attachment_reuse"]["source"] == sixth_proof["source"] and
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
             [item["header"] for item in peer["public_types"]] ==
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
