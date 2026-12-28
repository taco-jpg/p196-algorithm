    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, checks = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_checks"))
    source_api, source_dependencies = bound("source_api"), bound("source_dependencies")
    author_custody = bound("source_author_custody")
    need(specification["schema"] == "e8-thirteen-late-carry-sixth625-closed-source-descriptor-v1" and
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
         "Closed ThirteenLateCarry source descriptor differs")
    source_pin = {key: specification["targets"][0][key] for key in ("git_blob", "sha256", "bytes")}
    need(packet["schema"] == "p196.e8-thirteen-late-carry-source-author-packet.v1" and
         packet["status"] == "SOURCE_ONLY_UNCOMPILED" and
         packet["module"] == TARGET_ORDER[0] and
         packet["source"] == source_api["source"] == peer["source"] == source_pin and
         packet["api"] == text_pin("source_api") and
         packet["dependencies"] == text_pin("source_dependencies") and
         packet["required"] == text_pin("complete105_binding") and
         packet["pending_gate"] == {"hosted_source_freeze": None, "native_result": None, "kernel_acceptance": None} and
         source_api["schema"] == "p196.e8-thirteen-late-carry-source-api.v1" and
         source_api["status"] == "SOURCE_ONLY_UNCOMPILED" and
         source_api["module"] == TARGET_ORDER[0] and
         source_api["imports"] == TARGET_BINDINGS[TARGET_ORDER[0]]["imports"] and
         source_api["options"] == TARGET_BINDINGS[TARGET_ORDER[0]]["options"] and
         source_api["public_endpoint_names"] == packet["public_endpoints"] ==
         TARGET_BINDINGS[TARGET_ORDER[0]]["endpoints"] and
         len(source_api["own_declarations"]) == 24 and
         len(source_api["supplier_declarations"]) == 94 and len(source_api["private_aliases"]) == 26 and
         source_api["compile_executed"] is False and source_api["new_accepted_theorems"] == 0 and
         source_api["accepted_provider_route"]["pending_imports"] == [] and
         packet["finite_results"]["compiled"] is False,
         "Exact current q13 source packet or complete API differs")
    need(checks["schema"] == "p196.e8-thirteen-late-carry-exact-source-review-evidence.v1" and
         checks["status"] == "ROOT_REVIEW_AND_FULL_SOURCE_AUTHOR_CUSTODY_BOUND_UNCOMPILED" and
         checks["source"] == source_pin and checks["review"] == text_pin("source_review") and
         checks["independent_checks"] == 544 and checks["author_static_checks"] == 1966 and
         checks["author_canonical_checks"] == 1612 and checks["author_identity_checks"] == 138 and
         checks["root_author_binding_checks"] == 74 and
         set(checks["documents"]) == {"adoption", "root_checks", "root_interface",
             "author", "manifest", "readbacks", "author_static_checks", "author_canonical_checks",
             "source_handoff", "metadata_correction"} and
         all(type(checks[key]) is int and checks[key] == 0 for key in
             ("compiler_calls", "accepted_proof_replay", "original_requests", "opaque_body_reads",
              "LOCAL_GET", "refs", "runtime")),
         "Exact source review evidence capsule scope differs")
    documents = {}
    for key, item in checks["documents"].items():
        raw = item["text"].encode("utf-8")
        identity = {"git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
                    "sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
        need(set(item) == {"pin", "text"} and item["pin"] == identity,
             "Embedded ordinary source-evidence identity differs: " + key)
        documents[key] = json.loads(item["text"], object_pairs_hook=unique, parse_constant=reject_constant)
    document_pins = {key: item["pin"] for key, item in checks["documents"].items()}
    adoption, author, manifest, readbacks, interface = (documents[key] for key in
        ("adoption", "author", "manifest", "readbacks", "root_interface"))
    public_headers = [{"name": item["name"], "header": item["header"]}
                      for item in source_api["own_declarations"]
                      if item["kind"] == "theorem" and item["private"] is False]
    need(peer["schema"] == "p196.q13.independent-source-second-view.v1" and
         peer["status"] == "SOURCE_INTERFACE_AND_MATHEMATICAL_REVIEW_PASS_UNCOMPILED" and
         peer["API"] == text_pin("source_api") and peer["checks"] == document_pins["root_checks"] and
         peer["independent_interface"] == document_pins["root_interface"] and
         peer["passed"] == 544 and peer["failed"] == 0 and peer["reproduction_exact"] is True and
         peer["source_corrections_requested"] == [] and peer["full_sources_read"] == 17 and
         peer["accepted_supplier_files"] == 16 and peer["accepted_dependency_count"] == 105 and
         peer["scope"] == {"new_imports": TARGET_BINDINGS[TARGET_ORDER[0]]["imports"],
             "pending_providers": [], "positive_same_return": True,
             "public_endpoints": TARGET_BINDINGS[TARGET_ORDER[0]]["endpoints"], "widths": [5, 7]} and
         peer["compiler_invocations"] == peer["accepted_supplier_reproofs"] == peer["new_kernel_credit"] == 0 and
         peer["full_author_unit_pending"] is True and
         interface["schema"] == "p196.q13.independent-source-interface-binding.v1" and
         interface["source"] == source_pin and interface["module"] == TARGET_ORDER[0] and
         interface["source_review_only"] is True and interface["native_acceptance"] is None and
         interface["pending_providers"] == interface["missing"] == [] and
         [{"name": item["name"], "header": item["header"] + ":="}
          for item in interface["public_headers"]] == public_headers,
         "Independent q13 source review or exact public headers differ")
    root_checks = documents["root_checks"]
    need(root_checks["schema"] == "p196.q13.independent-static-source-review.v1" and
         root_checks["summary"] == {"failed": 0, "passed": 544, "total": 544} and
         len(root_checks["checks"]) == 544 and all(item["pass"] is True for item in root_checks["checks"]) and
         root_checks["compiler_invocations"] == root_checks["new_kernel_credit"] == 0 and
         root_checks["accepted_supplier_proofs_repeated"] is False,
         "Complete independent q13 source check records differ")
    for key, count, field in (("author_static_checks", 1966, "static"),
                              ("author_canonical_checks", 1612, "canonical")):
        result = documents[key]
        need(result["passed"] == result["count"] == len(result["checks"]) == count and
             result["failed"] == 0 and all(row["pass"] is True for row in result["checks"]) and
             author[field]["checks"] == document_pins[key] and
             author[field]["passed"] == count and author[field]["failed"] == 0,
             "Complete source author checks differ: " + key)
    need(author["schema"] == "p196.e8-thirteen-late-carry-source-author-closure.v1" and
         author["status"] == "AUTHOR_FULL_SOURCE_API_CANONICAL_CLOSED_UNCOMPILED" and
         author["source"] == source_pin and author["api"] == text_pin("source_api") and
         author["packet"] == text_pin("source_packet") and
         author["dependencies"] == text_pin("source_dependencies") and
         author["required"] == text_pin("complete105_binding") and
         author["public_endpoints"] == TARGET_BINDINGS[TARGET_ORDER[0]]["endpoints"] and
         author["independent_source_review"]["report"] == text_pin("source_review") and
         author["source_changes_after_complete_draft"] == 0 and
         author["accepted_prerequisite_records"] == 105 and author["pending_imports"] == [] and
         author["limits"] == {"new_accepted_endpoints": 0, "source_freeze": None, "native_result": None,
                              "kernel_acceptance": None, "complete_cover_claim": False, "realizability_claim": False} and
         all(type(value) is int and value == 0 for value in author["actions"].values()) and
         author["preseal_metadata_correction"] == document_pins["metadata_correction"],
         "Complete source author or source-only scope differs")
    need(author_custody["schema"] == "p196.e8-thirteen-late-carry-source-git-custody.v1" and
         author_custody["status"] == "FULL_CLOSED_UNCOMPILED" and
         author_custody["candidate"] == author["candidate"] == manifest["candidate"] and
         author_custody["packet"] == manifest["packet"] == text_pin("source_packet") and
         author_custody["author"] == document_pins["author"] and
         author_custody["manifest"] == document_pins["manifest"] and
         author_custody["readbacks"] == manifest["readbacks"] == document_pins["readbacks"] and
         author_custody["complete_primary_payloads"] == manifest["payload_count"] == readbacks["bodies"] == 46 and
         author_custody["total_primary_bytes"] == manifest["total_bytes"] == readbacks["total_bytes"] == 9321756 and
         author_custody["identity_passes"] == manifest["identity_checks"] == readbacks["passed"] == 138 and
         len(readbacks["checks"]) == 138 and readbacks["failed"] == 0 and
         all(row["pass"] is True for row in readbacks["checks"]) and
         author_custody["static_passes"] == 1966 and author_custody["canonical_passes"] == 1612 and
         author_custody["source_corrections"] == 0 and
         author_custody["original_or_opaque_reacquisition"] == author_custody["ref_actions"] ==
         author_custody["runtime_actions"] == 0 and
         author_custody["source_status"] == "SOURCE_ONLY_UNCOMPILED" and
         author_custody["detached_snapshot_created"] is False and
         specification["source_author_custody"] == text_pin("source_author_custody") and
         specification["source_author_manifest"] == document_pins["manifest"] and
         specification["source_author_handoff"] == document_pins["source_handoff"] and
         specification["current_source_review"] == text_pin("source_review") and
         specification["current_source_checks"] == text_pin("source_checks") and
         specification["source_packet"] == text_pin("source_packet") and
         specification["source_api"] == text_pin("source_api") and
         specification["source_dependencies"] == text_pin("source_dependencies") and
         stage["current_source_review"] == STAGING["source_review"] and
         stage["current_source_checks"] == STAGING["source_checks"],
         "Complete current author custody or staging bindings differ")
    need(adoption["schema"] == "p196.e8-thirteen-late-carry-root-source-adoption.v1" and
         adoption["status"] == "FULL_SOURCE_AUTHOR_AND_INDEPENDENT_REVIEW_CLOSED_UNCOMPILED" and
         adoption["source"] == source_pin and adoption["api"] == text_pin("source_api") and
         adoption["packet"] == text_pin("source_packet") and
         adoption["dependencies"] == text_pin("source_dependencies") and
         adoption["required105"] == text_pin("complete105_binding") and
         adoption["author"] == document_pins["author"] and
         adoption["author_handoff"] == document_pins["source_handoff"] and
         adoption["custody"] == text_pin("source_author_custody") and
         adoption["manifest"] == document_pins["manifest"] and
         adoption["readbacks"] == document_pins["readbacks"] and
         adoption["candidate"] == {"commit": author["candidate"]["commit"],
             "tree": author["candidate"]["tree"], "sole_parent": author["candidate"]["parent"]} and
         adoption["independent_source_review"] == text_pin("source_review") and
         adoption["scope"] == peer["scope"] and
         adoption["public_endpoints"] == TARGET_BINDINGS[TARGET_ORDER[0]]["endpoints"] and
         adoption["independent_source_checks"] == 544 and
         adoption["author_static_checks"] == 1966 and adoption["author_canonical_checks"] == 1612 and
         adoption["primary_ordinary_files"] == 46 and adoption["primary_ordinary_bytes"] == 9321756 and
         adoption["author_identity_checks"] == 138 and adoption["source_corrections"] == 0 and
         adoption["passed"] == len(adoption["root_bindings"]) == 74 and adoption["failed"] == 0 and
         all(item["pass"] is True for item in adoption["root_bindings"]) and
         adoption["new_accepted_endpoints"] == adoption["new_accepted_modules"] == 0 and
         adoption["source_freeze"] is None and adoption["native_acceptance"] is None and
         specification["source_root_adoption"] == document_pins["adoption"],
         "Final independent q13 source-author adoption differs")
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
    need(source_dependencies["schema"] == "p196.e8-thirteen-late-carry-complete-dependencies.v1" and
         source_dependencies["status"] == "SOURCE_ONLY_UNCOMPILED" and
         source_dependencies["source"] == source_pin and source_dependencies["target"] == TARGET_ORDER[0] and
         source_dependencies["api"] == text_pin("source_api") and
         source_dependencies["required_accepted"] == text_pin("complete105_binding") and
         source_dependencies["accepted_input_root"] == text_pin("root_admission") and
         source_dependencies["actual_map"] == admission["actual_input"]["map"] and
         source_dependencies["accepted_imports"] == [sixth_module] and
         source_dependencies["pending_imports"] == [] and
         source_dependencies["logical_module_count"] == 106 and
         source_dependencies["current_record"]["object"] is None and
         source_dependencies["current_record"]["imports"] == [sixth_module] and
         source_dependencies["current_record"]["endpoints"] == TARGET_BINDINGS[TARGET_ORDER[0]]["endpoints"] and
         source_dependencies["source_supplier_files"] == source_api["complete_supplier_files"] and
         next(item["pin"] for item in source_api["complete_supplier_files"]
              if item["module"] == sixth_module) == sixth_proof["source"] and
         source_dependencies["external_corollary_only"]["imported"] is False and
         source_dependencies["external_corollary_only"]["needed_for_new_endpoints"] is False and
         all(source_dependencies["historical_reference_only"][key] is False for key in
             ("imported", "pending_private_name_called", "general_obstruction_novelty_claim",
              "paused_late_source02_imported")) and
         source_dependencies["new_accepted_endpoints"] == 0,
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
             [item["header"] for item in public_headers] ==
             [item["source_header"] for item in original["intended_types"]] and
             all(text.count(item["source_header"]) == 1 for item in original["intended_types"]) and
             all(text.count(item["header"]) == text.count(item["text"]) == 1
                 for item in source_api["own_declarations"]),
             "Complete source declarations or public statement differ")
    accepted_root = c["root"] / "accepted_sixth_carry625/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 625 and not set(TARGET_ORDER) & set(accepted), "Accepted target repetition")
    complete = bound("complete105_binding")
    need(complete["schema"] == "p196.e8-thirteen-late-carry-actual-sixth625-complete105.v1" and
         complete["status"] == "EXACT_ACCEPTED_PREREQUISITE_RECORDS_NO_SYNTHETIC_UNION" and
         complete["target"] == TARGET_ORDER[0] and
         complete["accepted_record_count"] == len(complete["records"]) == 105 and
         complete["pending_provider_count"] == 0 and
         complete["actual_input"] == admission["actual_input"] and
         complete["actual_input_root"] == text_pin("root_admission") and
         complete["external_toolchain_imports"] == ["Std", "Lean.PrivateName"] and
         complete["order_kind"] == "TRUE_DFS_DEPENDENCY_BEFORE_CONSUMER" and
         specification["complete105"] == bindings["complete105"] == text_pin("complete105_binding"),
         "Exact accepted105 record scope differs")
    ordered = complete["order"]
    positions = {module: index for index, module in enumerate(ordered)}
    need(len(ordered) == len(positions) == 105 and set(ordered) == set(complete["records"]) and
         all(not child.startswith("P196.") or
             child in positions and positions[child] < positions[module]
             for module, record in complete["records"].items() for child in record["imports"]) and
         source_dependencies["accepted_order"] == ordered and
         interface["accepted_dependency_topological_order"] == ordered and
         source_dependencies["logical_order"] == ordered + TARGET_ORDER,
         "Required105 dependency-before-consumer order differs")
    for name, record in complete["records"].items():
        need(name in accepted and accepted[name] == record, "Complete accepted record changed: " + name)
    need(accepted[sixth_module] == admission["added"]["exact_record"] and
         set(complete["records"]) - {sixth_module} == set(ordered[:-1]) and ordered[-1] == sixth_module,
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
