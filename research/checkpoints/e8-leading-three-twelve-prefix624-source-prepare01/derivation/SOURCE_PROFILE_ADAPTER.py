    def bound(key):
        return read_json(pinned(bundle, {field: STAGING[key][field]
                                        for field in ("path", "sha256", "bytes")}))
    def text_pin(key):
        return {field: STAGING[key][field] for field in ("git_blob", "sha256", "bytes")}
    specification, packet, peer, api, deps = (bound(key) for key in
        ("closed_source_descriptor", "source_packet", "source_review", "source_api", "source_dependencies"))
    need(specification["schema"] == "e8-leading-three-twelve-prefix624-closed-source-descriptor-v1" and
         specification["status"] == "EXACT_SOURCE_AND_GENUINE_REVIEW_CLOSED_UNCOMPILED" and
         specification["target_order"] == TARGET_ORDER and len(specification["targets"]) == 1 and
         specification["scope"] == {
            "target_count": 1, "endpoint_count": 1, "endpoint_counts": [1],
            "same_cohort_imports": [], "union_dependency_count": 102,
            "original_dependency_count": 100, "accepted_crop_count": 1,
            "accepted_prefix_clock_count": 1, "pending_external_source_dependencies": [],
            "all_original_hypotheses_preserved": True, "accepted_prefix_clock_is_not_target": True} and
         specification["actual_source_freeze"] is None and specification["native_result"] is None,
         "Closed Leading3/12 source descriptor differs")
    target_name = TARGET_ORDER[0]
    target = TARGET_BINDINGS[target_name]
    original = specification["targets"][0]
    source_pin = {key: original[key] for key in ("git_blob", "sha256", "bytes")}
    need(peer["schema"] == "p196.e8.three-twelve.genuine-root-source-review.v1" and
         peer["status"] == "PASS_GENUINE_SOURCE_API_AND_CUSTODY_UNCOMPILED" and
         peer["source"] == source_pin and peer["candidate"] == specification["source_candidate"] and
         peer["public_types"] == api["public_types"] == packet["public_types"] and
         peer["total_checks"] == 1949 and peer["findings_count"] == 13 and
         peer["source_blockers"] == peer["source_changes_requested"] == [] and
         peer["compiled"] is False and peer["new_accepted_modules"] == peer["new_accepted_endpoints"] ==
         peer["original_requests"] == peer["opaque_body_reads"] == peer["proof_rebuilds"] ==
         peer["proof_replays"] == 0 and peer["independent_checks"] == text_pin("source_checks") and
         specification["current_source_review"] == text_pin("source_review"),
         "Existing genuine source review or its exact scope differs")
    need(packet["schema"] == "p196.e8.three-twelve-prefix.source-packet.v1" and
         packet["status"] == "SOURCE_CANDIDATE_UNCOMPILED" and
         packet["module"] == api["module"] == target_name and
         packet["source"] == {"path": target["path"], **source_pin} and
         packet["source_api"] == text_pin("source_api") and
         packet["dependencies"] == text_pin("source_dependencies") and
         packet["exact_reuse_inverse"] == text_pin("source_inverse") and
         packet["proof_status"]["compiled"] is False and
         packet["proof_status"]["object"] is None and packet["proof_status"]["native_result"] is None and
         packet["runtime_inputs"]["admitted_combined_map"] is None and
         packet["runtime_inputs"]["admitted_combined_intake"] is None,
         "Frozen source packet or its historical author-time status differs")
    need(api["source"] == source_pin and api["own_declaration_count"] == len(api["declarations"]) == 18 and
         api["public_endpoint_count"] == len(api["public_types"]) == 1 and
         api["consumed_supplier_span_count"] == len(api["consumed_supplier_spans"]) == 39 and
         api["private_alias_count"] == len(api["exact_private_aliases"]) == 27 and
         len(api["supplier_sources"]) == 12 and
         api["existing_proof_rebuilt"] is False and
         deps["schema"] == "p196.e8.three-twelve-prefix.dependencies.v1" and
         deps["target"] == {"module": target_name, "source": source_pin, "compiled": False} and
         deps["direct_imports"] == target["imports"] and
         deps["original_project_count"] == 100 and deps["accepted_crop_count"] == 1 and
         deps["complete_project_prerequisite_count"] == 102 and
         deps["pending_mathematical_provider_count"] == 0 and
         deps["runtime_input_map"] is None and deps["runtime_input_intake"] is None,
         "Complete source API or historical dependency inventory differs")
    inverse = bound("source_inverse")
    need(inverse["current_source"] == source_pin and inverse["accepted_source_modified"] is False and
         inverse["source_is_new_file"] is True,
         "Source supplier-reuse evidence differs")
    admission, prefix_root, bindings, complete, parent623 = (bound(key) for key in
        ("root_admission", "prefix_root", "input_bindings", "complete102_binding", "parent623_authority"))
    prefix = STAGING["accepted_prefix_module"]
    need(admission["schema"] == "p196.e8-prefix-clock-after-crop623-actual624-root-admission.v1" and
         admission["status"] == "ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_PREFIX_CLOCK" and
         admission["actual"]["count"] == 624 and
         admission["actual"]["complete_existing_records_unchanged"] == 623 and
         admission["actual"]["added_module"] == prefix and
         admission["actual"]["map"]["sha256"] == ACCEPTED["modules_sha256"] and
         admission["actual"]["receipt"]["sha256"] == ACCEPTED["intake_receipt_sha256"] and
         admission["actual"]["plan"]["sha256"] == ACCEPTED["source_plan_sha256"] and
         admission["actual"]["required102"] == text_pin("complete102_binding") and
         admission["actual"]["accepted_theorem_root"] == text_pin("prefix_root") and
         admission["verification"]["total"] == 2943 and admission["verification"]["failed"] == 0 and
         admission["verification"]["required102_topological"] is True and
         admission["transport"]["serial_native_edges"] == 2 and
         admission["transport"]["maximum_effective_ancestry_depth"] == 18 and
         bindings["input"] == ACCEPTED and bindings["actual_admission"] ==
         specification["root_admission"] == text_pin("root_admission") and
         bindings["required102"] == text_pin("complete102_binding") and
         bindings["parent_map"] == admission["parent"]["map"] == text_pin("parent623_authority") and
         bindings["no_input_union"] is True and bindings["no_accepted_proof_repetition"] is True and
         bindings["target_order"] == TARGET_ORDER and bindings["actual_new_source_freeze"] is None,
         "Exact actual Prefix624 input admission differs")
    need(prefix_root["schema"] == "p196.e8.prefix-clock.native01.root-acceptance.v1" and
         prefix_root["status"] == "ACCEPTED_EXACT_ONE_MODULE_ONE_ENDPOINT" and
         prefix_root["module"] == prefix and prefix_root["accepted_module_count"] == 1 and
         prefix_root["accepted_endpoint_count"] == 1 and
         prefix_root["source"] == deps["separate_accepted_prefix_clock"]["source"] and
         prefix_root["object"] == deps["separate_accepted_prefix_clock"]["object"] and
         prefix_root["strict_object_and_replayed_object_identical"] is True and
         prefix_root["source_and_object_unchanged"] is True and
         prefix not in TARGET_BINDINGS and STAGING["accepted_prefix_input_only"] is True and
         deps["separate_accepted_prefix_clock"]["root_adoption"] == text_pin("prefix_root"),
         "Accepted Prefix proof authority or input-only boundary differs")
    accepted_root = c["root"] / "accepted_prefix624/intake"
    accepted = read_json(regular(accepted_root, "modules.json"))
    need(len(accepted) == 624 and len(parent623) == 623 and
         set(accepted) - set(parent623) == {prefix} and
         all(accepted.get(name) == record for name, record in parent623.items()) and
         not set(TARGET_ORDER) & set(accepted),
         "Original623 preservation, Prefix sole addition or target exclusion differs")
    historical = {}
    for item in deps["complete_original_required_records"]:
        name, record = item["module"], item["complete_accepted_record"]
        need(name not in historical and parent623.get(name) == record,
             "Historical accepted dependency record differs: " + name)
        historical[name] = record
    need(complete["schema"] == "p196.e8-leading-three-twelve-actual-prefix624-complete102.v1" and
         complete["status"] == "EXACT_ACCEPTED_DEPENDENCY_CLOSURE" and
         complete["count"] == len(complete["records"]) == len(complete["order"]) == 102 and
         complete["input"] == ACCEPTED and complete["input_root_map"] == admission["actual"]["map"] and
         complete["target"] == target_name and complete["source"] == source_pin and
         complete["imports"] == target["imports"] and
         complete["order_kind"] == "DEPENDENCIES_BEFORE_CONSUMERS_DFS_POSTORDER" and
         complete["all_original623_records_exact"] is True and
         complete["canonical_map_created"] is False and complete["source_compiled"] is False and
         complete["pending_external_providers"] == [] and
         len(historical) == 101 and set(complete["records"]) == set(historical) | {prefix} and
         all(complete["records"][name] == record for name, record in historical.items()),
         "Complete102 records do not extend the exact original101")
    for name, record in complete["records"].items():
        need(accepted.get(name) == record, "Complete accepted record changed: " + name)
    record = accepted[prefix]
    need(record == admission["actual"]["added_record"] and
         record["source_sha256"] == prefix_root["source"]["sha256"] and
         record["object_sha256"] == prefix_root["object"]["sha256"] and
         record["endpoints"] == [prefix_root["endpoint"]] and
         record["imports"] == ["P196.NeutralNineCap.EightBulkLocalColumns",
                               "P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"],
         "Accepted Prefix source/object/import/endpoint identity differs")
    for kind in ("source", "object"):
        pinned(accepted_root / "payload",
            {"path": record[kind], "sha256": record[kind + "_sha256"], "bytes": prefix_root[kind]["bytes"]})
    need(original["module"] == target_name and
         all(original[key] == target[key] for key in
             ("module", "path", "sha256", "bytes", "imports", "endpoints", "options",
              "classification", "definition_only", "new_mathematical_credit")) and
         original["actual_acceptance"] is False and original["pending_same_cohort"] == [] and
         target["new_mathematical_credit"] is True and
         [item["name"] for item in api["public_types"]] == target["endpoints"] and
         [item["header"] for item in api["public_types"]] ==
         [item["source_header"] for item in original["intended_types"]],
         "Fixed source descriptor or public statement differs")
    source_path = regular(bundle, "source/" + target_name.replace(".", "/") + ".lean")
    need(sha(source_path) == target["sha256"] and source_path.stat().st_size == target["bytes"],
         "Mathematical source bytes differ")
    text = source_path.read_text(encoding="utf-8")
    need(all(ord(char) <= 65535 for char in text), "Unexpected UTF16 coordinate width")
    need(re.findall(r"^import (\S+)$", text, re.M) == target["imports"] and
         re.findall(r"^set_option .+$", text, re.M) == target["options"] and
         re.findall(r"^namespace (\S+)$", text, re.M) == [original["namespace"]],
         "Source imports, options or namespace differ")
    scoped_endpoints(text, target["endpoints"], False)
    need(not re.search(r"\b(sorry|admit|axiom|native_decide|implemented_by)\b", text),
         "Unacceptable source token")
    for item in api["declarations"]:
        need(text[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
             text[item["start_utf16"]:item["type_end_utf16"]] == item["header"] and
             text.count(item["definition"]) == 1,
             "Complete source declaration header/body differs")
    suppliers = {}
    for item in api["supplier_sources"]:
        name, source_pin = item["module"], item["source"]
        need(name not in suppliers and name in complete["records"] and
             accepted[name]["source_sha256"] == source_pin["sha256"],
             "Supplier must be a unique accepted dependency")
        source_path = pinned(accepted_root / "payload",
            {"path": accepted[name]["source"], "sha256": source_pin["sha256"], "bytes": source_pin["bytes"]})
        provider = source_path.read_text(encoding="utf-8")
        need(all(ord(char) <= 65535 for char in provider), "Unexpected supplier UTF16 width")
        suppliers[name] = (source_pin, provider)
    supplier_spans = {}
    for item in api["consumed_supplier_spans"]:
        source_pin, provider = suppliers[item["module"]]
        need(provider[item["start_utf16"]:item["end_utf16"]] == item["definition"] and
             provider[item["start_utf16"]:item["type_end_utf16"]] == item["header"] and
             provider.count(item["definition"]) == 1 and item["definition"].startswith(item["header"]),
             "Complete exact supplier declaration differs")
        key = (item["module"], item["name"])
        need(key not in supplier_spans, "Duplicate supplier declaration")
        supplier_spans[key] = item
    for item in api["exact_private_aliases"]:
        source_pin, provider = suppliers[item["module"]]
        supplied = supplier_spans[(item["module"], item["supplier_declaration"])]
        need(text.count(item["macro_text"]) == 1 and item["supplier_source"] == source_pin and
             item["supplier_definition_pin"] == supplied["definition_pin"] and supplied["private"] is True and
             hashlib.sha256(item["macro_text"].encode("utf-8")).hexdigest() == item["macro_pin"]["sha256"],
             "Exact bound private alias differs")
        field = item["generated_projection"]
        if field is not None:
            need(supplied["kind"] == "structure" and
                 re.search(r"^\s+" + re.escape(field) + r"\s*:", supplied["definition"], re.M),
                 "Private structure projection has no exact provider field")
    seen, active, order = set(), set(), []
    def visit(name):
        need(name in accepted and name not in TARGET_BINDINGS, "External dependency must be accepted")
        need(name not in active, "Accepted dependency graph cycle")
        if name in seen:
            return
        active.add(name)
        for child in accepted[name]["imports"]:
            if child.startswith("P196."):
                visit(child)
        active.remove(name)
        seen.add(name)
        order.append(name)
    for child in target["imports"]:
        need(child.startswith("P196."), "No standard direct import is allowed")
        visit(child)
    need(order == complete["order"] and sorted(seen) == original["required_project_dependency_names"] ==
         STAGING["required_project_dependency_names"] and
         len(seen) == original["required_project_dependency_count"] == 102 and
         set(complete["records"]) == seen and STAGING["same_cohort_imports"] == [] and
         STAGING["same_batch_predecessors_require_successful_strict_gates"] is True and
         STAGING["per_source_project_dependency_counts"] == {target_name: 102},
         "Exact DFS accepted102 closure differs")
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

