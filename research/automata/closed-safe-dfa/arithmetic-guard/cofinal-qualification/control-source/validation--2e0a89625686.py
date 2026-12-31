def api(path):
    if not re.fullmatch(r"/actions/artifacts/[0-9]+", path):
        raise RuntimeError("Only exact original artifact metadata is permitted")
    if int(path.rsplit("/", 1)[1]) not in _DONOR_IDS:
        raise RuntimeError("Original artifact is outside the reviewed nineteen donors")
    return _API_JSON("/repos/" + REPO + path, maximum=1024 * 1024)


def validate_copy_descriptor(descriptor):
    if (descriptor["schema"] != "P196_ROOT494839_ROOT361_COFINAL_COPY_DESCRIPTOR_V1"
            or descriptor["status"] != "DISABLED_COPY_ONLY_COMPONENT_NO_EXECUTION"
            or descriptor["plan"]["git_blob"] != "48b69c0cdb25ad2e4aa95f535ba174d1d5541a36"
            or descriptor["original_controller"]["git_blob"] != "4328701b5f78db5bdedc1ac1c19e7c117bf5af64"
            or descriptor["original_manifest"]["git_blob"] != "d895652027b6c91e5fdb856bfd65cab88fa49166"):
        raise RuntimeError("Exact reviewed copy-only preparation differs")
    plan, _ = pinned_json(descriptor["plan"], "Root exact twenty-two-module import plan")
    catalogue, _ = pinned_json(descriptor["provider_catalogue"], "Original twenty-provider catalogue")
    selected, _ = pinned_json(descriptor["selected_source_catalogue"], "Original four-source selection")
    routes, _ = pinned_json(descriptor["selected_copy_routes"], "Original four full-PASS copy routes")
    adoption, _ = pinned_json(descriptor["original_adoption"], "Root original four-source adoption")
    old_manifest, _ = pinned_json(descriptor["original_manifest"], "Original executed manifest")
    authority, _ = pinned_json(descriptor["accepted_authority"], "Original accepted-pair authority")
    index, _ = pinned_json(descriptor["provider_archive_index"], "Original provider archive index")
    expected_inputs = {"provider_catalog": "provider_catalogue",
                       "selected_source_catalog": "selected_source_catalogue",
                       "adoption": "original_adoption", "copy_routes": "selected_copy_routes"}
    for old_key, current_key in expected_inputs.items():
        if plan["root361"][old_key] != descriptor[current_key]:
            raise RuntimeError("Root original authority pin differs")
    if (plan["counts"] != {"needed": 22, "current_exact_overlap": 1,
                          "new_qualified_objects": 21, "new_object_bytes": 8934672}
            or plan["exact_overlap"] != descriptor["overlap"]
            or plan["root_module"] != "P196.CarrySwitchMaximalRuns"
            or catalogue["count"] != 20
            or len(catalogue["accepted_pairs"]) != 3
            or len(catalogue["compiled_proof_providers"]) != 16
            or len(catalogue["native_inline_providers"]) != 1
            or len(catalogue["donors"]) != 17
            or plan["original_archive_donors"] != catalogue["donors"]
            or catalogue["accepted_authority"] != descriptor["accepted_authority"]
            or catalogue["cache_index"] != descriptor["provider_archive_index"]):
        raise RuntimeError("Original provider and authority counts differ")
    selected_names = ["P196.CarrySwitchCofinalRuns", "P196.CarrySwitchMaximalRuns"]
    if descriptor["selected_route_modules"] != selected_names or routes["count"] != 4:
        raise RuntimeError("Only the two original required selected modules may be appended")
    added = [p for p in routes["providers"] if p["module"] in selected_names]
    if [p["module"] for p in added] != selected_names:
        raise RuntimeError("Required original selected routes are missing or duplicated")
    for provider in added:
        choice = [x for x in selected["sources"] if x["module"] == provider["module"]]
        accepted = [x for x in adoption["results"] if x["module"] == provider["module"]]
        if len(choice) != 1 or len(accepted) != 1:
            raise RuntimeError("Original selected or adopted row is not unique")
        choice, accepted = choice[0], accepted[0]
        if (choice["source_identity"] != provider["source"]
                or choice["imports"] != provider["imports"]
                or choice["exact_ordered_audit_names"] != provider["exact_ordered_audit_names"]
                or accepted["source"] != provider["source"]
                or accepted["object"] != provider["object"]
                or accepted["receipt"] != provider["receipt"]
                or accepted["status"] != PASS or accepted["source_invocations"] != 1
                or accepted["exact_ordered_audits"] != provider["recorded_audit_reports"]
                or provider["verification_scope"] != "PUBLIC_THEOREM_AUDITS"
                or provider["imported_type_check_names"] != []
                or provider["existing_imported_api_audit_count"] != 0):
            raise RuntimeError("Exact selected-source adoption or narrower audit scope differs")
        checked(choice["full_source_utf8"].encode(), provider["source"], "Original selected source")
    providers = {
        "accepted_pairs": catalogue["accepted_pairs"],
        "compiled_proof_providers": catalogue["compiled_proof_providers"] + added,
        "native_inline_providers": catalogue["native_inline_providers"],
        "donors": catalogue["donors"] + [p["compile_artifact"] for p in added],
    }
    rows = providers["accepted_pairs"] + providers["compiled_proof_providers"] + providers["native_inline_providers"]
    by_module = {p["module"]: p for p in rows}
    plan_rows = {p["module"]: p for p in plan["providers"]}
    if len(rows) != len(by_module) or len(by_module) != 22 or set(by_module) != set(plan_rows):
        raise RuntimeError("The exact original provider cone differs")
    for module, provider in by_module.items():
        planned = plan_rows[module]
        original = dict(planned["original_provider_record"])
        original.pop("origin_group", None)
        if original != provider:
            raise RuntimeError("Whole original provider record differs: " + module)
        for key in ("source", "object", "imports"):
            if planned[key] != provider[key]:
                raise RuntimeError("Root plan projection differs: " + module + " " + key)
        if planned["reuse_current_object"] != (module == descriptor["overlap"]["module"]):
            raise RuntimeError("Original Foundation overlap classification differs")
    foundation = by_module[descriptor["overlap"]["module"]]
    if (foundation["source"]["git_blob"] != descriptor["overlap"]["source"]
            or foundation["object"]["git_blob"] != descriptor["overlap"]["object"]
            or foundation["verification_scope"] != "ORIGINAL_NATIVE_COMPILATION_AND_126_INLINE_AXIOMS_ONLY"
            or foundation["separate_official_checker"] is not False
            or foundation["independent_imported_audit"] is not False):
        raise RuntimeError("Existing Foundation identity or native-only scope differs")
    order = descriptor["topological_modules"]
    if len(order) != 22 or set(order) != set(by_module):
        raise RuntimeError("Exact topological copy order differs")
    available = set()
    for module in order:
        if any(dep.startswith("P196.") and dep not in available for dep in by_module[module]["imports"]):
            raise RuntimeError("Original direct provider imports are not closed topologically")
        available.add(module)
    copy_modules = [m for m in order if m != foundation["module"]]
    if (descriptor["copy_modules"] != copy_modules
            or sum(by_module[m]["object"]["bytes"] for m in copy_modules) != 8934672):
        raise RuntimeError("Exact twenty-one copied identities or byte count differs")
    donors = providers["donors"]
    if (len(donors) != 19 or len({d["donor_id"] for d in donors}) != 19
            or len({d["artifact_id"] for d in donors}) != 19
            or sum(d["outer_archive"]["bytes"] for d in donors) != 135609467):
        raise RuntimeError("Exact nineteen original archive identities differ")
    donor_map = {d["donor_id"]: d for d in donors}
    for provider in providers["compiled_proof_providers"]:
        if donor_map[provider["donor_id"]] != provider["compile_artifact"]:
            raise RuntimeError("Whole original compile donor differs")
    if (authority["schema"] != "p196-current-native-accepted-core958/v1"
            or authority["accepted_count"] != 958
            or index["schema"] != "FFBA_COPIED_PROVIDER_ARTIFACT_INDEX_V1"
            or index["status"] != "COPY_ONLY_HASH_MATCHED_NO_NEW_ACCEPTANCE"
            or index["provider_count"] != 471 or index["member_count"] != 942
            or index["uncompressed_bytes"] != 395118730):
        raise RuntimeError("Original accepted authority or provider index differs")
    for provider in providers["accepted_pairs"]:
        accepted_rows = [x for x in authority["pairs"] if x["module"] == provider["module"]]
        index_rows = [x for x in index["pairs"] if x["module"] == provider["module"]]
        if len(accepted_rows) != 1 or len(index_rows) != 1:
            raise RuntimeError("Original accepted archive row is not unique")
        accepted_row, index_row = accepted_rows[0], index_rows[0]
        if (accepted_row["imports"] != provider["imports"]
                or accepted_row["source_sha256"] != provider["source"]["sha256"]
                or accepted_row["object_sha256"] != provider["object"]["sha256"]
                or provider["accepted_authority"] != descriptor["accepted_authority"]
                or index["inner_archive"] != donor_map[provider["donor_id"]]["inner_archive"]):
            raise RuntimeError("Original accepted pair authority differs")
        for kind in ("source", "object"):
            identity_fields_match(index_row[kind], provider[kind], "Original indexed accepted pair")
            if index_row[kind]["member"] != provider[kind + "_member_suffix"]:
                raise RuntimeError("Original indexed member differs")
    if old_manifest["allowed_axioms"] != ["propext", "Classical.choice", "Quot.sound"]:
        raise RuntimeError("Original axiom policy differs")
    if old_manifest["standard_object_catalog"] != {
            "bytes": 260922, "git_blob": "c61513526f4dbc8d56dbc2e006df20a49d046dfc",
            "sha256": "1d198ecde5ae55fdd7521636170a2a559df51d24556763665aa13fbdb01aa4c2"}:
        raise RuntimeError("Original standard-library identity differs")
    return plan, providers, old_manifest, by_module
