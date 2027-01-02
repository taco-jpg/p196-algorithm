def validate_legacy_copy_catalog():
    """Select the exact current30 tuples from the preserved original33 authority."""
    global ORIGINAL33_AUTHORITY_CATALOG
    expected = FAMILY_CURRENT_PROVIDER_SPECS
    if (PROVIDERS["schema"] != "P196_QUIET_GAP_FAMILY_EXACT_THIRTY_COPY_CATALOG_V1"
            or PROVIDERS["status"] != "ALL_THIRTY_ORIGINAL_QUALIFICATIONS_AND_PHYSICAL_CARRIERS_AVAILABLE"
            or PROVIDERS["count"] != 30 or PROVIDERS["required_union"] != 30 or PROVIDERS["unused_providers"] != 0
            or PROVIDERS["accepted_pairs"] != expected[:12]
            or PROVIDERS["compiled_proof_providers"] != expected[12:]
            or PROVIDERS["native_inline_providers"] != [] or PROVIDERS["donors"] != []
            or PROVIDERS["authorities"] != FAMILY_COPY_AUTHORITY_PINS
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in expected]
            or PROVIDERS["source_bytes"] != sum(p["source"]["bytes"] for p in expected)
            or PROVIDERS["object_bytes"] != sum(p["object"]["bytes"] for p in expected)
            or M["provider_policy"]["count"] != 30 or M["provider_policy"]["required_union"] != 30
            or M["provider_policy"]["authorities"] != FAMILY_COPY_AUTHORITY_PINS):
        raise RuntimeError("Only the exact thirty qualified family prerequisite copies are selected")
    policy, _ = pinned_json(FAMILY_COPY_POLICY_PIN, "Accepted family original and physical policy")
    if policy != FAMILY_COPY_POLICY:
        raise RuntimeError("Exact accepted family copy policy differs")
    ORIGINAL33_AUTHORITY_CATALOG, _ = pinned_json(ORIGINAL33_AUTHORITY_CATALOG_PIN,
                                                  "Preserved original33 qualification catalogue")
    historical = validate_original33_copy_authority()
    if historical != {p["module"] for p in LITERAL89_PROVIDER_SPECS} or len(historical) != 33:
        raise RuntimeError("Complete inherited original33 qualification did not close")
    omitted = set(FAMILY_COPY_POLICY["current_context"]["omitted_from_installation"])
    retained = [p for p in LITERAL89_PROVIDER_SPECS if p["module"] not in omitted]
    if (len(omitted) != 4 or len(retained) != 29 or retained != expected[:-1]
            or expected[-1] != FAMILY_PROVIDER_SPEC
            or PROVIDERS["inherited_qualification"]["omitted_from_current_installation"]
               != FAMILY_COPY_POLICY["current_context"]["omitted_from_installation"]):
        raise RuntimeError("Literal selected29 historical provider rows differ")
    union, _ = pinned_json(FAMILY_COPY_AUTHORITY_PINS["source_union"], "Exact four-source thirty-provider union")
    projection = [{k: p[k] for k in ("module", "source", "object", "imports")} for p in expected]
    if union["count"] != 30 or union["ordered_owners"] != projection:
        raise RuntimeError("Exact reviewed current30 source/object/import union differs")
    available = {p["module"] for p in retained}
    original = validate_family_original_pass(available)
    validate_family_physical_copy(original)
    if FAMILY_COPY_VALIDATED is not True:
        raise RuntimeError("Accepted family physical copy did not close")
    available.add(FAMILY_PROVIDER_SPEC["module"])
    ordered, edges = set(), []
    for p in expected:
        if p["module"] in ordered:
            raise RuntimeError("Duplicate current copied provider")
        for imported in p["imports"]:
            if imported.startswith("P196."):
                if imported not in ordered:
                    raise RuntimeError("Current copied provider topology differs")
                edges.append({"module": p["module"], "dependency": imported})
            elif imported != "Std":
                raise RuntimeError("Unreviewed external provider import")
        ordered.add(p["module"])
    if (available != ordered or len(ordered) != 30 or len(edges) != 37
            or PROVIDERS["project_edges"] != edges or PROVIDERS["standard_roots"] != ["Std"]):
        raise RuntimeError("Exact current30 copied graph did not close")
    return available

