def validate_legacy_copy_catalog():
    """Qualify original32 evidence, then install only the exact current28 closure."""
    global ORIGINAL32_MANIFEST, ORIGINAL32_AUTHORITY_CATALOG
    expected = CURRENT28_PROVIDER_SPECS
    if (PROVIDERS["schema"] != "P196_EVEN_ZERO_COMPLETE_RAW_EXACT_TWENTY_EIGHT_COPY_CATALOG_V1"
            or PROVIDERS["status"] != "ALL_TWENTY_EIGHT_ORIGINAL_QUALIFICATIONS_AND_PHYSICAL_CARRIERS_AVAILABLE"
            or PROVIDERS["count"] != 28 or PROVIDERS["required_union"] != 28 or PROVIDERS["unused_providers"] != 0
            or PROVIDERS["accepted_pairs"] != expected[:12]
            or PROVIDERS["compiled_proof_providers"] != expected[12:]
            or PROVIDERS["native_inline_providers"] != [] or PROVIDERS["donors"] != []
            or PROVIDERS["authorities"] != CURRENT28_COPY_AUTHORITY_PINS
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in expected]
            or PROVIDERS["source_bytes"] != sum(p["source"]["bytes"] for p in expected)
            or PROVIDERS["object_bytes"] != sum(p["object"]["bytes"] for p in expected)
            or M["provider_policy"]["count"] != 28 or M["provider_policy"]["required_union"] != 28
            or M["provider_policy"]["authorities"] != CURRENT28_COPY_AUTHORITY_PINS):
        raise RuntimeError("Only the exact twenty-eight qualified prerequisite copies are selected")
    ORIGINAL32_MANIFEST, _ = pinned_json(CAP_ORIGINAL_PINS["original_manifest"],
                                         "Actual original current32 frozen manifest")
    ORIGINAL32_AUTHORITY_CATALOG, _ = pinned_json(CAP_ORIGINAL_PINS["original_provider_catalog"],
                                                  "Literal original current32 provider authority")
    available = validate_original32_copy_authority()
    if available != {p["module"] for p in CURRENT32_PROVIDER_SPECS} or len(available) != 32:
        raise RuntimeError("Complete inherited current32 qualification did not close")
    original = validate_cap_original_pass(available)
    validate_cap_physical_copy(original)
    if CAP_COPY_VALIDATED is not True:
        raise RuntimeError("Accepted cap original and physical qualification must close")
    retained = [CURRENT32_PROVIDER_SPECS[i - 1] for i in CURRENT28_ORIGINAL32_INDICES]
    if expected != retained + [CAP_PROVIDER_SPEC] or len(retained) != 27:
        raise RuntimeError("Current28 is the exact retained27 plus accepted cap")
    union, _ = pinned_json(CURRENT28_COPY_AUTHORITY_PINS["source_union"], "Exact reviewed current28 copied union")
    projection = [{k: p[k] for k in ("module", "source", "object", "imports")} for p in expected]
    if (union["count"] != 28 or union["required_union"] != 28 or union["unused_providers"] != 0
            or union["ordered_owners"] != projection
            or union["retained_original32_indices"] != CURRENT28_ORIGINAL32_INDICES):
        raise RuntimeError("Exact current28 source/object/import union differs")
    ordered, edges = set(), []
    for p in expected:
        if p["module"] in ordered or p["module"] not in available | {CAP_PROVIDER_SPEC["module"]}:
            raise RuntimeError("Duplicate or unqualified current copied provider")
        for imported in p["imports"]:
            if imported.startswith("P196."):
                if imported not in ordered:
                    raise RuntimeError("Current copied provider topology differs")
                edges.append({"module": p["module"], "dependency": imported})
            elif imported != "Std":
                raise RuntimeError("Unreviewed external provider import")
        ordered.add(p["module"])
    if (len(ordered) != 28 or len(edges) != 33
            or PROVIDERS["project_edges"] != edges or PROVIDERS["standard_roots"] != ["Std"]):
        raise RuntimeError("Exact current28 copied graph did not close")
    return ordered

