def validate_legacy_copy_catalog():
    """Extend the literal executed current30 context by two accepted RAW copies."""
    global ORIGINAL30_MANIFEST, ORIGINAL30_AUTHORITY_CATALOG
    expected = CURRENT32_PROVIDER_SPECS
    if (PROVIDERS["schema"] != "P196_QUIET_GAP_FAMILY_EXACT_THIRTY_TWO_COPY_CATALOG_V1"
            or PROVIDERS["status"] != "ALL_THIRTY_TWO_ORIGINAL_QUALIFICATIONS_AND_PHYSICAL_CARRIERS_AVAILABLE"
            or PROVIDERS["count"] != 32 or PROVIDERS["required_union"] != 32 or PROVIDERS["unused_providers"] != 0
            or PROVIDERS["accepted_pairs"] != expected[:12]
            or PROVIDERS["compiled_proof_providers"] != expected[12:]
            or PROVIDERS["native_inline_providers"] != [] or PROVIDERS["donors"] != []
            or PROVIDERS["authorities"] != CURRENT32_COPY_AUTHORITY_PINS
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in expected]
            or PROVIDERS["source_bytes"] != sum(p["source"]["bytes"] for p in expected)
            or PROVIDERS["object_bytes"] != sum(p["object"]["bytes"] for p in expected)
            or M["provider_policy"]["count"] != 32 or M["provider_policy"]["required_union"] != 32
            or M["provider_policy"]["authorities"] != CURRENT32_COPY_AUTHORITY_PINS):
        raise RuntimeError("Only the exact thirty-two qualified prerequisite copies are selected")
    policy, _ = pinned_json(REPAIR_PARENT_COPY_POLICY_PIN, "Exact accepted repair-parent copy policy")
    if policy != REPAIR_PARENT_COPY_POLICY:
        raise RuntimeError("Exact accepted repair-parent copy policy differs")
    ORIGINAL30_MANIFEST, _ = pinned_json(REPAIR_PARENT_ORIGINAL_PINS["original_manifest"],
                                         "Actual original current30 frozen manifest")
    ORIGINAL30_AUTHORITY_CATALOG, _ = pinned_json(REPAIR_PARENT_ORIGINAL_PINS["original_provider_catalog"],
                                                  "Literal original current30 provider authority")
    available = validate_original30_copy_authority()
    if available != {p["module"] for p in FAMILY_CURRENT_PROVIDER_SPECS} or len(available) != 30:
        raise RuntimeError("Complete inherited current30 qualification did not close")
    original = validate_repair_parent_originals(available)
    validate_repair_parent_physical_copies(original)
    if REPAIR_PARENT_COPIES_VALIDATED is not True:
        raise RuntimeError("Both accepted repair-parent physical copies must close")
    available.update(p["module"] for p in REPAIR_PARENT_PROVIDER_SPECS)
    union, _ = pinned_json(CURRENT32_COPY_AUTHORITY_PINS["source_union"], "Exact reviewed current32 copied union")
    projection = [{k: p[k] for k in ("module", "source", "object", "imports")} for p in expected]
    if union["count"] != 32 or union["required_union"] != 32 or union["unused_providers"] != 0 or union["ordered_owners"] != projection:
        raise RuntimeError("Exact current32 source/object/import union differs")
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
    if (available != ordered or len(ordered) != 32 or len(edges) != 40
            or PROVIDERS["project_edges"] != edges or PROVIDERS["standard_roots"] != ["Std"]):
        raise RuntimeError("Exact current32 copied graph did not close")
    return available

