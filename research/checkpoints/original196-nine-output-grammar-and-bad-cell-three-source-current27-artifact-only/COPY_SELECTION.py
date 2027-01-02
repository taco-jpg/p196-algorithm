def validate_legacy_copy_catalog():
    """Qualify exact historical32 and Bad24 records; install only the current27 closure."""
    global ORIGINAL32_MANIFEST, ORIGINAL32_AUTHORITY_CATALOG
    global BAD_ORIGINAL24_AUTHORITY_CATALOG, BAD_ORIGINAL24_SPECS
    expected = CURRENT27_PROVIDER_SPECS
    if (PROVIDERS["schema"] != "P196_NINE_OUTPUT_BAD_CELL_EXACT_TWENTY_SEVEN_COPY_CATALOG_V1"
            or PROVIDERS["status"] != "ALL_TWENTY_SEVEN_ORIGINAL_QUALIFICATIONS_AND_PHYSICAL_CARRIERS_AVAILABLE"
            or PROVIDERS["count"] != 27 or PROVIDERS["required_union"] != 27 or PROVIDERS["unused_providers"] != 0
            or PROVIDERS["accepted_pairs"] != expected[:12]
            or PROVIDERS["compiled_proof_providers"] != expected[12:]
            or PROVIDERS["native_inline_providers"] != [] or PROVIDERS["donors"] != []
            or PROVIDERS["authorities"] != CURRENT27_COPY_AUTHORITY_PINS
            or PROVIDERS["runtime"] != COPY_RUNTIME
            or PROVIDERS["topological_order"] != [p["module"] for p in expected]
            or PROVIDERS["source_bytes"] != sum(p["source"]["bytes"] for p in expected)
            or PROVIDERS["object_bytes"] != sum(p["object"]["bytes"] for p in expected)
            or M["provider_policy"]["count"] != 27 or M["provider_policy"]["required_union"] != 27
            or M["provider_policy"]["authorities"] != CURRENT27_COPY_AUTHORITY_PINS):
        raise RuntimeError("Only the exact twenty-seven qualified prerequisite copies are selected")
    ORIGINAL32_MANIFEST, _ = pinned_json(CURRENT27_COPY_AUTHORITY_PINS["original32_manifest"],
                                         "Actual original current32 frozen manifest")
    ORIGINAL32_AUTHORITY_CATALOG, _ = pinned_json(CURRENT27_COPY_AUTHORITY_PINS["original32_catalog"],
                                                  "Literal original current32 provider authority")
    available = validate_original32_copy_authority()
    if available != {p["module"] for p in CURRENT32_PROVIDER_SPECS} or len(available) != 32:
        raise RuntimeError("Complete inherited current32 qualification did not close")
    bad_manifest, _ = pinned_json(BAD_QUALIFICATION_BASIS["manifest"], "Executed Bad current24 frozen manifest")
    BAD_ORIGINAL24_AUTHORITY_CATALOG, _ = pinned_json(BAD_QUALIFICATION_BASIS["provider_catalog"],
                                                      "Literal executed Bad current24 catalogue")
    BAD_ORIGINAL24_SPECS = BAD_ORIGINAL24_AUTHORITY_CATALOG["compiled_proof_providers"]
    if (bad_manifest["controller_identity"] != BAD_QUALIFICATION_BASIS["controller"]
            or bad_manifest["provider_catalog"] != BAD_QUALIFICATION_BASIS["provider_catalog"]
            or bad_manifest["review_evidence"]["current_distinct_control_review"] != {
                "status": "CLOSED_DISTINCT_ROOT_CONTROL_REVIEW",
                "identity": BAD_QUALIFICATION_BASIS["Root_control"]}):
        raise RuntimeError("Executed Bad qualifier basis differs")
    historical23 = (BAD_ORIGINAL24_AUTHORITY_CATALOG["accepted_pairs"] + BAD_ORIGINAL24_SPECS)[:-1]
    current32 = {p["module"]: p for p in CURRENT32_PROVIDER_SPECS}
    if len(historical23) != 23 or BAD_ORIGINAL24_SPECS[-1] != BAD_PROVIDER_SPEC:
        raise RuntimeError("Exact historical original23 plus Bad authority differs")
    for p in historical23:
        if p["module"] not in available or p["module"] not in current32:
            raise RuntimeError("Unqualified historical prerequisite of accepted Bad")
        q = current32[p["module"]]
        if any(p[k] != q[k] for k in ("module", "source", "object", "imports", "transport")):
            raise RuntimeError("Historical Bad prerequisite byte/import/transport identity differs")
    original = validate_bad_singleton_original_pass()
    validate_bad_singleton_physical_copy(original)
    if BAD_COPY_VALIDATED is not True or BAD_PHYSICAL_VALIDATED is not True:
        raise RuntimeError("Accepted Bad original and physical qualification must close")
    retained = [CURRENT32_PROVIDER_SPECS[i - 1] for i in CURRENT27_ORIGINAL32_INDICES]
    if expected != retained + [BAD_PROVIDER_SPEC] or len(retained) != 26:
        raise RuntimeError("Current27 is the exact retained26 plus accepted Bad")
    union, _ = pinned_json(CURRENT27_COPY_AUTHORITY_PINS["source_union"], "Exact reviewed current27 copied union")
    projection = [{k: p[k] for k in ("module", "source", "object", "imports")} for p in expected]
    if (union["count"] != 27 or union["required_union"] != 27 or union["unused_providers"] != 0
            or union["ordered_owners"] != projection
            or union["retained_original32_indices"] != CURRENT27_ORIGINAL32_INDICES):
        raise RuntimeError("Exact current27 source/object/import union differs")
    ordered, edges = set(), []
    for p in expected:
        if p["module"] in ordered or p["module"] not in available | {BAD_PROVIDER_SPEC["module"]}:
            raise RuntimeError("Duplicate or unqualified current copied provider")
        for imported in p["imports"]:
            if imported.startswith("P196."):
                if imported not in ordered:
                    raise RuntimeError("Current copied provider topology differs")
                edges.append({"module": p["module"], "dependency": imported})
            elif imported != "Std":
                raise RuntimeError("Unreviewed external provider import")
        ordered.add(p["module"])
    if (len(ordered) != 27 or len(edges) != 33
            or PROVIDERS["project_edges"] != edges or PROVIDERS["standard_roots"] != ["Std"]):
        raise RuntimeError("Exact current27 copied graph did not close")
    return ordered

