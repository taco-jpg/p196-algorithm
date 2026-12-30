def authenticate_head13_native33_originals(manifest, api, metadata):
    current_list = manifest["original_objects"] + manifest["foundation_bundle"]["selected"]
    current = {row["module"]: row for row in current_list}
    require(len(manifest["original_objects"]) == 7 and
            len(manifest["foundation_bundle"]["selected"]) == 50 and
            len(current_list) == len(current) == 57,
            "exact current Head13 original partition before historical projection")
    previous = metadata["RECENT_NATIVE33_RESTORATION.json"]
    prior_list = previous["original_objects"] + previous["foundation_bundle"]["selected"]
    prior = {row["module"]: row for row in prior_list}
    require(len(prior_list) == len(prior) == 153,
            "complete unique historical153 original rows")
    added = ("P196.W20ScalarT240.ActualPrefixGuardedForward",
             "P196.W20ScalarT240.PrefixTreeMembership")
    extra_rows = [row for row in manifest["original_objects"] if row["module"] in added]
    require(len(extra_rows) == 2 and {row["module"] for row in extra_rows} == set(added) and
            all(prior.get(module) == current[module] for module in added),
            "both added legacy imports retain complete exact historical rows and qualifications")
    module = "P196.W20ScalarT240.ActualPrefixForward"
    require(manifest["selected_forward_official_modules"] == [module] and
            len(manifest["forward_official_originals"]) == 1 and
            manifest["forward_official_originals"][0] == current[module] and
            current[module]["qualification"] == "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS" and
            prior.get(module) == HISTORICAL_FORWARD_ROW and
            current[module]["source"] == HISTORICAL_FORWARD_ROW["source"] and
            current[module]["object"] == HISTORICAL_FORWARD_ROW["object"],
            "separate official Forward overlay has exactly the historical source and raw object")
    projected = dict(manifest)
    projected["original_objects"] = [
        HISTORICAL_FORWARD_ROW if row["module"] == module else row
        for row in manifest["original_objects"] if row["module"] not in added
    ]
    require(len(projected["original_objects"]) == 5 and
            len(projected["original_objects"]) + len(projected["foundation_bundle"]["selected"]) == 55,
            "exact historical55 authentication view only")
    authenticated = authenticate_recent_originals(projected, api, metadata)
    authenticated["head13_current_import_view"] = {
        "schema": "p196-head13-native33-authentication-projection-v1",
        "status": "CURRENT57_BOUND_TO_EXACT_HISTORICAL55_AUTHENTICATION_VIEW",
        "current_original_count": 57, "historical_view_count": 55,
        "added_legacy_modules": list(added),
        "added_legacy_rows": extra_rows,
        "historical_forward_row": HISTORICAL_FORWARD_ROW,
        "current_official_forward_row": current[module],
        "current_manifest_unchanged": True,
        "projection_for_authentication_only": True,
        "projected_rows_installed": False,
        "official_forward_authentication": "REQUIRED_SEPARATELY_BEFORE_ANY_RESTORATION",
        "raw_verification_completed": False,
        "canonical_acceptance": False, "ledger_adoption": False
    }
    return authenticated

