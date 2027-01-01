    next_adoption = json.loads(get_blob(m["baseline"]["native7_adoption"]))
    require(next_adoption["schema"] == "P196_FINITE196_NATIVE7_ROOT_ADOPTION_V1" and
        next_adoption["status"] == "VERIFIED_COMPLETE_NATIVE7_PARTITION" and
        next_adoption["origin"]["run_id"] == 53143451248 and
        next_adoption["origin"]["job_id"] == 164566200286 and
        next_adoption["prior_adoption"] == m["baseline"]["native6_adoption"] and
        next_adoption["prior_actual116"] == m["baseline"]["actual116"] and
        next_adoption["findings"] == [] and next_adoption["complete_batch"] is True and
        len(next_adoption["source_and_type_admissions"]) == 2 and
        len(next_adoption["consumed"]) == 4 and len(next_adoption["rejected_sources"]) == 2 and
        next_adoption["uninvoked"] == next_adoption["unresolved_sources"] ==
        next_adoption["no_source_entry"] == [] and
        next_adoption["original_provider_count"] == 116 and
        next_adoption["provider_count_after_admission"] == 118 and
        next_adoption["provider_recompilations"] == 0 and
        next_adoption["binary_full_readback"] == m["baseline"]["native7_member_readback"],
        "Exact actual Native7 two-admission partial-success partition")
    require([r["status"] for r in next_adoption["source_dispositions"]] == [
            "SOURCE_PASS_TYPE_REJECTED", "SOURCE_AND_TYPE_PASS_CANDIDATE",
            "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_REJECTED"] and
        [r["module"] for r in next_adoption["source_and_type_admissions"]] == [
            "P196.OriginalMotifPrefixCycle", "P196.OriginalMotifPositiveReturn"] and
        sum(r["public_types"] for r in next_adoption["source_and_type_admissions"]) == 15 and
        sum(len(r["ordered_source_audits"]) for r in
            next_adoption["source_and_type_admissions"]) == 8,
        "Original source-PASS/type-rejected distinction and exact two full-type admissions")
    next_providers = json.loads(get_blob(m["baseline"]["actual118"]))
    require(next_providers["schema"] == "P196_ACTUAL118_QUALIFIED_PROVIDER_TABLE_V1" and
        next_providers["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE7_PARTITION_ADOPTED" and
        next_providers["retained_actual116"] == m["baseline"]["actual116"] and
        next_providers["adoption"] == m["baseline"]["native7_adoption"] and
        next_providers["current1021"] == m["baseline"]["current1021"] and
        next_providers["providers"][:116] == latest_providers["providers"] and
        next_providers["providers"][116:] == next_adoption["source_and_type_admissions"] and
        len(next_providers["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        next_providers["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"] and
        next_providers["binary_full_readback"] == {
            "prior116": latest_providers["binary_full_readback"],
            "native7": m["baseline"]["native7_member_readback"]},
        "Exact actual118 retained original provider scopes")
    next_current = json.loads(get_blob(m["baseline"]["current1021"]))
    next_ids = sorted(set(latest["excluded_source_ids"]) |
        {x["source"]["git_blob"] for x in next_adoption["consumed"]})
    require(next_current["schema"] == "P196_CURRENT_ORIGINAL1021_CONSUMPTION_V1" and
        next_current["status"] == "ROOT_ADOPTED_CURRENT_EXACT1021" and
        next_current["prior_context"] == m["baseline"]["current1017"] and
        next_current["native7_adoption"] == m["baseline"]["native7_adoption"] and
        next_current["entered_native7"] == next_adoption["consumed"] and
        next_current["native7_uninvoked"] == next_adoption["uninvoked"] and
        next_current["native7_unresolved"] == next_adoption["unresolved_sources"] and
        next_current["native7_no_source_entry"] == next_adoption["no_source_entry"] and
        next_current["count"] == CURRENT_CONSUMED_COUNT and
        next_current["excluded_source_ids"] == next_ids and
        len(set(next_ids)) == CURRENT_CONSUMED_COUNT,
        "Exact current1021 source-consumption union")
    ratification7 = json.loads(get_blob(m["baseline"]["native7_ratification"]))
    require(ratification7["schema"] == "P196_FINITE196_NATIVE7_ROOT_RATIFICATION_V1" and
        ratification7["status"] == "ROOT_ADOPTED_EXACT_NATIVE7_PARTITION" and
        ratification7["adoption"] == m["baseline"]["native7_adoption"] and
        ratification7["current1021"] == m["baseline"]["current1021"] and
        ratification7["actual118"] == m["baseline"]["actual118"] and
        ratification7["observation"] == next_adoption["observer_result"] and
        ratification7["observer_peer"] == next_adoption["observer_peer"] and
        ratification7["complete_current_member_readback"] == m["baseline"]["native7_member_readback"] and
        ratification7["counts"] == {"prior_providers": 116, "admitted": 2, "providers": 118,
            "entered": 4, "rejected": 2, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1021, "new_public_types": 15,
            "new_ordered_audits": 8} and
        ratification7["provider_object_bytes"] == 66979016 and
        ratification7["actual_observer_invocations"] == ratification7["actual_adopter_invocations"] ==
        ratification7["actual_original_log_acquisitions"] == 1,
        "Root Native7 ratification of exact saved observation")
    require(next_current["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1021"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1021 exclusion set")
    providers = next_providers["providers"]
