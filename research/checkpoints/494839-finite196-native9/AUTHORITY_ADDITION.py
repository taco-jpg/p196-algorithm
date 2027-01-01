    adoption8 = json.loads(get_blob(m["baseline"]["native8_adoption"]))
    require(adoption8["schema"] == "P196_FINITE196_NATIVE8_ROOT_ADOPTION_V1" and
        adoption8["status"] == "VERIFIED_COMPLETE_NATIVE8_PARTITION" and
        adoption8["origin"]["run_id"] == 53146616323 and
        adoption8["origin"]["job_id"] == 164576174716 and
        adoption8["prior_adoption"] == m["baseline"]["native7_adoption"] and
        adoption8["prior_actual118"] == m["baseline"]["actual118"] and
        adoption8["findings"] == [] and adoption8["complete_batch"] is True and
        len(adoption8["source_and_type_admissions"]) == 3 and
        len(adoption8["consumed"]) == 4 and len(adoption8["rejected_sources"]) == 1 and
        adoption8["uninvoked"] == adoption8["unresolved_sources"] ==
        adoption8["no_source_entry"] == [] and
        adoption8["original_provider_count"] == 118 and
        adoption8["provider_count_after_admission"] == 121 and
        adoption8["provider_recompilations"] == 0 and
        adoption8["new_original_object_bytes"] == 1531616 and
        adoption8["binary_full_readback"] == m["baseline"]["native8_member_readback"],
        "Exact original Native8 three-admission partition")
    require([r["status"] for r in adoption8["source_dispositions"]] == [
            "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_AND_TYPE_PASS_CANDIDATE",
            "SOURCE_AND_TYPE_PASS_CANDIDATE", "SOURCE_REJECTED"] and
        [r["module"] for r in adoption8["source_and_type_admissions"]] == [
            "P196.OriginalMotifCycleBudget", "P196.OriginalMotifFourObstruction",
            "P196.OriginalModNinePhase"] and
        sum(r["public_types"] for r in adoption8["source_and_type_admissions"]) == 12 and
        sum(len(r["ordered_source_audits"]) for r in adoption8["source_and_type_admissions"]) == 11,
        "Exactly three original source and full-type admissions")
    providers9 = json.loads(get_blob(m["baseline"]["actual121"]))
    require(providers9["schema"] == "P196_ACTUAL121_QUALIFIED_PROVIDER_TABLE_V1" and
        providers9["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE8_PARTITION_ADOPTED" and
        providers9["retained_actual118"] == m["baseline"]["actual118"] and
        providers9["adoption"] == m["baseline"]["native8_adoption"] and
        providers9["current1025"] == m["baseline"]["current1025"] and
        providers9["providers"][:118] == next_providers["providers"] and
        providers9["providers"][118:] == adoption8["source_and_type_admissions"] and
        len(providers9["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        providers9["counts"]["total_object_bytes"] == EXPECTED_COUNTS["copied_object_bytes"] and
        providers9["binary_full_readback"] == {
            "prior118": next_providers["binary_full_readback"],
            "native8": m["baseline"]["native8_member_readback"]},
        "Exact original118 rows plus three qualified Native8 objects")
    current9 = json.loads(get_blob(m["baseline"]["current1025"]))
    ids9 = sorted(set(next_current["excluded_source_ids"]) |
        {r["source"]["git_blob"] for r in adoption8["consumed"]})
    require(current9["schema"] == "P196_CURRENT_ORIGINAL1025_CONSUMPTION_V1" and
        current9["status"] == "ROOT_ADOPTED_CURRENT_EXACT1025" and
        current9["prior_context"] == m["baseline"]["current1021"] and
        current9["native8_adoption"] == m["baseline"]["native8_adoption"] and
        current9["entered_native8"] == adoption8["consumed"] and
        current9["entered_native8_count"] == 4 and
        current9["native8_uninvoked"] == adoption8["uninvoked"] and
        current9["native8_unresolved"] == adoption8["unresolved_sources"] and
        current9["native8_no_source_entry"] == adoption8["no_source_entry"] and
        current9["count"] == CURRENT_CONSUMED_COUNT and
        current9["excluded_source_ids"] == ids9 and
        len(set(ids9)) == CURRENT_CONSUMED_COUNT,
        "Exact current1025 source-consumption union")
    ratification8 = json.loads(get_blob(m["baseline"]["native8_ratification"]))
    require(ratification8["schema"] == "P196_FINITE196_NATIVE8_ROOT_RATIFICATION_V1" and
        ratification8["status"] == "ROOT_ADOPTED_EXACT_CURRENT_NATIVE_PARTITION" and
        ratification8["authority"] == {
            "adoption": m["baseline"]["native8_adoption"],
            "current1025": m["baseline"]["current1025"],
            "actual121": m["baseline"]["actual121"]} and
        ratification8["prior_authority"] == {
            "adoption": m["baseline"]["native7_adoption"],
            "current1021": m["baseline"]["current1021"],
            "actual118": m["baseline"]["actual118"],
            "ratification": m["baseline"]["native7_ratification"]} and
        [ratification8["original"][k] for k in ("run_id", "job_id", "head", "stage")] ==
        [adoption8["origin"][k] for k in ("run_id", "job_id", "head", "stage")] and
        ratification8["original"]["inventory"] == adoption8["inventory"] and
        ratification8["verification"]["actual_observation"] == adoption8["observer_result"] and
        ratification8["verification"]["actual_input"] == adoption8["observer_input"] and
        ratification8["verification"]["observer"] == adoption8["observer"] and
        ratification8["verification"]["plan"] == adoption8["observer_plan"] and
        ratification8["verification"]["observer_peer"] == adoption8["observer_peer"] and
        ratification8["verification"]["custody"] == adoption8["custody"] and
        ratification8["verification"]["member_readback"] == m["baseline"]["native8_member_readback"] and
        ratification8["verification"]["comparisons"] == adoption8["comparisons"] == 743 and
        ratification8["verification"]["findings"] == 0 and
        ratification8["verification"]["actual_observer_invocations"] ==
        ratification8["verification"]["actual_data_adopter_invocations"] ==
        ratification8["verification"]["original_log_acquisitions"] == 1 and
        ratification8["counts"] == {"prior_providers": 118, "admitted": 3, "providers": 121,
            "entered": 4, "rejected": 1, "uninvoked": 0, "unresolved": 0,
            "no_source_entry": 0, "exclusions": 1025, "new_public_types": 12,
            "new_ordered_audits": 11, "new_object_bytes": 1531616,
            "qualified_object_bytes": 68510632},
        "Root Native8 ratification of exact saved observation and complete member custody")
    require(current9["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1025"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1025 exclusion set")
    providers = providers9["providers"]
