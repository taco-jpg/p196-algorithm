function buildNative29AuthorityBlock(d,H){
 const must=(v,m)=>{if(!v)throw Error(m)},j=v=>{const s=JSON.stringify(v);must(!s.includes('"""'),"Safe exact JSON literal");return 'json.loads(r"""'+s+'""")';};
 const a=d.native28_adoption.data,r=d.native28_ratification.data;
 const fields=["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"];
 const scopes=a.source_and_type_admissions.map(row=>Object.fromEntries(fields.map(k=>[k,row[k]])));
 return `    adoption28 = json.loads(get_blob(m["baseline"]["native28_adoption"]))
    require(adoption28["schema"] == "P196_FINITE196_NATIVE28_ROOT_ADOPTION_V1" and
        adoption28["status"] == "VERIFIED_COMPLETE_NATIVE28_PARTITION" and
        adoption28["origin"] == ${j(a.origin)} and
        adoption28["prior_actual171"] == m["baseline"]["actual171"] and
        adoption28["prior_adoption"] == m["baseline"]["native27_adoption"] and
        adoption28["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption28["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption28["findings"] == [] and adoption28["complete_batch"] is True and
        adoption28["comparisons"] == 817 and
        len(adoption28["source_and_type_admissions"]) == 2 and
        len(adoption28["consumed"]) == 6 and len(adoption28["rejected_sources"]) == 4 and
        adoption28["uninvoked"] == [] and
        adoption28["unresolved_sources"] == adoption28["no_source_entry"] == [] and
        adoption28["original_provider_count"] == 171 and
        adoption28["provider_count_after_admission"] == 173 and
        adoption28["prior_provider_scopes_unchanged"] is True and
        adoption28["provider_recompilations"] == 0 and
        adoption28["new_original_object_bytes"] == 1783392 and
        adoption28["binary_full_readback"] == m["baseline"]["native28_member_readback"],
        "Exact actual Native28 two-admission six-consumed mixed partition")
    require(adoption28["source_dispositions"] == ${j(a.source_dispositions)} and
        adoption28["consumed"] == [row for row in adoption28["source_dispositions"] if row["consumed"] is True] and
        adoption28["rejected_sources"] == adoption28["source_dispositions"][1:5] and
        adoption28["uninvoked"] == [] and
        all(row["admitted"] is False for row in adoption28["rejected_sources"]) and
        [row["index"] for row in adoption28["source_and_type_admissions"]] == [0,5],
        "Two exact source and full-type admissions; four rejected identities consumed; no uninvoked sources")
    expected_scopes28 = ${j(scopes)}
    scope_fields28 = ${j(fields)}
    require([{k: row[k] for k in scope_fields28} for row in adoption28["source_and_type_admissions"]] == expected_scopes28 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption28["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption28["source_and_type_admissions"]),
        "Exact module/source/driver/API/peer/import/object/type/audit and whole original receipt provenance")
    require(adoption28["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption28["actual_observer_invocations"] == 1 and adoption28["complete_results"] == 1 and
        adoption28["original_job_log_requests"] == 1 and
        adoption28["prior_native24_observer_execution"] == adoption24["observer_execution"] and
        adoption28["prior_native24_ratification"] == m["baseline"]["native24_ratification"] and
        adoption28["prior_native24_data_adopter_history"] == ${j(a.prior_native24_data_adopter_history)} and
        adoption28["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption28["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption28["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption28["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"] and
        adoption28["prior_native24_publication_history"] == ${j(a.prior_native24_publication_history)},
        "One current observer; exact prior two completed data evaluations and one distinct result")
    require(adoption28["prior_native27_observer_execution"] == adoption27["observer_execution"] and
        adoption28["prior_native27_ratification"] == m["baseline"]["native27_ratification"] and
        adoption28["prior_native27_data_adopter_history"] == ${j(a.prior_native27_data_adopter_history)} and
        adoption28["prior_native27_data_adopter_history"]["receipt"] == m["baseline"]["native27_adopter_actual_receipt"] and
        adoption28["prior_native27_publication_history"] == ${j(a.prior_native27_publication_history)} and
        adoption28["prior_native24_data_adopter_history"] == adoption27["prior_native24_data_adopter_history"] and
        adoption28["prior_native25_zero_entry_history"] == adoption27["prior_native25_zero_entry_history"],
        "Exact immediate Native27 history and literal older reset/zero-entry histories")
    for old_history_key, old_history_value in adoption27.items():
        if old_history_key.startswith("prior_native"):
            require(adoption28[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    for prior_n in (23,22,21,20,19,18,17,16):
        require(adoption28["prior_native"+str(prior_n)+"_observer_execution"] ==
                adoption24["prior_native"+str(prior_n)+"_observer_execution"] and
            adoption28["prior_native"+str(prior_n)+"_ratification"] ==
                m["baseline"]["native"+str(prior_n)+"_ratification"],
            "Literal historical observer execution and original ratification "+str(prior_n))
    require(adoption28["prior_native23_publication_history"] == adoption24["prior_native23_publication_history"] and
        adoption28["prior_native16_observer_error_history"] == adoption24["prior_native16_observer_error_history"],
        "Historical publisher2/native1 and observer2/complete1 remain separate")
    zero_history28 = adoption28["prior_native25_zero_entry_history"]
    require(zero_history28 == ${j(a.prior_native25_zero_entry_history)} and
        zero_history28["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history28["counts"] == zero25["counts"] and
        zero_history28["execution"] == zero25["execution"] and
        zero_history28["source_dispositions"] == zero25["source_dispositions"] and
        zero_history28["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history28["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Separate immutable Native25 zero-source-entry history without a Native25 adoption")
    current28 = json.loads(get_blob(m["baseline"]["current1099"]))
    ids28 = sorted(set(current27["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption28["consumed"]]))
    require(current28["schema"] == "P196_CURRENT_ORIGINAL1099_CONSUMPTION_V1" and
        current28["status"] == "ROOT_ADOPTED_CURRENT_EXACT1099" and
        current28["prior_context"] == m["baseline"]["current1093"] and current28["prior_count"] == 1093 and
        current28["native28_adoption"] == m["baseline"]["native28_adoption"] and
        current28["native28_observation"] == adoption28["observer_result"] and
        current28["native28_inventory"] == adoption28["inventory"] and
        current28["entered_native28"] == adoption28["consumed"] and
        current28["entered_native28_count"] == 6 and
        current28["native28_uninvoked"] == adoption28["uninvoked"] and
        current28["native28_unresolved"] == current28["native28_no_source_entry"] == [] and
        current28["count"] == CURRENT_CONSUMED_COUNT and
        current28["excluded_source_ids"] == ids28 and len(set(ids28)) == CURRENT_CONSUMED_COUNT,
        "Exact sorted current1099 union of the six actually entered source identities")
    providers29 = json.loads(get_blob(m["baseline"]["actual173"]))
    require(providers29["schema"] == "P196_ACTUAL173_QUALIFIED_PROVIDER_TABLE_V1" and
        providers29["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE28_PARTITION_ADOPTED" and
        providers29["retained_actual171"] == m["baseline"]["actual171"] and
        providers29["adoption"] == m["baseline"]["native28_adoption"] and
        providers29["current1099"] == m["baseline"]["current1099"] and
        providers29["providers"][:171] == providers28["providers"] and
        providers29["providers"][171:] == adoption28["source_and_type_admissions"] and
        len(providers29["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        providers29["counts"] == ${j(d.actual173.data.counts)} and
        sum(row["object"]["bytes"] for row in providers29["providers"]) == EXPECTED_COUNTS["copied_object_bytes"] and
        providers29["binary_full_readback"] ==
            {"prior171":providers28["binary_full_readback"],"native28":adoption28["binary_full_readback"]},
        "First171 complete scopes literal plus two exact source/type-qualified object rows")
    ratification28 = json.loads(get_blob(m["baseline"]["native28_ratification"]))
    require(ratification28["schema"] == "P196_NATIVE28_ROOT_ACTUAL_RATIFICATION_V1" and
        ratification28["status"] == "ROOT_ADOPTED_EXACT_NATIVE28_SOURCE_AND_IMPORTED_TYPES" and
        ratification28["prior"] == {"providers":m["baseline"]["actual171"],"current":m["baseline"]["current1093"],
            "adoption":m["baseline"]["native27_adoption"],"ratification":m["baseline"]["native27_ratification"]} and
        ratification28["adoption"] == m["baseline"]["native28_adoption"] and
        ratification28["providers"] == m["baseline"]["actual173"] and ratification28["current"] == m["baseline"]["current1099"] and
        ratification28["origin"] == adoption28["origin"] and
        ratification28["observation"] == adoption28["observer_result"] and
        ratification28["observer_peer"] == adoption28["observer_peer"] and
        ratification28["member_readback"] == m["baseline"]["native28_member_readback"] and
        ratification28["original_evidence_checkpoint"]["commit"] == adoption28["physical_checkpoint"]["commit"] and
        ratification28["original_evidence_checkpoint_readback"] == m["baseline"]["native28_raw_evidence_checkpoint_readback"] and
        ratification28["counts"] == ${j(r.counts)} and
        ratification28["admitted"] == adoption28["source_and_type_admissions"] and
        ratification28["rejected_sources"] == adoption28["rejected_sources"] and
        ratification28["uninvoked_sources"] == adoption28["uninvoked"] and
        ratification28["execution"] == ${j(r.execution)} and
        ratification28["prior_native24_data_adopter_history"] == adoption28["prior_native24_data_adopter_history"] and
        ratification28["prior_native25_zero_entry_history"] == zero_history28,
        "Root actual173 ratification retains exact current counts and distinct prior histories")
    adopter_receipt28 = json.loads(get_blob(m["baseline"]["native28_adopter_actual_receipt"]))
    observer_receipt28 = json.loads(get_blob(m["baseline"]["native28_observer_actual_receipt"]))
    require(adopter_receipt28 == ${j(d.native28_adopter_receipt.data)} and
        observer_receipt28 == ${j(d.native28_observer_receipt.data)} and
        ratification28["adopter_actual_receipt"] == m["baseline"]["native28_adopter_actual_receipt"] and
        ratification28["observer_actual_receipt"] == m["baseline"]["native28_observer_actual_receipt"] and
        ratification28["adopter_peer"] == adopter_receipt28["peer"] and
        adopter_receipt28["documents"] == {"adoption":m["baseline"]["native28_adoption"],
            "current":m["baseline"]["current1099"],"providers":m["baseline"]["actual173"]} and
        observer_receipt28["source"] == adoption28["observer"] and
        observer_receipt28["plan"] == adoption28["observer_plan"] and
        observer_receipt28["source_peer"] == adoption28["observer_peer"] and
        observer_receipt28["input"] == adoption28["observer_input"] and
        observer_receipt28["result"] == adoption28["observer_result"] and
        observer_receipt28["whole_member_readback"] == adoption28["binary_full_readback"] and
        observer_receipt28["custody"] == adoption28["custody"] and
        observer_receipt28["physical_readback"] == m["baseline"]["native28_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one pure-data adopter receipt with complete byte custody")
    member_readback28 = json.loads(get_blob(m["baseline"]["native28_member_readback"]))
    custody28 = json.loads(get_blob(m["baseline"]["native28_custody"]))
    require(member_readback28["schema"] == "P196_NATIVE28_WHOLE_MEMBER_READBACK_V1" and
        member_readback28["status"] == "ALL_ORIGINAL_MEMBERS_HASH_MATCHED" and
        member_readback28["file_count"] == len(member_readback28["members"]) == 64 and
        member_readback28["total_bytes"] == sum(x["pin"]["bytes"] for x in member_readback28["members"]) == 2348008 and
        member_readback28["utf8_members"] == 60 and member_readback28["binary_members"] == 4 and
        len({x["path"] for x in member_readback28["members"]}) == 64 and
        all(x["matched"] is True for x in member_readback28["members"]) and
        member_readback28["physical_checkpoint"] == ratification28["original_evidence_checkpoint"] and
        member_readback28["physical_readback"] == m["baseline"]["native28_raw_evidence_checkpoint_readback"] and
        custody28["whole_member_readback"] == m["baseline"]["native28_member_readback"] and
        custody28["physical_checkpoint"] == member_readback28["physical_checkpoint"] and
        custody28["physical_readback"] == member_readback28["physical_readback"] and
        custody28["original_job_log_requests"] == 1 and
        adoption28["custody"] == m["baseline"]["native28_custody"],
        "Exact Native28 members/pin/matched custody selectors and all64 complete original byte receipts")
    authority_readback28 = json.loads(get_blob(m["baseline"]["native28_adoption_checkpoint_readback"]))
    require(authority_readback28["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback28["status"] == "ALL_PATHS_MATCH" and
        authority_readback28["commit"] == m["baseline"]["native28_adoption_checkpoint"] and
        authority_readback28["mismatches"] == 0 and
        authority_readback28["paths"] == len(authority_readback28["checks"]) and
        all(x["matched"] is True for x in authority_readback28["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback28["checks"])
            for name in ("actual173","current1099","native28_adoption","native28_ratification","native28_adopter_actual_receipt")),
        "Whole physical CP731 publication of the exact adopted authority")
    require(current28["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1099"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1099 exclusion set")
    providers = providers29["providers"]
`;
}
