function buildNative28AuthorityBlock(d,H){
 const must=(v,m)=>{if(!v)throw Error(m)},j=v=>{const s=JSON.stringify(v);must(!s.includes('"""'),"Safe exact JSON literal");return 'json.loads(r"""'+s+'""")';};
 const a=d.native27_adoption.data,r=d.native27_ratification.data;
 const fields=["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"];
 const scopes=a.source_and_type_admissions.map(row=>Object.fromEntries(fields.map(k=>[k,row[k]])));
 return `    adoption27 = json.loads(get_blob(m["baseline"]["native27_adoption"]))
    require(adoption27["schema"] == "P196_FINITE196_NATIVE27_ROOT_ADOPTION_V1" and
        adoption27["status"] == "VERIFIED_COMPLETE_NATIVE27_PARTITION" and
        adoption27["origin"] == ${j(a.origin)} and
        adoption27["prior_actual168"] == m["baseline"]["actual168"] and
        adoption27["prior_adoption"] == m["baseline"]["native26_adoption"] and
        adoption27["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption27["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption27["findings"] == [] and adoption27["complete_batch"] is True and
        adoption27["comparisons"] == 756 and
        len(adoption27["source_and_type_admissions"]) == 3 and
        len(adoption27["consumed"]) == 4 and len(adoption27["rejected_sources"]) == 1 and
        len(adoption27["uninvoked"]) == 1 and
        adoption27["unresolved_sources"] == adoption27["no_source_entry"] == [] and
        adoption27["original_provider_count"] == 168 and
        adoption27["provider_count_after_admission"] == 171 and
        adoption27["prior_provider_scopes_unchanged"] is True and
        adoption27["provider_recompilations"] == 0 and
        adoption27["new_original_object_bytes"] == 1987464 and
        adoption27["binary_full_readback"] == m["baseline"]["native27_member_readback"],
        "Exact actual Native27 three-admission four-consumed mixed partition")
    require(adoption27["source_dispositions"] == ${j(a.source_dispositions)} and
        adoption27["consumed"] == [row for row in adoption27["source_dispositions"] if row["consumed"] is True] and
        adoption27["rejected_sources"] == adoption27["source_dispositions"][:1] and
        adoption27["uninvoked"] == adoption27["source_dispositions"][4:] and
        adoption27["uninvoked"][0]["consumed"] is False and
        adoption27["rejected_sources"][0]["admitted"] is False and
        [row["index"] for row in adoption27["source_and_type_admissions"]] == [1,2,3],
        "Three source and full-type admissions; rejected Seam consumed; blocked Predecessor uninvoked")
    expected_scopes27 = ${j(scopes)}
    scope_fields27 = ${j(fields)}
    require([{k: row[k] for k in scope_fields27} for row in adoption27["source_and_type_admissions"]] == expected_scopes27 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption27["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption27["source_and_type_admissions"]),
        "Exact module/source/driver/API/peer/import/object/type/audit and whole original receipt provenance")
    require(adoption27["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption27["actual_observer_invocations"] == 1 and adoption27["complete_results"] == 1 and
        adoption27["original_job_log_requests"] == 1 and
        adoption27["prior_native24_observer_execution"] == adoption24["observer_execution"] and
        adoption27["prior_native24_ratification"] == m["baseline"]["native24_ratification"] and
        adoption27["prior_native24_data_adopter_history"] == ${j(a.prior_native24_data_adopter_history)} and
        adoption27["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption27["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption27["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption27["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"] and
        adoption27["prior_native24_publication_history"] == ${j(a.prior_native24_publication_history)},
        "One current observer; exact prior two completed data evaluations and one distinct result")
    require(adoption27["prior_native26_observer_execution"] == adoption26["observer_execution"] and
        adoption27["prior_native26_ratification"] == m["baseline"]["native26_ratification"] and
        adoption27["prior_native26_data_adopter_history"] == ${j(a.prior_native26_data_adopter_history)} and
        adoption27["prior_native26_data_adopter_history"]["receipt"] == m["baseline"]["native26_adopter_actual_receipt"] and
        adoption27["prior_native26_publication_history"] == ${j(a.prior_native26_publication_history)} and
        adoption27["prior_native24_data_adopter_history"] == adoption26["prior_native24_data_adopter_history"] and
        adoption27["prior_native25_zero_entry_history"] == adoption26["prior_native25_zero_entry_history"],
        "Exact immediate Native26 history and literal older reset/zero-entry histories")
    for prior_n in (23,22,21,20,19,18,17,16):
        require(adoption27["prior_native"+str(prior_n)+"_observer_execution"] ==
                adoption24["prior_native"+str(prior_n)+"_observer_execution"] and
            adoption27["prior_native"+str(prior_n)+"_ratification"] ==
                m["baseline"]["native"+str(prior_n)+"_ratification"],
            "Literal historical observer execution and original ratification "+str(prior_n))
    require(adoption27["prior_native23_publication_history"] == adoption24["prior_native23_publication_history"] and
        adoption27["prior_native16_observer_error_history"] == adoption24["prior_native16_observer_error_history"],
        "Historical publisher2/native1 and observer2/complete1 remain separate")
    zero_history27 = adoption27["prior_native25_zero_entry_history"]
    require(zero_history27 == ${j(a.prior_native25_zero_entry_history)} and
        zero_history27["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history27["counts"] == zero25["counts"] and
        zero_history27["execution"] == zero25["execution"] and
        zero_history27["source_dispositions"] == zero25["source_dispositions"] and
        zero_history27["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history27["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Separate immutable Native25 zero-source-entry history without a Native25 adoption")
    current27 = json.loads(get_blob(m["baseline"]["current1093"]))
    ids27 = sorted(set(current26["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption27["consumed"]]))
    require(current27["schema"] == "P196_CURRENT_ORIGINAL1093_CONSUMPTION_V1" and
        current27["status"] == "ROOT_ADOPTED_CURRENT_EXACT1093" and
        current27["prior_context"] == m["baseline"]["current1089"] and current27["prior_count"] == 1089 and
        current27["native27_adoption"] == m["baseline"]["native27_adoption"] and
        current27["native27_observation"] == adoption27["observer_result"] and
        current27["native27_inventory"] == adoption27["inventory"] and
        current27["entered_native27"] == adoption27["consumed"] and
        current27["entered_native27_count"] == 4 and
        current27["native27_uninvoked"] == adoption27["uninvoked"] and
        current27["native27_unresolved"] == current27["native27_no_source_entry"] == [] and
        current27["count"] == CURRENT_CONSUMED_COUNT and
        current27["excluded_source_ids"] == ids27 and len(set(ids27)) == CURRENT_CONSUMED_COUNT,
        "Exact sorted current1093 union of the four actually entered source identities")
    providers28 = json.loads(get_blob(m["baseline"]["actual171"]))
    require(providers28["schema"] == "P196_ACTUAL171_QUALIFIED_PROVIDER_TABLE_V1" and
        providers28["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE27_PARTITION_ADOPTED" and
        providers28["retained_actual168"] == m["baseline"]["actual168"] and
        providers28["adoption"] == m["baseline"]["native27_adoption"] and
        providers28["current1093"] == m["baseline"]["current1093"] and
        providers28["providers"][:168] == providers27["providers"] and
        providers28["providers"][168:] == adoption27["source_and_type_admissions"] and
        len(providers28["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        providers28["counts"] == ${j(d.actual171.data.counts)} and
        sum(row["object"]["bytes"] for row in providers28["providers"]) == EXPECTED_COUNTS["copied_object_bytes"] and
        providers28["binary_full_readback"] ==
            {"prior168":providers27["binary_full_readback"],"native27":adoption27["binary_full_readback"]},
        "First168 complete scopes literal plus three exact source/type-qualified object rows")
    ratification27 = json.loads(get_blob(m["baseline"]["native27_ratification"]))
    require(ratification27["schema"] == "P196_FINITE196_NATIVE27_ROOT_RATIFICATION_V1" and
        ratification27["status"] == "ROOT_ADOPTED_ACTUAL_SOURCE_AND_COMPLETE_TYPE_RESULTS" and
        ratification27["prior"] == {"providers":m["baseline"]["actual168"],"current":m["baseline"]["current1089"],
            "adoption":m["baseline"]["native26_adoption"],"ratification":m["baseline"]["native26_ratification"]} and
        ratification27["adoption"] == m["baseline"]["native27_adoption"] and
        ratification27["providers"] == m["baseline"]["actual171"] and ratification27["current"] == m["baseline"]["current1093"] and
        ratification27["origin"] == adoption27["origin"] and
        ratification27["observation"] == adoption27["observer_result"] and
        ratification27["observer_peer"] == adoption27["observer_peer"] and
        ratification27["member_readback"] == m["baseline"]["native27_member_readback"] and
        ratification27["original_evidence_checkpoint"] == adoption27["physical_checkpoint"]["commit"] and
        ratification27["original_evidence_checkpoint_readback"] == m["baseline"]["native27_raw_evidence_checkpoint_readback"] and
        ratification27["counts"] == ${j(r.counts)} and
        ratification27["admitted"] == [{k: row[k] for k in ("module","source","object","public_types","printed_axioms")}
            for row in adoption27["source_and_type_admissions"]] and
        ratification27["rejected_sources"] == adoption27["rejected_sources"] and
        ratification27["uninvoked_sources"] == adoption27["uninvoked"] and
        ratification27["execution"] == ${j(r.execution)} and
        ratification27["prior_native24_data_adopter_history"] == adoption27["prior_native24_data_adopter_history"] and
        ratification27["prior_native25_zero_entry_history"] == zero_history27,
        "Root actual171 ratification retains exact current counts and distinct prior histories")
    adopter_receipt27 = json.loads(get_blob(m["baseline"]["native27_adopter_actual_receipt"]))
    observer_receipt27 = json.loads(get_blob(m["baseline"]["native27_observer_actual_receipt"]))
    require(adopter_receipt27 == ${j(d.native27_adopter_receipt.data)} and
        observer_receipt27 == ${j(d.native27_observer_receipt.data)} and
        ratification27["adopter_actual_receipt"] == m["baseline"]["native27_adopter_actual_receipt"] and
        ratification27["observer_actual_receipt"] == m["baseline"]["native27_observer_actual_receipt"] and
        ratification27["adopter_peer"] == adopter_receipt27["peer"] and
        adopter_receipt27["output_documents"] == {"adoption":m["baseline"]["native27_adoption"],
            "current":m["baseline"]["current1093"],"providers":m["baseline"]["actual171"]} and
        observer_receipt27["observer"] == adoption27["observer"] and
        observer_receipt27["plan"] == adoption27["observer_plan"] and
        observer_receipt27["peer"] == adoption27["observer_peer"] and
        observer_receipt27["input"] == adoption27["observer_input"] and
        observer_receipt27["result"] == adoption27["observer_result"] and
        observer_receipt27["current_member_readback"] == adoption27["binary_full_readback"] and
        observer_receipt27["custody"] == adoption27["custody"] and
        observer_receipt27["physical_checkpoint"]["commit"] == adoption27["physical_checkpoint"]["commit"] and
        observer_receipt27["physical_readback"] == m["baseline"]["native27_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one pure-data adopter receipt with complete byte custody")
    authority_readback27 = json.loads(get_blob(m["baseline"]["native27_adoption_checkpoint_readback"]))
    require(authority_readback27["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback27["status"] == "ALL_PATHS_MATCH" and
        authority_readback27["commit"] == m["baseline"]["native27_adoption_checkpoint"] and
        authority_readback27["mismatches"] == 0 and
        authority_readback27["paths"] == len(authority_readback27["checks"]) and
        all(x["matched"] is True for x in authority_readback27["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback27["checks"])
            for name in ("actual171","current1093","native27_adoption","native27_ratification","native27_adopter_actual_receipt")),
        "Whole physical CP727 publication of the exact adopted authority")
    require(current27["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1093"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1093 exclusion set")
    providers = providers28["providers"]
`;
}
