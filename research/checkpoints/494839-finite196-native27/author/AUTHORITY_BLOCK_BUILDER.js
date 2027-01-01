function buildNative27AuthorityBlock(d,H){
 const must=(v,m)=>{if(!v)throw Error(m)},j=v=>{const s=JSON.stringify(v);must(!s.includes('"""'),"Safe exact JSON literal");return 'json.loads(r"""'+s+'""")';};
 const a=d.native26_adoption.data,r=d.native26_ratification.data;
 const fields=["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"];
 const scopes=a.source_and_type_admissions.map(row=>Object.fromEntries(fields.map(k=>[k,row[k]])));
 return `    adoption26 = json.loads(get_blob(m["baseline"]["native26_adoption"]))
    require(adoption26["schema"] == "P196_FINITE196_NATIVE26_ROOT_ADOPTION_V1" and
        adoption26["status"] == "VERIFIED_COMPLETE_NATIVE26_PARTITION" and
        adoption26["origin"] == ${j(a.origin)} and
        adoption26["prior_actual164"] == m["baseline"]["actual164"] and
        adoption26["prior_adoption"] == m["baseline"]["native24_adoption"] and
        adoption26["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption26["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption26["findings"] == [] and adoption26["complete_batch"] is True and
        adoption26["comparisons"] == 915 and
        len(adoption26["source_and_type_admissions"]) == 4 and
        len(adoption26["consumed"]) == 5 and len(adoption26["rejected_sources"]) == 1 and
        adoption26["uninvoked"] == adoption26["unresolved_sources"] == adoption26["no_source_entry"] == [] and
        adoption26["original_provider_count"] == 164 and
        adoption26["provider_count_after_admission"] == 168 and
        adoption26["prior_provider_scopes_unchanged"] is True and
        adoption26["provider_recompilations"] == 0 and
        adoption26["new_original_object_bytes"] == 1825592 and
        adoption26["binary_full_readback"] == m["baseline"]["native26_member_readback"],
        "Exact actual Native26 four-admission five-consumed mixed partition")
    require(adoption26["source_dispositions"] == ${j(a.source_dispositions)} and
        adoption26["consumed"] == adoption26["source_dispositions"] and
        adoption26["rejected_sources"] == adoption26["source_dispositions"][4:] and
        adoption26["rejected_sources"][0]["admitted"] is False and
        [row["index"] for row in adoption26["source_and_type_admissions"]] == [0,1,2,3],
        "Four source and full-type admissions; rejected old Signs consumed; explicit empty uninvoked")
    expected_scopes26 = ${j(scopes)}
    scope_fields26 = ${j(fields)}
    require([{k: row[k] for k in scope_fields26} for row in adoption26["source_and_type_admissions"]] == expected_scopes26 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption26["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption26["source_and_type_admissions"]),
        "Exact module/source/driver/API/peer/import/object/type/audit and whole original receipt provenance")
    require(adoption26["observer_execution"] ==
            {"actual_observer_invocations":1,"complete_results":1,"original_job_log_requests":1} and
        adoption26["actual_observer_invocations"] == 1 and adoption26["complete_results"] == 1 and
        adoption26["original_job_log_requests"] == 1 and
        adoption26["prior_native24_observer_execution"] == adoption24["observer_execution"] and
        adoption26["prior_native24_ratification"] == m["baseline"]["native24_ratification"] and
        adoption26["prior_native24_data_adopter_history"] == ${j(a.prior_native24_data_adopter_history)} and
        adoption26["prior_native24_data_adopter_history"]["execution"] == ratification24["execution"] and
        adoption26["prior_native24_data_adopter_history"]["receipt"] == m["baseline"]["native24_adopter_actual_receipt"] and
        adoption26["prior_native24_data_adopter_history"]["resolved_history"] == m["baseline"]["native24_adopter_resolved_history"] and
        adoption26["prior_native24_data_adopter_history"]["initial_uncertainty"] == m["baseline"]["native24_adopter_initial_uncertainty"] and
        adoption26["prior_native24_publication_history"] == ${j(a.prior_native24_publication_history)},
        "One current observer; exact prior two completed data evaluations and one distinct result")
    for prior_n in (23,22,21,20,19,18,17,16):
        require(adoption26["prior_native"+str(prior_n)+"_observer_execution"] ==
                adoption24["prior_native"+str(prior_n)+"_observer_execution"] and
            adoption26["prior_native"+str(prior_n)+"_ratification"] ==
                m["baseline"]["native"+str(prior_n)+"_ratification"],
            "Literal historical observer execution and original ratification "+str(prior_n))
    require(adoption26["prior_native23_publication_history"] == adoption24["prior_native23_publication_history"] and
        adoption26["prior_native16_observer_error_history"] == adoption24["prior_native16_observer_error_history"],
        "Historical publisher2/native1 and observer2/complete1 remain separate")
    zero_history26 = adoption26["prior_native25_zero_entry_history"]
    require(zero_history26 == ${j(a.prior_native25_zero_entry_history)} and
        zero_history26["closure"] == m["baseline"]["native25_zero_entry_closure"] and
        zero_history26["counts"] == zero25["counts"] and
        zero_history26["execution"] == zero25["execution"] and
        zero_history26["source_dispositions"] == zero25["source_dispositions"] and
        zero_history26["unchanged_authority"] == zero25["unchanged_authority"] and
        zero_history26["new_adoption_created"] is False and zero25["execution"]["actual_adopter_invocations"] == 0,
        "Separate immutable Native25 zero-source-entry history without a Native25 adoption")
    current26 = json.loads(get_blob(m["baseline"]["current1089"]))
    ids26 = sorted(set(current24["excluded_source_ids"] +
        [x["source"]["git_blob"] for x in adoption26["consumed"]]))
    require(current26["schema"] == "P196_CURRENT_ORIGINAL1089_CONSUMPTION_V1" and
        current26["status"] == "ROOT_ADOPTED_CURRENT_EXACT1089" and
        current26["prior_context"] == m["baseline"]["current1084"] and current26["prior_count"] == 1084 and
        current26["native26_adoption"] == m["baseline"]["native26_adoption"] and
        current26["native26_observation"] == adoption26["observer_result"] and
        current26["native26_inventory"] == adoption26["inventory"] and
        current26["entered_native26"] == adoption26["consumed"] and
        current26["entered_native26_count"] == 5 and
        current26["native26_uninvoked"] == current26["native26_unresolved"] == current26["native26_no_source_entry"] == [] and
        current26["count"] == CURRENT_CONSUMED_COUNT and
        current26["excluded_source_ids"] == ids26 and len(set(ids26)) == CURRENT_CONSUMED_COUNT,
        "Exact sorted current1089 union of the five actually entered source identities")
    providers27 = json.loads(get_blob(m["baseline"]["actual168"]))
    require(providers27["schema"] == "P196_ACTUAL168_QUALIFIED_PROVIDER_TABLE_V1" and
        providers27["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE26_PARTITION_ADOPTED" and
        providers27["retained_actual164"] == m["baseline"]["actual164"] and
        providers27["adoption"] == m["baseline"]["native26_adoption"] and
        providers27["current1089"] == m["baseline"]["current1089"] and
        providers27["providers"][:164] == providers25["providers"] and
        providers27["providers"][164:] == adoption26["source_and_type_admissions"] and
        len(providers27["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        providers27["counts"] == ${j(d.actual168.data.counts)} and
        sum(row["object"]["bytes"] for row in providers27["providers"]) == EXPECTED_COUNTS["copied_object_bytes"] and
        providers27["binary_full_readback"] ==
            {"prior164":providers25["binary_full_readback"],"native26":adoption26["binary_full_readback"]},
        "First164 complete scopes literal plus four exact source/type-qualified object rows")
    ratification26 = json.loads(get_blob(m["baseline"]["native26_ratification"]))
    require(ratification26["schema"] == "P196_FINITE196_NATIVE26_ROOT_RATIFICATION_V1" and
        ratification26["status"] == "ROOT_ADOPTED_ACTUAL_SOURCE_AND_COMPLETE_TYPE_RESULTS" and
        ratification26["prior"] == {"providers":m["baseline"]["actual164"],"current":m["baseline"]["current1084"],
            "adoption":m["baseline"]["native24_adoption"],"ratification":m["baseline"]["native24_ratification"]} and
        ratification26["adoption"] == m["baseline"]["native26_adoption"] and
        ratification26["providers"] == m["baseline"]["actual168"] and ratification26["current"] == m["baseline"]["current1089"] and
        ratification26["origin"] == adoption26["origin"] and
        ratification26["observation"] == adoption26["observer_result"] and
        ratification26["observer_peer"] == adoption26["observer_peer"] and
        ratification26["member_readback"] == m["baseline"]["native26_member_readback"] and
        ratification26["original_evidence_checkpoint"] == adoption26["physical_checkpoint"]["commit"] and
        ratification26["original_evidence_checkpoint_readback"] == m["baseline"]["native26_raw_evidence_checkpoint_readback"] and
        ratification26["counts"] == ${j(r.counts)} and
        ratification26["admitted"] == [{k: row[k] for k in ("module","source","object","public_types","printed_axioms")}
            for row in adoption26["source_and_type_admissions"]] and
        ratification26["rejected_sources"] == adoption26["rejected_sources"] and
        ratification26["uninvoked_sources"] == adoption26["uninvoked"] and
        ratification26["execution"] == ${j(r.execution)} and
        ratification26["prior_native24_data_adopter_history"] == adoption26["prior_native24_data_adopter_history"] and
        ratification26["prior_native25_zero_entry_history"] == zero_history26,
        "Root actual168 ratification retains exact current counts and distinct prior histories")
    adopter_receipt26 = json.loads(get_blob(m["baseline"]["native26_adopter_actual_receipt"]))
    observer_receipt26 = json.loads(get_blob(m["baseline"]["native26_observer_actual_receipt"]))
    require(adopter_receipt26 == ${j(d.native26_adopter_receipt.data)} and
        observer_receipt26 == ${j(d.native26_observer_receipt.data)} and
        ratification26["adopter_actual_receipt"] == m["baseline"]["native26_adopter_actual_receipt"] and
        ratification26["observer_actual_receipt"] == m["baseline"]["native26_observer_actual_receipt"] and
        ratification26["adopter_peer"] == adopter_receipt26["peer"] and
        adopter_receipt26["documents"] == {"adoption":m["baseline"]["native26_adoption"],
            "current":m["baseline"]["current1089"],"providers":m["baseline"]["actual168"]} and
        observer_receipt26["observer"] == adoption26["observer"] and
        observer_receipt26["plan"] == adoption26["observer_plan"] and
        observer_receipt26["peer"] == adoption26["observer_peer"] and
        observer_receipt26["input"] == adoption26["observer_input"] and
        observer_receipt26["result"] == adoption26["observer_result"] and
        observer_receipt26["current_member_readback"] == adoption26["binary_full_readback"] and
        observer_receipt26["custody"] == adoption26["custody"] and
        observer_receipt26["physical_checkpoint"]["commit"] == adoption26["physical_checkpoint"]["commit"] and
        observer_receipt26["physical_readback"] == m["baseline"]["native26_raw_evidence_checkpoint_readback"],
        "Exact current one observer and one pure-data adopter receipt with complete byte custody")
    authority_readback26 = json.loads(get_blob(m["baseline"]["native26_adoption_checkpoint_readback"]))
    require(authority_readback26["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback26["status"] == "ALL_PATHS_MATCH" and
        authority_readback26["commit"] == m["baseline"]["native26_adoption_checkpoint"] and
        authority_readback26["mismatches"] == 0 and
        authority_readback26["paths"] == len(authority_readback26["checks"]) and
        all(x["matched"] is True for x in authority_readback26["checks"]) and
        all(any(x["sha"] == m["baseline"][name]["git_blob"] and x["matched"] is True
                for x in authority_readback26["checks"])
            for name in ("actual168","current1089","native26_adoption","native26_ratification","native26_adopter_actual_receipt")),
        "Whole physical CP724 publication of the exact adopted authority")
    require(current26["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1089"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1089 exclusion set")
    providers = providers27["providers"]
`;
}
