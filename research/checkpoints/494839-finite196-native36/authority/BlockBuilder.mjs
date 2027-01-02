function buildNative35AuthorityBlock(d,H){
 const v=validateNative34Authority(d,H);if(v.findings.length)throw Error("Actual34 authority not closed");
 const a=d.native34_adoption.data,r=d.native34_ratification.data,ob=d.prior_observation.data,cu=d.prior_custody.data;
 const j=x=>{const s=JSON.stringify(x);if(s.includes('"""'))throw Error("Unsafe JSON text");if(typeof x==="string")return "json.loads("+JSON.stringify(s)+")";return 'json.loads(r"""'+s+'""")';};
 const fields=["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"];
 const paths={actual195:"research/checkpoints/494839-finite196-native34/adopted/PROVIDERS195.json",current1130:"research/checkpoints/494839-finite196-native34/adopted/CURRENT1130.json",native34_adoption:"research/checkpoints/494839-finite196-native34/adopted/ADOPTION.json",native34_ratification:"research/checkpoints/494839-finite196-native34/adopted/RATIFICATION.json",native34_adopter_actual_receipt:"research/checkpoints/494839-finite196-native34/adopter/actual/RECEIPT.json"};
 return `    adoption34 = json.loads(get_blob(m["baseline"]["native34_adoption"]))
    require(adoption34["schema"] == "P196_FINITE196_NATIVE34_ROOT_ADOPTION_V1" and
        adoption34["status"] == "VERIFIED_COMPLETE_NATIVE34_PARTITION" and
        adoption34["origin"] == ${j(a.origin)} and
        adoption34["prior_actual192"] == m["baseline"]["actual192"] and
        adoption34["prior_adoption"] == m["baseline"]["native32_adoption"] and
        adoption34["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption34["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption34["findings"] == [] and adoption34["complete_batch"] is True and
        adoption34["comparisons"] == 826 and
        len(adoption34["source_and_type_admissions"]) == 3 and
        len(adoption34["consumed"]) == 5 and len(adoption34["rejected_sources"]) == 2 and
        adoption34["uninvoked"] == adoption34["unresolved_sources"] == adoption34["no_source_entry"] == [] and
        adoption34["original_provider_count"] == 192 and adoption34["provider_count_after_admission"] == 195 and
        adoption34["prior_provider_scopes_unchanged"] is True and adoption34["provider_recompilations"] == 0 and
        adoption34["new_original_object_bytes"] == 2124296 and
        adoption34["binary_full_readback"] == m["baseline"]["native34_member_readback"],
        "Exact actual Native34 three-admission five-consumed mixed partition")
    require(adoption34["source_dispositions"] == ${j(a.source_dispositions)} and
        adoption34["consumed"] == [row for row in adoption34["source_dispositions"] if row["consumed"] is True] and
        adoption34["rejected_sources"] == [adoption34["source_dispositions"][i] for i in [3,4]] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption34["rejected_sources"]) and
        [row["index"] for row in adoption34["source_and_type_admissions"]] == [0,1,2] and
        all(row["module"] == prior_manifest34["build_order"][i]["module"] and
            row["source"] == prior_manifest34["build_order"][i]["source"]
            for i,row in enumerate(adoption34["source_dispositions"])),
        "Complete original five-source partition; exact three passes and two consumed rejects")
    scope_fields34 = ${j(fields)}
    expected_scopes34 = ${j(v.scope_projection)}
    require([{k: row[k] for k in scope_fields34} for row in adoption34["source_and_type_admissions"]] == expected_scopes34 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption34["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption34["source_and_type_admissions"]) and
        sum(row["public_types"] for row in adoption34["source_and_type_admissions"]) == 7 and
        sum(len(row["ordered_type_audits"]) for row in adoption34["source_and_type_admissions"]) == 7 and
        sum(row["object"]["bytes"] for row in adoption34["source_and_type_admissions"]) == 2124296,
        "Exact complete source/type/API/peer/import/object/ordered-axiom scope")
    for admitted34 in adoption34["source_and_type_admissions"]:
        target34 = prior_manifest34["build_order"][admitted34["index"]]
        require(admitted34["module"] == target34["module"] and admitted34["source"] == target34["source"] and
            admitted34["driver"] == target34["public_type_audit"]["source"] and
            admitted34["source_API"] == target34["api"] and admitted34["source_peer"] == target34["peer"] and
            admitted34["imports"] == target34["imports"] and
            admitted34["public_types"] == target34["public_type_audit"]["public_type_count"] and
            admitted34["ordered_source_audits"] == target34["audits"],
            "Admitted source/type scopes match the complete original Native34 frozen manifest")
    require(adoption34["observer_execution"] == ${j(a.observer_execution)} and
        adoption34["actual_observer_invocations"] == adoption34["complete_results"] ==
            adoption34["valid_results"] == adoption34["original_job_log_requests"] == 1 and
        adoption34["prior_native32_observer_execution"] == adoption32["observer_execution"] and
        adoption34["prior_native32_ratification"] == m["baseline"]["native32_ratification"] and
        adoption34["prior_native32_data_adopter_history"] == ${j(a.prior_native32_data_adopter_history)} and
        adoption34["prior_native32_publication_history"] == ${j(a.prior_native32_publication_history)} and
        adoption34["prior_native32_observer_history"] == ${j(a.prior_native32_observer_history)},
        "One current observation and log; complete earlier Native32 two-complete one-valid history")
    for old_history_key, old_history_value in adoption32.items():
        if old_history_key.startswith("prior_native"):
            require(adoption34[old_history_key] == old_history_value,
                "Complete literal earlier adoption history " + old_history_key)
    require(adoption34["prior_native33_zero_entry_history"] ==
        {"closure":m["baseline"]["native33_zero_entry_closure"],"history":zero33} and
        zero33["new_adoption_created"] is False,
        "Native33 remains a separate zero-entry history without an invented adoption")
    current34 = json.loads(get_blob(m["baseline"]["current1130"]))
    ids34 = sorted(set(current32["excluded_source_ids"] +
        [row["source"]["git_blob"] for row in adoption34["consumed"]]))
    require(current34["schema"] == "P196_CURRENT_ORIGINAL1130_CONSUMPTION_V1" and
        current34["status"] == "ROOT_ADOPTED_CURRENT_EXACT1130" and
        current34["prior_context"] == m["baseline"]["current1125"] and current34["prior_count"] == 1125 and
        current34["native34_adoption"] == m["baseline"]["native34_adoption"] and
        current34["native34_observation"] == adoption34["observer_result"] and
        current34["count"] == CURRENT_CONSUMED_COUNT and current34["count"] == 1130 and
        current34["excluded_source_ids"] == ids34 and len(set(ids34)) == CURRENT_CONSUMED_COUNT and
        current34["entered_native34"] == adoption34["consumed"] and current34["entered_native34_count"] == 5 and
        current34["native34_uninvoked"] == current34["native34_unresolved"] == current34["native34_no_source_entry"] == [],
        "Exact previous1125 plus five genuinely consumed original source identities")
    providers35 = json.loads(get_blob(m["baseline"]["actual195"]))
    require(providers35["schema"] == "P196_ACTUAL195_QUALIFIED_PROVIDER_TABLE_V1" and
        providers35["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE34_PARTITION_ADOPTED" and
        providers35["retained_actual192"] == m["baseline"]["actual192"] and
        providers35["adoption"] == m["baseline"]["native34_adoption"] and
        providers35["current1130"] == m["baseline"]["current1130"] and
        providers35["providers"][:192] == providers33["providers"] and
        providers35["providers"][192:] == adoption34["source_and_type_admissions"] and
        len(providers35["providers"]) == EXPECTED_COUNTS["copied_providers"] and
        len(providers35["providers"]) == 195 and
        sum(row["object"]["bytes"] for row in providers35["providers"]) == EXPECTED_COUNTS["copied_object_bytes"] and
        providers35["counts"] == ${j(d.actual195.data.counts)} and
        providers35["binary_full_readback"] ==
            {"prior192":providers33["binary_full_readback"],"native34":adoption34["binary_full_readback"]},
        "First192 complete provider rows literal plus three exact source/type-qualified object rows")
    ratification34 = json.loads(get_blob(m["baseline"]["native34_ratification"]))
    require(ratification34["schema"] == "P196_NATIVE34_ROOT_RATIFICATION_V1" and
        ratification34["status"] == "ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS" and
        ratification34["prior_authority"] ==
            {"providers":m["baseline"]["actual192"],"current":m["baseline"]["current1125"],
             "adoption":m["baseline"]["native32_adoption"],"ratification":m["baseline"]["native32_ratification"]} and
        ratification34["actual_authority"] ==
            {"providers":m["baseline"]["actual195"],"current":m["baseline"]["current1130"],
             "adoption":m["baseline"]["native34_adoption"]} and
        ratification34["counts"] == ${j(r.counts)} and
        ratification34["execution"] == ${j(r.execution)} and
        ratification34["admitted"] == adoption34["source_and_type_admissions"] and
        ratification34["rejected"] == adoption34["rejected_sources"] and
        ratification34["historical_native33_zero_entry"] == m["baseline"]["native33_zero_entry_closure"] and
        ratification34["origin"] == ${j(r.origin)} and
        ratification34["actual_evidence"] == ${j(r.actual_evidence)} and
        ratification34["original196"] == ${j(r.original196)} and
        ratification34["unrestricted_all_N_DFA"] == ${j(r.unrestricted_all_N_DFA)} and
        ratification34["closed_routes"] == ${j(r.closed_routes)},
        "Exact current Root ratification with the actual execution-field schema and unchanged mathematical limits")
    adopter_receipt34 = json.loads(get_blob(m["baseline"]["native34_adopter_actual_receipt"]))
    adopter_entry34 = json.loads(get_blob(m["baseline"]["native34_adopter_entry"]))
    adopter_peer34 = json.loads(get_blob(m["baseline"]["native34_adopter_peer"]))
    require(adopter_receipt34 == ${j(d.native34_adopter_receipt.data)} and
        adopter_entry34 == ${j(d.native34_adopter_entry.data)} and
        adopter_receipt34["entry"] == m["baseline"]["native34_adopter_entry"] and
        adopter_receipt34["result"] == m["baseline"]["native34_adopter_result"] and
        adopter_receipt34["Root_peer"] == adopter_entry34["Root_peer"] == m["baseline"]["native34_adopter_peer"] and
        adopter_receipt34["actual_adopter_invocations"] == adopter_receipt34["completed_adopter_invocations"] == 1 and
        adopter_receipt34["documents"] ==
            {"adoption":m["baseline"]["native34_adoption"],"current":m["baseline"]["current1130"],
             "providers":m["baseline"]["actual195"]} and
        adopter_entry34["actual_observation"] == adoption34["observer_result"] and
        adopter_entry34["prior_providers"] == m["baseline"]["actual192"] and
        adopter_entry34["prior_current"] == m["baseline"]["current1125"] and
        adopter_peer34["status"] == "CLOSED_EXACT_ACTUAL_DATA_ADOPTER" and
        adopter_peer34["findings"] == [] and adopter_peer34["comparisons"] == 1567 and
        adopter_peer34["subject"]["source"] == adopter_entry34["source"] and
        adopter_peer34["subject"]["bindings"] == adopter_entry34["bindings"] and
        adopter_peer34["subject"]["input"] == adopter_entry34["input"] and
        ratification34["adopter"] == ${j(r.adopter)},
        "Exactly one actual completed data-only adopter with complete unchanged result-document pins")
    observer_receipt34 = json.loads(get_blob(m["baseline"]["native34_observer_actual_receipt"]))
    observer_entry34 = json.loads(get_blob(m["baseline"]["native34_observer_entry"]))
    observation34 = json.loads(get_blob(adoption34["observer_result"]))
    require(observer_receipt34 == ${j(d.prior_observer_receipt.data)} and
        observer_entry34 == ${j(d.prior_observer_entry.data)} and
        observer_receipt34["entry"] == m["baseline"]["native34_observer_entry"] and
        observer_receipt34["result"] == adoption34["observer_result"] and
        observer_receipt34["actual_observer_invocations"] ==
            observer_receipt34["completed_observer_invocations"] == observer_receipt34["valid_observations"] == 1 and
        observer_entry34["source"] == adoption34["observer"] == m["baseline"]["native34_observer"] and
        observer_entry34["plan"] == adoption34["observer_plan"] == m["baseline"]["native34_observer_plan"] and
        observer_entry34["input"] == adoption34["observer_input"] == m["baseline"]["native34_observer_input"] and
        observer_entry34["Root_peer"] == adoption34["observer_peer"] == m["baseline"]["native34_observer_peer"] and
        observer_entry34["whole_member_readback"] == m["baseline"]["native34_member_readback"] and
        ratification34["observer"] == ${j(r.observer)} and
        observation34["status"] == "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES" and
        observation34["comparisons"] == 826 and observation34["findings"] == [] and
        observation34["complete_batch"] is True and observation34["all_current_members_read"] is True and
        observation34["restored_providers"] == 192 and observation34["selected_sources"] == 5 and
        observation34["current_member_count"] == 64 and
        observation34["admitted_source_count"] == 3 and observation34["admitted_full_types"] == 7 and
        observation34["admitted_ordered_audits"] == 7 and
        observation34["source_dispositions"] == adoption34["source_dispositions"] and
        observation34["admitted_candidates"] == ${j(ob.admitted_candidates)},
        "Exact one completed valid current observation; genuine whole current-byte candidate partition")
    member_readback34 = json.loads(get_blob(m["baseline"]["native34_member_readback"]))
    custody34 = json.loads(get_blob(m["baseline"]["native34_custody"]))
    inventory34 = json.loads(get_blob(adoption34["inventory"]))
    raw_path_readback34 = json.loads(get_blob(m["baseline"]["native34_raw_evidence_checkpoint_readback"]))
    require(member_readback34["schema"] == "P196_NATIVE34_ORIGINAL_MEMBER_WHOLE_BYTE_READBACK_V1" and
        member_readback34["status"] == "ALL_ORIGINAL_MEMBERS_FULLY_READ_AND_HASH_MATCHED" and
        member_readback34["checkpoint_commit"] == m["baseline"]["native34_raw_evidence_checkpoint"] and
        member_readback34["inventory"] == adoption34["inventory"] and
        member_readback34["files"] == inventory34["file_count"] == 64 and
        member_readback34["unique_blob_reads"] == 56 and
        member_readback34["total_bytes"] == inventory34["total_bytes"] == 2739172 and
        member_readback34["findings"] == [] and len(member_readback34["checks"]) == 64 and
        all(row["whole_member_hash_verified"] is True for row in member_readback34["checks"]) and
        [{"path":row["path"],"pin":row["pin"]} for row in member_readback34["checks"]] == inventory34["files"] and
        len({row["pin"]["git_blob"] for row in member_readback34["checks"]}) == 56 and
        sum(row["pin"]["bytes"] for row in member_readback34["checks"]) == 2739172 and
        custody34 == ${j(cu)} and
        custody34["whole_member_readback"] == m["baseline"]["native34_member_readback"] and
        custody34["physical_checkpoint"] == m["baseline"]["native34_raw_evidence_checkpoint"] and
        adoption34["physical_checkpoint"] ==
            {"commit":m["baseline"]["native34_raw_evidence_checkpoint"],"raw_tree":inventory34["raw_tree"]} and
        adoption34["physical_readback"] == m["baseline"]["native34_member_readback"] and
        raw_path_readback34["status"] == "ALL_PATHS_MATCH" and raw_path_readback34["mismatches"] == 0 and
        raw_path_readback34["commit"] == m["baseline"]["native34_raw_evidence_checkpoint"] and
        all(row["matched"] is True for row in raw_path_readback34["checks"]),
        "All64 original current members whole-read and hash-matched; exact physical and custody schemas")
    raw_prefix34 = "research/checkpoints/494839-finite196-native34/original/"
    raw_paths34 = {row["path"][len(raw_prefix34):]:row["sha"] for row in raw_path_readback34["checks"]
        if row["path"].startswith(raw_prefix34)}
    require(raw_paths34 == {row["path"]:row["pin"]["git_blob"] for row in inventory34["files"]},
        "Exactly64 physically preserved original members, separate from evidence companions")
    member_pins34 = [row["pin"] for row in member_readback34["checks"]]
    for admitted34 in adoption34["source_and_type_admissions"]:
        require(all(pin in member_pins34 for pin in admitted34["evidence"].values()) and
            admitted34["object"] in member_pins34,
            "Every admitted original source/type receipt, output and object belongs to the full current inventory")
    original_log_receipt34 = json.loads(get_blob(m["baseline"]["native34_original_log_receipt"]))
    require(original_log_receipt34 == ${j(d.prior_log_receipt.data)} and
        original_log_receipt34["actual_requests"] == 1 and
        original_log_receipt34["log"] == ratification34["actual_evidence"]["original_log"],
        "Exactly one original job-log request; no inherited readback-route zero overrides it")
    publication_receipt34 = json.loads(get_blob(m["baseline"]["native34_publication_receipt"]))
    publication_entry34 = json.loads(get_blob(m["baseline"]["native34_publisher_entry"]))
    publication_result34 = json.loads(get_blob(m["baseline"]["native34_publisher_result"]))
    publication34 = adoption34["current_native34_publication_history"]
    require(publication_receipt34 == ${j(d.prior_publication_receipt.data)} and
        publication_entry34 == ${j(d.prior_publisher_entry.data)} and
        publication_result34 == ${j(d.prior_publisher_result.data)} and
        publication_receipt34["entry"] == m["baseline"]["native34_publisher_entry"] and
        publication_receipt34["result"] == m["baseline"]["native34_publisher_result"] and
        publication_receipt34["publisher_actual_invocations"] == 1 and
        publication34 == ${j(a.current_native34_publication_history)} and
        publication34["publisher_invocations"] == publication34["actual_native_activations"] == 1 and
        publication34["activation_receipt"] == m["baseline"]["native34_publication_receipt"] and
        publication34["publisher_entry"] == m["baseline"]["native34_publisher_entry"] and
        publication34["publication_result"]["record"] == m["baseline"]["native34_publisher_result"] and
        publication_result34["parent"] == adoption34["origin"]["stage"] and
        publication_result34["commit"] == adoption34["origin"]["head"] and
        publication_result34["activation"] == ratification34["origin"]["activation"] and
        publication_result34["checks"] == 6 and publication_result34["ref"]["success"] is True,
        "Exact one actual publisher/native activation with a separately pinned full result")
    authority_readback34 = json.loads(get_blob(m["baseline"]["native34_adoption_checkpoint_readback"]))
    require(authority_readback34["status"] == "ALL_PATHS_MATCH" and
        authority_readback34["commit"] == m["baseline"]["native34_adoption_checkpoint"] and
        authority_readback34["paths"] == 126 and authority_readback34["mismatches"] == 0 and
        all(row["matched"] is True for row in authority_readback34["checks"]),
        "Actual195 authority physically checkpointed with complete exact path readback")
    authority_paths34 = ${j(paths)}
    for authority_key34, authority_path34 in authority_paths34.items():
        require(any(row["path"] == authority_path34 and row["sha"] == m["baseline"][authority_key34]["git_blob"] and
            row["matched"] is True for row in authority_readback34["checks"]),
            "Exact physically preserved actual Native34 authority " + authority_key34)
    require(current34["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1130"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "The complete current1130 exclusion ledger drives fresh source intake")
    providers = providers35["providers"]
`;
}