function native38AuthorityA(d){
const D=k=>JSON.parse(d[k].raw),J=v=>"json.loads("+JSON.stringify(JSON.stringify(v))+")",a=D("adoption");
const fields=["index","module","source","driver","source_API","source_peer","imports","public_types","ordered_source_audits","ordered_type_audits","printed_axioms","object","object_member","type_object_member","scope","evidence","original_run"];
const scopes=a.source_and_type_admissions.map(r=>Object.fromEntries(fields.map(k=>[k,r[k]])));
return `    # Actual Native37 authority; previous zero-entry scopes use exact prior_manifest37.
    adoption37 = json.loads(get_blob(m["baseline"]["native37_adoption"]))
    observation37 = json.loads(get_blob(m["baseline"]["native37_observation"]))
    observer_entry37 = json.loads(get_blob(m["baseline"]["native37_observer_entry"]))
    observer_receipt37 = json.loads(get_blob(m["baseline"]["native37_observer_actual_receipt"]))
    observer_peer37 = json.loads(get_blob(m["baseline"]["native37_observer_peer"]))
    observer_plan37 = json.loads(get_blob(m["baseline"]["native37_observer_plan"]))
    require(prior_manifest37["schema"] == "P196_FINITE196_NATIVE37_MANIFEST_V1" and
        prior_manifest37["counts"] == ${J(D("prior_manifest").counts)} and
        prior_manifest37["current_consumption"] == {"authority":m["baseline"]["current1130"],"count":1130,"excluded_source_ids":current34["excluded_source_ids"]} and
        prior_manifest37["baseline"]["actual195"] == m["baseline"]["actual195"] and
        prior_manifest37["baseline"]["native34_adoption"] == m["baseline"]["native34_adoption"] and
        prior_manifest37["baseline"]["native34_ratification"] == m["baseline"]["native34_ratification"],
        "Exact original Native37 frozen nine-source manifest and actual195 authority")
    require(adoption37["schema"] == "P196_FINITE196_NATIVE37_ROOT_ADOPTION_V1" and
        adoption37["status"] == "VERIFIED_COMPLETE_NATIVE37_PARTITION" and
        adoption37["origin"] == ${J(a.origin)} and
        adoption37["prior_actual195"] == m["baseline"]["actual195"] and
        adoption37["prior_adoption"] == m["baseline"]["native34_adoption"] and
        adoption37["prior_held_base_safety_adoption"] == m["baseline"]["held_base_safety_adoption"] and
        adoption37["prior_native12_adoption"] == m["baseline"]["native12_adoption"] and
        adoption37["findings"] == [] and adoption37["complete_batch"] is True and adoption37["comparisons"] == 1018 and
        adoption37["original_provider_count"] == 195 and adoption37["provider_count_after_admission"] == 198 and
        adoption37["prior_provider_scopes_unchanged"] is True and adoption37["provider_recompilations"] == 0 and
        adoption37["new_original_object_bytes"] == 3859552 and
        adoption37["binary_full_readback"] == m["baseline"]["native37_member_readback"],
        "Exact actual Native37 three-admission seven-consumed complete mixed partition")
    require(adoption37["source_dispositions"] == ${J(a.source_dispositions)} and
        adoption37["consumed"] == [row for row in adoption37["source_dispositions"] if row["consumed"] is True] and
        adoption37["rejected_sources"] == [adoption37["source_dispositions"][i] for i in [0,3,4,5]] and
        adoption37["uninvoked"] == [adoption37["source_dispositions"][i] for i in [1,6]] and
        all(row["admitted"] is False and row["consumed"] is True for row in adoption37["rejected_sources"]) and
        all(row["status"] == "EXPLICIT_UNINVOKED" and row["consumed"] is False for row in adoption37["uninvoked"]) and
        adoption37["unresolved_sources"] == adoption37["no_source_entry"] == [] and
        [row["index"] for row in adoption37["source_and_type_admissions"]] == [2,7,8] and
        all(row["index"] == i and row["module"] == prior_manifest37["build_order"][i]["module"] and
            row["source"] == prior_manifest37["build_order"][i]["source"] for i,row in enumerate(adoption37["source_dispositions"])),
        "All nine original dispositions: seven consumed, four rejected, two explicitly uninvoked")
    scope_fields37 = ${J(fields)}
    expected_scopes37 = ${J(scopes)}
    require([{k: row[k] for k in scope_fields37} for row in adoption37["source_and_type_admissions"]] == expected_scopes37 and
        all(row["status"] == "ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and row["ordered_type_audits"] == row["ordered_source_audits"] and
            row["original_run"] == adoption37["origin"] and
            [x["declaration"] for x in row["printed_axioms"]] == row["ordered_source_audits"] and
            all(set(x["axioms"]).issubset({"propext","Classical.choice","Quot.sound"}) for x in row["printed_axioms"])
            for row in adoption37["source_and_type_admissions"]) and
        sum(row["public_types"] for row in adoption37["source_and_type_admissions"]) == 13 and
        sum(len(row["ordered_type_audits"]) for row in adoption37["source_and_type_admissions"]) == 13 and
        sum(row["object"]["bytes"] for row in adoption37["source_and_type_admissions"]) == 3859552,
        "Exact complete source/type/API/peer/import/object and ordered-axiom scope")
    require(observation37["schema"] == "P196_FINITE196_NATIVE37_OBSERVATION_V1" and
        observation37["status"] == "VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES" and
        observation37["findings"] == [] and observation37["comparisons"] == 1018 and observation37["complete_batch"] is True and
        observation37["restored_providers"] == 195 and observation37["selected_sources"] == 9 and
        observation37["admitted_source_count"] == 3 and observation37["admitted_full_types"] == observation37["admitted_ordered_audits"] == 13 and
        observation37["all_current_members_read"] is True and observation37["current_member_count"] == 80 and
        observation37["actual_native_or_provider_execution_by_observer"] == observation37["old_original_endpoint_requests"] == 0 and
        observation37["source_dispositions"] == adoption37["source_dispositions"] and
        observation37["plan"] == m["baseline"]["native37_observer_plan"] and
        observation37["run_id"] == adoption37["origin"]["run_id"] and observation37["job_id"] == adoption37["origin"]["job_id"] and
        observation37["head"] == adoption37["origin"]["head"] and len(observation37["admitted_candidates"]) == 3,
        "One valid complete current observation binds all eighty original members")
    for admitted37, candidate37 in zip(adoption37["source_and_type_admissions"], observation37["admitted_candidates"]):
        target37 = prior_manifest37["build_order"][admitted37["index"]]
        require(admitted37["index"] == candidate37["index"] and admitted37["module"] == target37["module"] == candidate37["module"] and
            admitted37["source"] == target37["source"] == candidate37["source"] and
            admitted37["driver"] == target37["public_type_audit"]["source"] == candidate37["driver"] and
            admitted37["source_API"] == target37["api"] and admitted37["source_peer"] == target37["peer"] and
            admitted37["imports"] == target37["imports"] and
            admitted37["public_types"] == target37["public_type_audit"]["public_type_count"] == candidate37["public_type_count"] and
            admitted37["ordered_source_audits"] == target37["audits"] == candidate37["ordered_audits"] and
            admitted37["printed_axioms"] == candidate37["printed_axioms"] and admitted37["object"] == candidate37["object"] and
            admitted37["object_member"] == candidate37["object_member"] and admitted37["type_object_member"] == candidate37["type_object_member"] and
            all(admitted37["evidence"][k] == candidate37[k] for k in ["source_receipt","qualified_receipt","type_receipt"]),
            "Actual admitted full-type and original object contracts match the complete frozen subject")
    require(adoption37["observer_execution"] == ${J(a.observer_execution)} and
        adoption37["actual_observer_invocations"] == adoption37["complete_results"] == adoption37["valid_results"] == adoption37["original_job_log_requests"] == 1 and
        adoption37["observer"] == m["baseline"]["native37_observer"] and adoption37["observer_result"] == m["baseline"]["native37_observation"] and
        adoption37["observer_plan"] == m["baseline"]["native37_observer_plan"] and adoption37["observer_input"] == m["baseline"]["native37_observer_input"] and
        adoption37["observer_peer"] == m["baseline"]["native37_observer_peer"] and
        adoption37["actual_observer_receipt"] == m["baseline"]["native37_observer_actual_receipt"],
        "Observer SOURCE and RESULT remain distinct; one valid completion and one original log")
    require(observer_entry37 == ${J(D("observer_entry"))} and observer_receipt37 == ${J(D("observer_receipt"))} and
        observer_peer37["status"] == "CLOSED_COMPACT_FINITE196_NATIVE37_OBSERVER" and observer_peer37["findings"] == [] and observer_peer37["comparisons"] == 191 and
        observer_entry37["subject"] == observer_peer37["subject"] and observer_entry37["subject"]["source"] == m["baseline"]["native37_observer"] and
        observer_entry37["origin"] == adoption37["origin"] and observer_receipt37["source"] == observer_entry37["subject"]["source"] and
        observer_receipt37["result"] == m["baseline"]["native37_observation"] and observer_receipt37["observer_invocations"] == 1 and
        observer_receipt37["actual_member_reads"] == 80 and observer_receipt37["source_type_provider_invocations"] == observer_receipt37["old_original_endpoint_requests"] == 0,
        "Compact actual observer entry and receipt selectors retain exact current evidence")
    require(observer_plan37["frozen"]["manifest"] == m["baseline"]["native37_original_manifest"] and
        observer_plan37["frozen"]["controller"] == m["baseline"]["native37_original_controller"] and
        observer_plan37["counts"] == prior_manifest37["counts"] and observer_plan37["targets"] == prior_manifest37["build_order"] and
        observer_plan37["expected_run"] == ${J(D("observer_plan").expected_run)} and
        observer_plan37["current_publication_history"] == adoption37["current_native37_publication_history"],
        "Exact observer plan binds original controls and origin")
    for old_history_key37, old_history_value37 in adoption34.items():
        if old_history_key37.startswith("prior_native"):
            require(adoption37[old_history_key37] == old_history_value37, "Literal retained earlier history " + old_history_key37)
    require(adoption37["prior_native34_observer_execution"] == adoption34["observer_execution"] and
        adoption37["prior_native34_ratification"] == m["baseline"]["native34_ratification"] and
        adoption37["prior_native34_closed_routes"] == ratification34["closed_routes"] and
        adoption37["prior_native34_data_adopter_history"] == ${J(a.prior_native34_data_adopter_history)} and
        adoption37["prior_native34_publication_history"] == ${J(a.prior_native34_publication_history)} and
        adoption37["prior_native35_zero_entry_history"] == {"closure":m["baseline"]["native35_zero_entry_closure"],"history":zero35,"new_adoption_created":False,"observer_invoked":False,"adopter_invoked":False} and
        adoption37["prior_native36_zero_entry_history"] == {"closure":m["baseline"]["native36_zero_entry_closure"],"history":zero36,"new_adoption_created":False,"observer_invoked":False,"adopter_invoked":False} and
        adoption37["global_status"] == adoption34["global_status"] and adoption37["closed_original_routes"] == adoption34["closed_original_routes"] and
        adoption37["additional_prior_closed_routes"] == adoption34["additional_prior_closed_routes"],
        "Actual34 and separate zero-entry35/36 retain every older authority and execution history")
`;
}

function native38AuthorityB(d){
const D=k=>JSON.parse(d[k].raw),J=v=>"json.loads("+JSON.stringify(JSON.stringify(v))+")",a=D("adoption"),r=D("ratification"),p=D("providers");
return `    current37 = json.loads(get_blob(m["baseline"]["current1137"]))
    ids37 = sorted(set(current34["excluded_source_ids"] + [row["source"]["git_blob"] for row in adoption37["consumed"]]))
    require(current37["schema"] == "P196_CURRENT_ORIGINAL1137_CONSUMPTION_V1" and
        current37["status"] == "ROOT_ADOPTED_CURRENT_EXACT1137" and current37["prior_context"] == m["baseline"]["current1130"] and
        current37["prior_count"] == 1130 and current37["native37_adoption"] == m["baseline"]["native37_adoption"] and
        current37["native37_observation"] == m["baseline"]["native37_observation"] and
        current37["native37_inventory"] == observation37["documents"]["inventory"] and
        current37["count"] == CURRENT_CONSUMED_COUNT == 1137 and current37["excluded_source_ids"] == ids37 and len(set(ids37)) == 1137 and
        current37["entered_native37"] == adoption37["consumed"] and current37["entered_native37_count"] == 7 and
        current37["native37_uninvoked"] == adoption37["uninvoked"] and current37["native37_unresolved"] == current37["native37_no_source_entry"] == [] and
        all(row["source"]["git_blob"] not in ids37 for row in adoption37["uninvoked"]),
        "Exact previous1130 plus seven consumed identities; two original uninvoked identities remain eligible")
    providers38 = json.loads(get_blob(m["baseline"]["actual198"]))
    require(providers38["schema"] == "P196_ACTUAL198_QUALIFIED_PROVIDER_TABLE_V1" and
        providers38["status"] == "ACTUAL_COMPLETE_FINITE196_NATIVE37_PARTITION_ADOPTED" and
        providers38["retained_actual195"] == m["baseline"]["actual195"] and providers38["adoption"] == m["baseline"]["native37_adoption"] and
        providers38["current1137"] == m["baseline"]["current1137"] and providers38["providers"][:195] == providers35["providers"] and
        providers38["providers"][195:] == adoption37["source_and_type_admissions"] and
        len(providers38["providers"]) == EXPECTED_COUNTS["copied_providers"] == 198 and
        sum(row["object"]["bytes"] for row in providers38["providers"]) == EXPECTED_COUNTS["copied_object_bytes"] == 109550152 and
        providers38["counts"] == ${J(p.counts)} and
        providers38["binary_full_readback"] == {"prior195":providers35["binary_full_readback"],"native37":adoption37["binary_full_readback"]},
        "First195 complete rows literal plus three qualified objects; exact prior195/native37 outer binary custody")
    ratification37 = json.loads(get_blob(m["baseline"]["native37_ratification"]))
    require(ratification37["schema"] == "P196_NATIVE37_ROOT_RATIFICATION_V1" and
        ratification37["status"] == "ROOT_RATIFIED_ACTUAL_SOURCE_AND_FULL_TYPE_ADMISSIONS" and
        ratification37["prior_authority"] == {"providers":m["baseline"]["actual195"],"current":m["baseline"]["current1130"],"adoption":m["baseline"]["native34_adoption"],"ratification":m["baseline"]["native34_ratification"]} and
        ratification37["actual_authority"] == {"providers":m["baseline"]["actual198"],"current":m["baseline"]["current1137"],"adoption":m["baseline"]["native37_adoption"]} and
        ratification37["origin"] == adoption37["origin"] and ratification37["counts"] == ${J(r.counts)} and
        ratification37["execution"] == ${J(r.execution)} and
        ratification37["closed_routes"] == ${J(r.closed_routes)} and
        ratification37["original196"] == ${J(r.original196)} and ratification37["unrestricted_all_N_DFA"] == ${J(r.unrestricted_all_N_DFA)},
        "Exact Root actual198 ratification; original routes closed and broader obligations still open")
    require(ratification37["observer"] == ${J(r.observer)} and ratification37["adopter"] == ${J(r.adopter)} and
        ratification37["actual_evidence"] == ${J(r.actual_evidence)} and
        ratification37["observer"]["source"] == m["baseline"]["native37_observer"] and
        ratification37["observer"]["result"] == m["baseline"]["native37_observation"] and
        ratification37["adopter"]["source"] == m["baseline"]["native37_adopter"] and
        ratification37["adopter"]["result"] == m["baseline"]["native37_adopter_result"],
        "Actual observer and adopter SOURCE/RESULT identities are distinct exact roles")
    adopter_entry37 = json.loads(get_blob(m["baseline"]["native37_adopter_entry"]))
    adopter_receipt37 = json.loads(get_blob(m["baseline"]["native37_adopter_actual_receipt"]))
    adopter_peer37 = json.loads(get_blob(m["baseline"]["native37_adopter_peer"]))
    adopter_result37 = json.loads(get_blob(m["baseline"]["native37_adopter_result"]))
    adopter_input_map37 = json.loads(get_blob(m["baseline"]["native37_adopter_input_map"]))
    adopter_input_readback37 = json.loads(get_blob(m["baseline"]["native37_adopter_input_readback"]))
    require(adopter_entry37 == ${J(D("adopter_entry"))} and adopter_receipt37 == ${J(D("adopter_receipt"))} and
        adopter_peer37["status"] == "CLOSED_EXACT_DATA_ONLY_ADOPTER" and adopter_peer37["findings"] == [] and adopter_peer37["comparisons"] == 2156 and
        adopter_peer37["subject"]["source"] == m["baseline"]["native37_adopter"] and
        adopter_peer37["subject"]["bindings"] == m["baseline"]["native37_adopter_bindings"] and
        adopter_peer37["subject"]["input_map"] == m["baseline"]["native37_adopter_input_map"] and
        adopter_entry37["source"] == adopter_receipt37["source"] == m["baseline"]["native37_adopter"] and
        adopter_entry37["Root_peer"] == adopter_receipt37["Root_peer"] == m["baseline"]["native37_adopter_peer"] and
        adopter_entry37["expected_observation"] == m["baseline"]["native37_observation"] and
        adopter_receipt37["outputs"] == {"adoption":m["baseline"]["native37_adoption"],"current":m["baseline"]["current1137"],"providers":m["baseline"]["actual198"]},
        "Exact reviewed actual data-adopter entry and completed receipt")
    require(adopter_result37["schema"] == "P196_FINITE196_NATIVE37_ADOPTION_BUILDER_RESULT_V1" and
        adopter_result37["status"] == "DATA_ONLY_RECORDS_FOR_ROOT_ADOPTION" and
        adopter_result37["counts"] == adopter_receipt37["counts"] == ${J(D("adopter_result").counts)} and
        adopter_result37["complete_batch"] is True and adopter_result37["execution"] == ${J(D("adopter_result").execution)} and
        adopter_receipt37["execution"] == ${J(D("adopter_receipt").execution)},
        "One completed data evaluation; no observer/native/source/provider/ref execution by adopter")
    output_documents37 = {"providers":providers38,"current":current37,"adoption":adoption37}
    output_pins37 = {"providers":m["baseline"]["actual198"],"current":m["baseline"]["current1137"],"adoption":m["baseline"]["native37_adoption"]}
    for output_name37, output_value37 in output_documents37.items():
        output_wrapper37 = adopter_result37["documents"][output_name37]
        require(output_wrapper37["pin"] == output_pins37[output_name37] and
            output_wrapper37["data"] == json.loads(output_wrapper37["raw"]) == output_value37,
            "Complete actual output equals published authority " + output_name37)
        check(output_wrapper37["raw"].encode("utf-8"),output_pins37[output_name37],"Exact actual output bytes " + output_name37)
    require(adopter_input_map37["source"] == m["baseline"]["native37_adopter"] and
        adopter_input_map37["bindings"] == m["baseline"]["native37_adopter_bindings"] and len(adopter_input_map37["documents"]) == 33 and
        sum(row["bytes"] for row in adopter_input_map37["documents"].values()) == 9170605 and
        adopter_input_map37["documents"]["observation"] == m["baseline"]["native37_observation"] and
        adopter_input_map37["documents"]["prior_providers"] == m["baseline"]["actual195"] and
        adopter_input_map37["documents"]["prior_consumption"] == m["baseline"]["current1130"] and
        adopter_input_map37["documents"]["prior_adoption"] == m["baseline"]["native34_adoption"] and
        adopter_input_readback37 == ${J(D("adopter_input_readback"))} and
        adopter_input_readback37["input"] == adopter_entry37["input"] and adopter_input_readback37["mismatches"] == 0 and
        all(row["matched"] is True for row in adopter_input_readback37["ranges"]),
        "Large actual input is pinned and fully range-read; immutable map hydration avoids nested input transport")
`;
}

function native38AuthorityC(d){
const D=k=>JSON.parse(d[k].raw),J=v=>"json.loads("+JSON.stringify(JSON.stringify(v))+")";
return `    member_readback37 = json.loads(get_blob(m["baseline"]["native37_member_readback"]))
    initial_member_readback37 = json.loads(get_blob(m["baseline"]["native37_initial_member_readback"]))
    physical_readback37 = json.loads(get_blob(m["baseline"]["native37_raw_evidence_checkpoint_readback"]))
    companion_readback37 = json.loads(get_blob(m["baseline"]["native37_companion_checkpoint_readback"]))
    inventory37 = json.loads(get_blob(m["baseline"]["native37_inventory"]))
    original_result37 = json.loads(get_blob(m["baseline"]["native37_original_result"]))
    custody37 = json.loads(get_blob(m["baseline"]["native37_custody"]))
    require(original_result37 == ${J(D("original_result"))} and
        original_result37["status"] == "NATIVE_FAILURE_WITH_PRESERVED_EVIDENCE" and original_result37["native_exit_code"] == 1 and
        original_result37["manifest"] == m["baseline"]["native37_original_manifest"] and
        original_result37["controller"] == m["baseline"]["native37_original_controller"] and
        original_result37["inventory"] == m["baseline"]["native37_inventory"] and
        original_result37["members"] == 80 and original_result37["git_ref_changes"] == original_result37["old_original_endpoint_requests"] == 0,
        "Original terminal failure is preserved with the complete valid partial partition")
    require(inventory37["schema"] == "P196_FINITE196_NATIVE37_ORIGINAL_MEMBER_INVENTORY_V1" and
        inventory37["status"] == "ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED" and
        inventory37["raw_tree"] == original_result37["raw_tree"] and
        inventory37["file_count"] == len(inventory37["files"]) == 80 and
        inventory37["unique_blob_count"] == len({row["pin"]["git_blob"] for row in inventory37["files"]}) == 71 and
        inventory37["total_bytes"] == sum(row["pin"]["bytes"] for row in inventory37["files"]) == 4643036,
        "Complete eighty-member original inventory and byte counts")
    require(member_readback37 == ${J(D("member_readback"))} and
        member_readback37["origin"] == adoption37["origin"] and
        member_readback37["result"] == m["baseline"]["native37_original_result"] and
        member_readback37["inventory"] == m["baseline"]["native37_inventory"] and
        member_readback37["text_readback"] == m["baseline"]["native37_initial_member_readback"] and
        member_readback37["commit"] == m["baseline"]["native37_raw_evidence_checkpoint"] and
        member_readback37["checkpoint_readback"] == m["baseline"]["native37_raw_evidence_checkpoint_readback"] and
        member_readback37["total_members"] == 80 and member_readback37["total_bytes"] == 4643036,
        "Exact completed whole-byte readback retains seventy-four text plus six binary members")
    inventory_pins37 = {row["path"]:row["pin"] for row in inventory37["files"]}
    initial_rows37 = {row["path"]:row for row in initial_member_readback37["checks"]}
    binary_rows37 = {row["path"]:row for row in member_readback37["binary_checks"]}
    require(initial_member_readback37["schema"] == "P196_NATIVE37_INITIAL_ORIGINAL_MEMBER_READBACK_V1" and
        initial_member_readback37["origin"] == adoption37["origin"] and
        initial_member_readback37["inventory"] == m["baseline"]["native37_inventory"] and
        initial_member_readback37["raw_tree"] == inventory37["raw_tree"] and
        initial_member_readback37["whole_text_members"] == 74 and initial_member_readback37["binary_members_pending_physical_base64_read"] == 6 and
        len(initial_member_readback37["checks"]) == len(initial_rows37) == len(inventory_pins37) == 80 and
        set(initial_rows37) == set(inventory_pins37) and len(binary_rows37) == len(member_readback37["binary_checks"]) == 6 and
        sum(row["pin"]["bytes"] for row in inventory37["files"] if row["path"] in binary_rows37) == 3911568 and
        sum(1 for row in initial_member_readback37["checks"] if row["text_readback"] is True) == 74 and
        sum(1 for row in initial_member_readback37["checks"] if row["text_readback"] is None) == 6,
        "Initial pending binary records are retained and completed by six exact later whole-byte matches")
    for member_path37, member_pin37 in inventory_pins37.items():
        initial_row37 = initial_rows37[member_path37]
        require(initial_row37["pin"] == member_pin37 and initial_row37["tree_match"] is True,
            "Exact original tree and full inventory identity " + member_path37)
        if member_path37 in binary_rows37:
            binary_row37 = binary_rows37[member_path37]
            require(initial_row37["text_readback"] is None and binary_row37["expected"] == binary_row37["actual"] == member_pin37 and
                binary_row37["matched"] is True, "Complete original binary readback " + member_path37)
        else:
            require(initial_row37["text_readback"] is True, "Complete original text readback " + member_path37)
    physical_rows37 = {row["path"]:row for row in physical_readback37["checks"]}
    require(physical_readback37["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        physical_readback37["status"] == "ALL_PATHS_MATCH" and physical_readback37["mismatches"] == 0 and
        physical_readback37["commit"] == m["baseline"]["native37_raw_evidence_checkpoint"] and
        physical_readback37["paths"] == len(physical_readback37["checks"]) == len(physical_rows37) == 192 and
        all(row["matched"] is True for row in physical_readback37["checks"]) and
        companion_readback37["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        companion_readback37["status"] == "ALL_PATHS_MATCH" and companion_readback37["mismatches"] == 0 and
        companion_readback37["commit"] == m["baseline"]["native37_companion_checkpoint"] and
        companion_readback37["paths"] == len(companion_readback37["checks"]) == 31 and
        all(row["matched"] is True for row in companion_readback37["checks"]),
        "Original evidence and later metadata checkpoints both have complete exact path readback")
    for member_path37, member_pin37 in inventory_pins37.items():
        physical_row37 = physical_rows37["research/checkpoints/494839-finite196-native37/original/" + member_path37]
        require(physical_row37["sha"] == member_pin37["git_blob"] and physical_row37["matched"] is True,
            "Every original member is physically preserved " + member_path37)
    require(custody37 == ${J(D("custody"))} and
        set(custody37["documents"]) == {"run", "jobs", "result", "inventory", "activation"} and
        set(observation37["documents"]) == (set(custody37["documents"]) | {"custody"}) and
        custody37["documents"] == {k: observation37["documents"][k] for k in ("run", "jobs", "result", "inventory", "activation")} and
        observation37["documents"]["custody"] == m["baseline"]["native37_custody"] and
        custody37["complete_current_member_access"] is True and
        custody37["complete_member_readback"] == m["baseline"]["native37_member_readback"] and
        custody37["physical_checkpoint"] == m["baseline"]["native37_raw_evidence_checkpoint"] and
        custody37["physical_path_readback"] == m["baseline"]["native37_raw_evidence_checkpoint_readback"] and
        custody37["result_record"] == {"pin":m["baseline"]["native37_original_result"],"result":original_result37} and
        custody37["original_job_log_requests"] == 1 and
        custody37["source_compiler_invocations_by_custody"] == custody37["type_compiler_invocations_by_custody"] == 0,
        "Exact current custody selectors bind original bytes and sole original log")
    original_log_entry37 = json.loads(get_blob(m["baseline"]["native37_original_log_entry"]))
    original_log_receipt37 = json.loads(get_blob(m["baseline"]["native37_original_log_receipt"]))
    require(original_log_entry37 == ${J(D("original_log_entry"))} and original_log_receipt37 == ${J(D("original_log_receipt"))} and
        original_log_entry37["origin"] == original_log_receipt37["origin"] == adoption37["origin"] and
        original_log_receipt37["entry"] == m["baseline"]["native37_original_log_entry"] and
        original_log_receipt37["log"] == custody37["original_job_log"] and
        original_log_receipt37["complete_original_job_log_requests"] == original_log_receipt37["original_result_marker_count"] == 1 and
        original_log_receipt37["source_type_provider_invocations_by_reader"] == 0,
        "One completed original job-log request; no endpoint replay")
    publisher_entry37 = json.loads(get_blob(m["baseline"]["native37_publisher_entry"]))
    publication_receipt37 = json.loads(get_blob(m["baseline"]["native37_publication_receipt"]))
    publisher_result37 = json.loads(get_blob(m["baseline"]["native37_publisher_result"]))
    require(publisher_entry37 == ${J(D("publication_entry"))} and publication_receipt37 == ${J(D("publication_receipt"))} and
        publisher_result37 == ${J(D("publication_result"))} and
        publisher_entry37["manifest"] == m["baseline"]["native37_original_manifest"] and
        publisher_entry37["controller"] == m["baseline"]["native37_original_controller"] and
        publisher_entry37["workflow"] == m["baseline"]["native37_original_workflow"] and
        publication_receipt37["entry"] == m["baseline"]["native37_publisher_entry"] and
        publication_receipt37["result"] == m["baseline"]["native37_publisher_result"] and
        publication_receipt37["head"] == publisher_result37["commit"] == adoption37["origin"]["head"] and
        publication_receipt37["actual_parent"] == publisher_result37["parent"] == adoption37["origin"]["stage"] and
        publication_receipt37["activation"] == publisher_result37["activation"] == observation37["documents"]["activation"] and
        publication_receipt37["publisher_invocations"] == 1 and publication_receipt37["publication_successful"] is True and
        publication_receipt37["source_type_calls_by_publisher"] == publication_receipt37["old_original_endpoint_requests"] == 0 and
        publication_receipt37["findings"] == [],
        "One actual publisher and native activation; separate immutable result pin remains exact")
    authority_readback37 = json.loads(get_blob(m["baseline"]["native37_adoption_checkpoint_readback"]))
    authority_rows37 = {row["path"]:row for row in authority_readback37["checks"]}
    require(authority_readback37["schema"] == "P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1" and
        authority_readback37["status"] == "ALL_PATHS_MATCH" and authority_readback37["mismatches"] == 0 and
        authority_readback37["commit"] == m["baseline"]["native37_adoption_checkpoint"] and
        authority_readback37["paths"] == len(authority_readback37["checks"]) == len(authority_rows37) == 101 and
        all(row["matched"] is True for row in authority_readback37["checks"]),
        "Actual198 authority is physically published with complete path readback")
    authority_paths37 = {"ADOPTION.json":"native37_adoption","ACTUAL198.json":"actual198","CURRENT1137.json":"current1137",
        "ROOT_RATIFICATION.json":"native37_ratification","adopter/RECEIPT.json":"native37_adopter_actual_receipt"}
    for authority_path37, authority_key37 in authority_paths37.items():
        authority_row37 = authority_rows37["research/checkpoints/494839-finite196-native37/" + authority_path37]
        require(authority_row37["sha"] == m["baseline"][authority_key37]["git_blob"] and authority_row37["matched"] is True,
            "Published exact actual198 authority " + authority_path37)
    require(m["current_consumption"] == {"authority":m["baseline"]["current1137"],"count":1137,"excluded_source_ids":ids37} and
        len(m["build_order"]) == EXPECTED_COUNTS["new_sources"] == 12 and
        all(t["source"]["git_blob"] not in ids37 for t in m["build_order"]),
        "Fresh fixed twelve-source intake excludes every one of1137 consumed identities")
    providers = providers38["providers"]
`;
}

export function buildNative38Authority(d){return native38AuthorityA(d)+native38AuthorityB(d)+native38AuthorityC(d);}

