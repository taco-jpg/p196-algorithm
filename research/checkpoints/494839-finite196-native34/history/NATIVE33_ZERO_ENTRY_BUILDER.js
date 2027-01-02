function buildNative34ZeroEntryBlock(d,H){
 validateNative33ZeroEntry(d,H);
 const py=x=>{const s=JSON.stringify(x);if(s.includes('"""'))throw Error("Raw triple-quote safety");return 'json.loads(r"""'+s+'""")';};
 return `    zero33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_closure"]))
    require(zero33 == ${py(d.zero33.data)},
        "Complete Root-closed Native33 zero-entry history remains exact")
    require(zero33["schema"] == "P196_NATIVE33_ROOT_ZERO_SOURCE_ENTRY_HISTORY_V1" and
        zero33["status"] == "CLOSED_PRE_NATIVE_CONTROLLER_FAILURE_NO_AUTHORITY_CHANGE" and
        zero33["mismatches"] == 0 and zero33["new_adoption_created"] is False and
        zero33["unchanged_authority"] == {"providers":m["baseline"]["actual192"],
            "current":m["baseline"]["current1125"],"adoption":m["baseline"]["native32_adoption"],
            "ratification":m["baseline"]["native32_ratification"],"object_bytes":EXPECTED_COUNTS["copied_object_bytes"],
            "provider_count":EXPECTED_COUNTS["copied_providers"],"source_identity_count":CURRENT_CONSUMED_COUNT} and
        zero33["execution"] == ${py(d.zero33.data.execution)},
        "Native33 has zero source/type/provider/runtime entries and no authority mutation")
    original_manifest33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_original_manifest"]))
    failure33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_failure"]))
    result33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_result"]))
    inventory33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_inventory"]))
    log_receipt33 = json.loads(get_blob(m["baseline"]["native33_zero_entry_original_log_receipt"]))
    require(original_manifest33["build_order"] == m["build_order"] and
        original_manifest33["public_type_audits_by_module"] == m["public_type_audits_by_module"] and
        original_manifest33["counts"] == m["counts"] and
        zero33["source_dispositions"] == [{"index":i,"module":t["module"],"source":t["source"],
            "status":"NO_SOURCE_ENTRY_PRE_NATIVE_CONTROLLER_FAILURE","source_compiler_invocations":0,
            "imported_type_invocations":0,"consumed":False} for i,t in enumerate(m["build_order"])] and
        all(t["source"]["git_blob"] not in current32["excluded_source_ids"] for t in m["build_order"]),
        "The same five exact source/type identities remain unconsumed")
    require(failure33 == zero33["failure"] and failure33["consumed_markers"] == [] and
        zero33["original"]["result"] == m["baseline"]["native33_zero_entry_result"] and
        zero33["original"]["inventory"] == m["baseline"]["native33_zero_entry_inventory"] and
        result33["controller"] == m["baseline"]["native33_zero_entry_original_controller"] and
        result33["manifest"] == m["baseline"]["native33_zero_entry_original_manifest"] and
        result33["raw_tree"] == inventory33["raw_tree"] == zero33["original"]["raw_tree"] and
        inventory33["files"] == zero33["original"]["files"] and
        inventory33["file_count"] == 3 and inventory33["total_bytes"] == 3619 and
        [x["path"] for x in inventory33["files"]] == ["ACTIVATE.json","ACTIVATION_CUSTODY.json","CONTROLLER_FAILURE.json"] and
        log_receipt33["actual_requests"] == 1 and log_receipt33["log"] == zero33["original"]["log"] and
        zero33["original"]["log_receipt"] == m["baseline"]["native33_zero_entry_original_log_receipt"],
        "Exact original pre-source failure, membership and sole saved log custody")
`;
}
