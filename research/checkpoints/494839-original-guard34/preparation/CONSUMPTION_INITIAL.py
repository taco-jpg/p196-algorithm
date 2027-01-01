    snapshot=m["guard33_consumption_snapshot"]
    consumed=json.loads(get_blob(m["current_consumption_context"]))
    previous_pin={"git_blob":"18221d2962f399b9e5598dc29cd165975c8a6c50","bytes":56425,"sha256":"c6a81f6ab733fd4b802f3522f83862a734ce79d2d0773425ab678d379ff961f0"}
    require(consumed["prior_context"]==previous_pin,
        "Root context references the exact complete prior953 pin")
    previous=json.loads(get_blob(previous_pin))
    old_batch=json.loads(get_blob(snapshot["batch"]));adoption=json.loads(get_blob(snapshot["adoption"]))
    inventory=json.loads(get_blob(snapshot["inventory"]));custody=json.loads(get_blob(snapshot["custody"]))
    require(consumed["schema"]=="P196_CURRENT_ENTERED_SOURCE_UNION_AFTER_ORIGINAL33_V1" and
        consumed["status"]=="CURRENT_AFTER_COMPLETE_ORIGINAL33_PARTITION" and
        consumed["prior_count"]==previous["count"]==len(previous["excluded_source_ids"])==
            len(set(previous["excluded_source_ids"]))==953 and
        consumed["count"]==955 and consumed["guard33_batch"]==snapshot["batch"] and
        consumed["guard33_adoption"]==snapshot["adoption"] and consumed["guard33_inventory"]==snapshot["inventory"] and
        consumed["guard33_observation"]==adoption["observer_result"]==snapshot["observation"] and
        adoption["custody"]==snapshot["custody"] and
        adoption["status"]=="VERIFIED_ORIGINAL_PARTITION_ZERO_SOURCE_OR_TYPE_ADMISSIONS" and
        adoption["source_and_type_admissions"]==[] and adoption["original_pool_unchanged"] is True and
        adoption["original_provider_count"]==adoption["provider_count_after_admission"]==54 and
        adoption["new_original_object_bytes"]==0 and
        adoption["findings"]==[] and custody["inventory"]==snapshot["inventory"] and
        custody["run_id"]==old_batch["run_id"] and
        custody["activation_commit"]==old_batch["head"],
        "Preserve actual33 zero admissions, two rejections and all earlier nonreentry identities")
    entered=consumed["entered_guard33"]
    require(entered==adoption["consumed"] and
        [r["index"] for r in entered]==[r["index"] for r in old_batch["results"]]==[0,1] and
        [r["source"] for r in entered]==[pin3(r["source"]) for r in old_batch["results"]] and
        [r["status"] for r in old_batch["results"]]==["REJECTED","REJECTED"] and
        [r["original"]["status"] for r in old_batch["results"]]==["REJECTED","REJECTED"] and
        [r["usable_fresh_object"] for r in old_batch["results"]]==[False,False] and
        old_batch["imported_type_audit_results"]==[] and
        old_batch["imported_type_audit_compiler_invocations"]==0 and
        consumed["entered_guard33_count"]==len(entered)==2 and
        consumed["excluded_source_ids"]==sorted(previous["excluded_source_ids"]+
            [r["source"]["git_blob"] for r in entered]) and
        len(set(consumed["excluded_source_ids"]))==955 and
        consumed["guard33_uninvoked"]==adoption["uninvoked"] and
        [r["index"] for r in consumed["guard33_uninvoked"]]==
            [r["index"] for r in old_batch["uninvoked"]]==[2,3,4,5,6,7,8,9,10,11,12,13] and
        [r["source"] for r in consumed["guard33_uninvoked"]]==
            [pin3(r["source"]) for r in old_batch["uninvoked"]],
        "Add only two actually entered identities; preserve twelve uninvoked identities")
    members={r["path"]:r["pin"] for r in inventory["files"]}
    require(members["control_evidence/BATCH_RECEIPT.json"]==snapshot["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==snapshot["cache"],
        "Exact original batch and cache inventory members")
    for row in entered:
        folder="source_"+str(row["index"])
        require(members[folder+"/SOURCE_CONSUMED.json"]==row["marker"],
            "Original scope-entry marker identity")
        marker=json.loads(get_blob(row["marker"]))
        started=json.loads(get_blob(members[folder+"/PROCESS_STARTED.json"]))
        require(pin3(marker["target"]["source"])==row["source"]==pin3(started["source"]) and
            marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and marker["reentry_allowed"] is False and
            row["reentry_allowed"] is False and started["module"]==row["module"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0,
            "Actual original33 process entry, never a blocked-source guess")
    for row,old in zip(consumed["guard33_uninvoked"],old_batch["uninvoked"]):
        folder="source_"+str(row["index"])
        require(members[folder+"/UNINVOKED.json"]==row["evidence"]["uninvoked"] and
            json.loads(get_blob(row["evidence"]["uninvoked"]))==old and
            old["status"]==row["status"]=="EXPLICIT_UNINVOKED" and old["compiler_invocations"]==0 and
            old["blocked_imports"] and folder+"/SOURCE_CONSUMED.json" not in members and
            folder+"/PROCESS_STARTED.json" not in members and
            any(t["module"]==row["module"] and t["source"]==row["source"] for t in m["build_order"]) and
            row["source"]["git_blob"] not in consumed["excluded_source_ids"],
            "Twelve exact blocked source identities stay unentered and eligible")
