def restore_original_guard15_return(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard15_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD16_EXACT_GUARD15_RETURN_RESTORATION_V1" and
            d["status"]=="COPY_ORIGINAL_GUARD14_OBJECT_QUALIFIED_BY_ORIGINAL_GUARD15_TYPES_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact same-object Return restoration without source or type reexecution")
    run=d["original_run"]
    require(run=={"run_id":52995894788,"job_id":164089769244,
                  "head":"1d433e8898c34d63b16b6da34c4d6f7bd5d68a92","attempt":1} and
            d["original_source_run"]=={"run_id":52989664476,"job_id":164068783865,
                  "head":"036ded3ca8fa54f2d9a86531f2096f8174026b45","attempt":1},
            "Separate exact original proof and corrected-type origins")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_ROOT494839_GUARD15_ORIGINAL_STREAM_INVENTORY_V1" and
            inventory["run_id"]==run["run_id"] and inventory["job_id"]==run["job_id"] and
            inventory["head"]==run["head"] and
            len(inventory["files"])==inventory["file_count"]==742 and inventory["chunk_count"]==763 and
            sum(x["pin"]["bytes"] for x in inventory["files"])==inventory["raw_bytes"]==3512101 and
            inventory["original_endpoint_acquisitions"]=={"metadata":1,"job_logs":1,"artifacts":1} and
            inventory["original_run_reexecutions"]==0,"Complete exact original Guard15 custody")
    require(review["schema"]=="P196_ROOT_GUARD15_NATIVE_REVIEW_V1" and review["findings"]==[] and
            review["comparisons"]==len(review["checks"])==97 and all(x["pass"] is True for x in review["checks"]) and
            review["new_accepted_objects"]==0 and review["newly_qualified_original_objects"]==1 and
            review["accepted_module"]==d["accepted"]["module"] and
            review["source_invocations"]==2 and review["imported_type_invocations"]==1 and
            review["provider_replay"]==review["original_source_replay"]==0 and
            acceptance["schema"]=="P196_ROOT494839_GUARD15_ACCEPTED_RETURN_V1" and
            acceptance["status"]=="ONE_ORIGINAL_OBJECT_QUALIFIED_BY_CORRECTED_IMPORTED_TYPES" and
            acceptance["accepted"]==[d["accepted"]] and
            acceptance["root_review"]==d["root_custody_review"] and acceptance["inventory"]==d["inventory"] and
            acceptance["batch"]==d["batch"] and acceptance["cache"]==d["cache"] and
            acceptance["counts"]=={"prior_providers":53,"newly_qualified_original_objects":1,
                "total_providers":54,"new_object_bytes":147528,"total_object_bytes":42338552,
                "new_source_audits":8,"total_source_audits":492,"new_public_types":10,
                "total_public_types":467,"current_new_source_objects":0,
                "current_source_invocations":2,"current_imported_type_invocations":1},
            "Root adoption of one already-compiled object only")
    indexed={x["path"]:x["pin"] for x in inventory["files"]}
    require(len(indexed)==742,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original Guard15 member")
        return get_blob(item["pin"])
    controls={k:json.loads(member(item)) for k,item in d["control_members"].items()}
    b=controls["batch"];cache=controls["cache"];original=controls["manifest"]
    require(d["control_members"]["batch"]["pin"]==d["batch"] and
            d["control_members"]["cache"]["pin"]==d["cache"] and
            d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
            d["control_members"]["selection"]["pin"]==d["original_selection"] and
            d["control_members"]["authority"]["pin"]==d["original_authority"] and
            controls["activation"]["controller"]==d["original_controller"] and
            controls["activation"]["authority"]==d["original_authority"] and
            controls["activation"]["manifest"]==d["original_manifest"] and
            controls["activation"]["selection"]==d["original_selection"] and
            controls["authority"]["manifest"]==d["original_manifest"] and
            controls["authority"]["selection"]==d["original_selection"],
            "Exact executed Guard15 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,2] and
            all(r["status"]=="REJECTED" and r["usable_fresh_object"] is False for r in b["results"]) and
            [r["index"] for r in b["uninvoked"]]==[1,3] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in b["uninvoked"]) and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==2 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==53 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==b["quarantined_imported_type_audit_compiler_invocations"]==1 and
            b["quarantined_original_proof_recompilations"]==0 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==53 and
            cache["prior_ready_object_count"]==54 and cache["rows"]==cache["verified_new_guard_objects"]==[] and
            cache["quarantined_object_qualification"]==b["quarantined_object_qualification"],
            "Preserved original Guard15 failures, nonentries and one audit-only qualification")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()) and
            d["original_quarantine_descriptor"]==m["guard14_quarantine"] and
            original["quarantined_public_type_audit"]==m["quarantined_public_type_audit"]==
                d["historical_driver_descriptor"],
            "Literal historical restoration and corrected driver authority")
    ready=dict(prior_ready)
    require(len(ready)==53 and sum(x["object"]["bytes"] for x in ready.values())==42191024 and
            d["accepted"]["module"] not in ready,"Fifty-three prior qualified objects precede Return")
    historical=restore_original_guard14_quarantine(m,imports)
    row=d["accepted"];raw={k:member(item) for k,item in d["type_evidence"].items()}
    qualified_raw=member(d["qualification"]);qualified=json.loads(qualified_raw)
    audit=json.loads(raw["receipt"]);entry=json.loads(raw["entry"])
    require(row["module"]==historical["module"] and row["source"]==historical["source"] and
            row["object"]==historical["object"] and
            row["status"]=="ACTUAL_ORIGINAL_SOURCE_AND_CORRECTED_IMPORTED_TYPES_PASS" and
            row["original_source_run"]==d["original_source_run"] and row["corrected_type_run"]==run and
            row["source_compiler_invocations"]==1 and row["provider_compiler_invocations"]==0 and
            historical["status"]=="QUARANTINED_PENDING_CORRECTED_IMPORTED_TYPE_AUDIT" and historical["ready"] is False and
            historical["original_qualified_receipt"]["status"]=="IMPORT_TYPE_AUDIT_REJECTED",
            "Historical failed audit remains distinct from the later successful audit")
    require(d["qualification"]["pin"]==row["current_qualification"]["receipt"] and
            qualified==row["current_qualification"]["whole"]==b["quarantined_object_qualification"] and
            qualified["status"]=="PASS" and qualified["ready"] is True and
            qualified["source"]==row["source"] and qualified["object"]==row["object"] and
            qualified["original_qualified_receipt"]==historical["original_qualified_receipt"] and
            qualified["descriptor"]==d["original_quarantine_descriptor"] and
            qualified["historical_qualification_overwritten"] is False and
            all(qualified[k]==0 for k in ("original_proof_recompilations","proof_source_compiler_invocations",
                "provider_source_compiler_invocations","original_endpoint_requests")) and
            qualified["corrected_imported_type_audit"]==audit and b["imported_type_audit_results"]==[audit],
            "Actual Guard15 same-object qualification, without replay or historical overwrite")
    require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
            audit["source"]==d["historical_driver_descriptor"]["source"]==row["public_types"]["source"] and
            audit["public_type_count"]==row["public_types"]["count"]==10 and
            audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
            audit["separate_official_object_checker"] is False and
            row["public_types"]["status"]=="PASS" and row["public_types"]["original_run"]==run and
            audit["printed_axioms"]==row["public_types"]["audits"]==row["source_audits"] and
            len(audit["printed_axioms"])==8,"Actual ten-type/eight-audit PASS receipt")
    check(raw["source"],audit["source"],"Original corrected driver")
    check(raw["stdout"],audit["stdout"],"Original passed imported-type stdout")
    check(raw["stderr"],audit["stderr"],"Original passed imported-type stderr")
    require(raw["stderr"]==b"" and
            audits(raw["stdout"].decode("utf-8"),d["historical_driver_descriptor"]["audits"])==audit["printed_axioms"] and
            entry["source"]==audit["source"] and entry["command"]==audit["command"] and
            entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
            entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
            "Exact passed driver bytes, ordered axioms and original entry")
    old_descriptor=json.loads(get_blob(d["original_quarantine_descriptor"]))
    require(imports_of(get_blob(row["source"]))==old_descriptor["original_subject"]["imports"] and
            all(name in ready or name in OFFICIAL_SDK_MODULES for name in old_descriptor["original_subject"]["imports"]),
            "Same exact source dependencies already copied")
    for name in old_descriptor["original_subject"]["imports"]:
        if name in ready:
            check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                  ready[name]["object"],"Unchanged restored Return dependency "+name)
    dest=imports/(row["module"].replace(".","/")+".olean")
    check(dest.read_bytes(),row["object"],"Copied exact original Guard14 object qualified in Guard15")
    folder=OUT/"restored_53";folder.mkdir(exist_ok=False)
    for kind,data in raw.items():
        (folder/("ORIGINAL_TYPE_"+kind.upper()+".txt")).write_bytes(data)
    (folder/"ORIGINAL_QUALIFIED_RECEIPT.json").write_bytes(qualified_raw)
    record={"module":row["module"],"source":row["source"],"object":row["object"],
        "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_source_run":d["original_source_run"],
        "original_type_run":run,"original_receipt":row["member_pins"]["receipt"],
        "historical_rejected_qualification":row["member_pins"]["qualified_receipt"],
        "qualified_receipt":d["qualification"]["pin"],"imported_type_receipt":d["type_evidence"]["receipt"]["pin"],
        "original_inventory":d["inventory"],"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "original_endpoint_requests":0,"historical_registry_or_ledger_writes":0}
    save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
    ready[row["module"]]={"source":row["source"],"object":row["object"],"index":53,
        "origin":"ORIGINAL_GUARD14_OBJECT_QUALIFIED_GUARD15_COPIED"}
    require(len(ready)==54 and sum(x["object"]["bytes"] for x in ready.values())==42338552,
            "Fifty-four exact qualified provider objects")
    save(OUT/"RESTORED_GUARD15_CACHE.json",{"status":"ORIGINAL_RETURN_OBJECT_AND_PASSED_TYPE_RECEIPT_COPIED",
        "descriptor":m["guard15_restoration"],"rows":[record],"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "original_endpoint_requests":0,"historical_registry_or_ledger_writes":0})
    return ready,[record]
