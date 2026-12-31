def restore_original_guard6_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard6_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD7_EXACT_GUARD6_PASS_RESTORATION_V1" and
            d["status"]=="COPY_TWO_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact two-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52950585732,"job_id":163938975301,
                  "head":"23cd20bbd3dcdf12aac0819b7d9ea3b81c5451b5","attempt":1},
            "Exact completed Guard6 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["original_run"]==run["run_id"] and inventory["original_job"]==run["job_id"] and
            inventory["original_head"]==run["head"] and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True and
            len(inventory["files"])==inventory["counts"]["raw_files"]==266 and
            sum(x["bytes"] for x in inventory["files"])==3765528,
            "Complete authenticated original266-member custody")
    require(review["status"]=="ORIGINAL_FAILURE_FULLY_PRESERVED_TWO_QUALIFIED_ADMISSIONS" and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["fresh_cache"]==d["cache"] and review["counts"]["findings"]==0 and
            review["counts"]["accepted_objects_total"]==19 and
            acceptance["schema"]=="P196_ROOT494839_GUARD6_ACCEPTED_TWO_V1" and
            acceptance["status"]=="LEAN419_SOURCE_AND_EXACT_IMPORTED_TYPE_VERIFIED" and
            acceptance["run"]==run["run_id"] and acceptance["job"]==run["job_id"] and
            acceptance["custody_review"]==d["root_custody_review"] and len(acceptance["accepted"])==2,
            "Root exact custody and two qualified admissions")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==266,"Unique original member paths")
    def member(item):
        require(indexed[item["path"]]==item["pin"],"Exact published original member")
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
            "Exact executed Guard6 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,2,3] and
            [r["status"] for r in b["results"]]==["REJECTED","PASS","REJECTED"] and
            [r["index"] for r in b["uninvoked"]]==[1] and
            b["uninvoked"][0]["status"]=="EXPLICIT_UNINVOKED" and
            b["uninvoked"][0]["compiler_invocations"]==0 and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==3 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==17 and
            b["quarantined_original_objects_copied"]==1 and b["quarantined_original_proof_recompilations"]==0 and
            b["imported_type_audit_compiler_invocations"]==2 and
            b["quarantined_imported_type_audit_compiler_invocations"]==1 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==17 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==1,
            "Preserved actual Guard6 entry and no-entry outcomes")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()) and
            original["guard5_quarantine"]==d["historical_guard5_quarantine"],
            "Same runtime, limits and prior copied-cache descriptors")
    historical=json.loads(get_blob(d["historical_guard5_quarantine"]))
    ready=dict(prior_ready);restored=[]
    require(len(ready)==17 and len(d["rows"])==2 and
            [x["restored_index"] for x in d["rows"]]==[17,18] and
            [x["module"] for x in d["rows"]]==["P196.OriginalForwardImage.FiniteNFA",
                                             "P196.OriginalArithmeticGuard.CollaredNine"],
            "Exact two suppliers after seventeen prior objects")
    for position,row in enumerate(d["rows"]):
        admitted=acceptance["accepted"][position]
        require(all(row[k]==v for k,v in admitted.items()),"Exact Root admitted provider dictionary")
        raw={k:member(item) for k,item in row["evidence"].items()}
        typed={k:member(item) for k,item in row["type_evidence"].items()}
        proof=json.loads(raw["receipt"]);qualified=json.loads(raw["qualified_receipt"])
        consumed=json.loads(raw["consumed"]);started=json.loads(raw["process_started"])
        audit=json.loads(typed["receipt"]);entry=json.loads(typed["entry"])
        require(row["evidence"]["source"]["pin"]==row["source"] and
                row["evidence"]["object"]["pin"]==row["object"] and
                row["evidence"]["receipt"]["pin"]==row["receipt"] and
                row["type_evidence"]["receipt"]["pin"]==row["imported_type_receipt"] and
                row["type_descriptor"]["source"]==row["type_evidence"]["source"]["pin"] and
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"],
                "Exact source, object and original receipt carriers")
        require(proof["status"]=="PASS" and proof["exit_code"]==0 and
                proof["adoptable_object"] is True and proof["original_invocations"]==1 and
                proof["source"]==row["source"] and proof["module"]==row["module"] and
                proof["candidate_object"]==row["object"] and proof["limits"]==m["limits"] and
                proof["dependency_cache_compiler_invocations"]==0 and
                proof["new_guard_source_compiler_invocations"]==1,
                "Exact successful original proof compile")
        require(raw["stderr"]==b"" and
                {"bytes":len(raw["stdout"]),"sha256":sha(raw["stdout"])}==proof["stdout"] and
                {"bytes":len(raw["stderr"]),"sha256":sha(raw["stderr"])}==proof["stderr"] and
                audits(raw["stdout"].decode("utf-8"),row["audits"])==proof["printed_axioms"] and
                len(proof["printed_axioms"])==row["source_audit_count"],
                "Original exact allowed ordered source audits")
        command=consumed["command"]
        require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                consumed["target"]==row["original_target"] and consumed["limits"]==m["limits"] and
                consumed["role"]=="new_guard_source" and consumed["reentry_allowed"] is False and
                len(command)==6 and command[1:4]==["-j","1","-o"] and
                command[-1]==row["original_target"]["relative_source"] and
                started["module"]==row["module"] and started["source"]==row["source"] and
                started["role"]=="new_guard_source" and
                started["dependency_cache_compiler_invocations"]==0 and
                started["new_guard_source_compiler_invocations"]==1 and
                isinstance(started["pid"],int) and started["pid"]>0,
                "Exact original process and consumed markers")
        require(audit["status"]=="PASS" and audit["exit_code"]==0 and audit["limits"]==m["limits"] and
                audit["source"]==row["type_descriptor"]["source"] and
                audit["public_type_count"]==row["imported_public_type_count"]==row["type_descriptor"]["public_type_count"] and
                audit["original_subject_proof_recompilations"]==audit["accepted_provider_source_invocations"]==0 and
                audit["separate_official_object_checker"] is False and
                audit in b["imported_type_audit_results"],
                "Exact original successful imported public-type audit")
        require(typed["stderr"]==b"" and
                check(typed["stdout"],audit["stdout"],"Original passed type stdout")==typed["stdout"] and
                check(typed["stderr"],audit["stderr"],"Original passed type stderr")==b"" and
                audits(typed["stdout"].decode("utf-8"),row["type_descriptor"]["audits"])==audit["printed_axioms"] and
                entry["source"]==audit["source"] and entry["command"]==audit["command"] and
                entry["limits"]==m["limits"] and entry["accepted_provider_source_invocations"]==0 and
                entry["original_subject_proof_recompilations"]==0 and entry["automatic_retry_allowed"] is False,
                "Exact passed imported-type source, streams and entry")
        extra={}
        if position==0:
            require(row["kind"]=="SAME_ORIGINAL_GUARD5_OBJECT_QUALIFIED_IN_GUARD6" and
                    row["original_target"]==historical["original_subject"] and
                    row["source"]==historical["source"] and row["object"]==historical["object"] and
                    row["type_descriptor"]==historical["new_driver"]==original["quarantined_public_type_audit"] and
                    row["evidence"]["qualified_receipt"]["pin"]==row["original_failed_qualified_receipt"] and
                    qualified["status"]=="IMPORT_TYPE_AUDIT_REJECTED" and
                    qualified["usable_fresh_object"] is False and qualified["original"]==proof,
                    "Preserved original failed qualification; no rewritten history")
            oldtyped={k:member(item) for k,item in row["old_type_evidence"].items()}
            oldaudit=json.loads(oldtyped["receipt"])
            require(oldaudit==qualified["imported_type_audit"] and oldaudit["status"]=="REJECTED" and
                    oldaudit["exit_code"]==1 and oldaudit["source"]==historical["old_driver"] and
                    check(oldtyped["stdout"],oldaudit["stdout"],"Original rejected type stdout")==oldtyped["stdout"] and
                    check(oldtyped["stderr"],oldaudit["stderr"],"Original rejected type stderr")==b"",
                    "Complete original failed type evidence retained")
            qraw=member(row["qualification_member"]);q=json.loads(qraw)
            require(row["qualification_member"]["pin"]==row["qualified_receipt"] and
                    q==b["quarantined_object_qualification"]==cache["quarantined_object_qualification"] and
                    q["status"]=="PASS" and q["ready"] is True and q["source"]==row["source"] and
                    q["object"]==row["object"] and q["original_qualified_receipt"]==qualified and
                    q["corrected_imported_type_audit"]==audit and
                    q["historical_qualification_overwritten"] is False and
                    q["original_proof_recompilations"]==q["proof_source_compiler_invocations"]==
                    q["provider_source_compiler_invocations"]==q["original_endpoint_requests"]==0,
                    "Same original object actually qualified by Guard6 type audit")
            extra={"old_type_"+k:v for k,v in oldtyped.items()}
            extra["guard6_qualification"]=qraw
        else:
            require(row["kind"]=="ORIGINAL_GUARD6_FRESH_OBJECT" and row["index"]==2 and
                    row["original_target"]==original["build_order"][2] and
                    qualified==b["results"][1] and qualified["status"]=="PASS" and
                    qualified["usable_fresh_object"] is True and qualified["original"]==proof and
                    qualified["imported_type_audit"]==audit and
                    row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                    row["type_descriptor"]==original["new_source_public_type_audits"][2] and
                    cache["verified_new_guard_objects"][0]=={"module":row["module"],"fresh":{
                        "index":2,"source":row["source"],"object":row["object"],
                        "origin":"ORIGINAL_GUARD6_SOURCE_BUILD"}},
                    "Exact new original CollaredNine source and type PASS")
        require(imports_of(raw["source"])==row["imports"]==row["original_target"]["imports"] and
                all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
                "Original supplier imports and restored dependency order")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged restored supplier "+name)
        dest=imports/(row["module"].replace(".","/")+".olean")
        require(row["module"] not in ready and not dest.exists(),"No ready object replaced")
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f:
            f.write(raw["object"]);f.flush();os.fsync(f.fileno())
        dest.chmod(0o444);check(dest.read_bytes(),row["object"],"Copied exact original object")
        folder=OUT/("restored_"+str(row["restored_index"]));folder.mkdir()
        evidence={**{"proof_"+k:v for k,v in raw.items() if k!="object"},
                  **{"type_"+k:v for k,v in typed.items()},**extra}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==19 and len(restored)==2 and
            sum(r["object"]["bytes"] for r in restored)==2135976 and
            sum(r["object"]["bytes"] for r in ready.values())==25480592,
            "Nineteen exact copied provider objects")
    save(OUT/"RESTORED_GUARD6_CACHE.json",{"status":"TWO_GUARD6_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard6_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored
