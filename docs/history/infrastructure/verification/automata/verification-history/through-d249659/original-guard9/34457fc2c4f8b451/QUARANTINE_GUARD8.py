def restore_original_guard8_quarantine(m,imports):
    d=json.loads(get_blob(m["guard8_quarantine"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD9_QUARANTINED_GUARD8_OBJECT_V1" and
            d["status"]=="COPY_ORIGINAL_OBJECT_THEN_REQUIRE_FRESH_IMPORTED_TYPE_AUDIT" and
            d["run_id"]==52959955222 and d["job_id"]==163970103484 and
            d["head"]=="469383b0f992b610a0f76d7190b5e61dc4e46d6b" and d["attempt"]==1,
            "Exact original Guard8 quarantine authority")
    require(d["proof_source_invocations"]==d["provider_compiler_invocations"]==
            d["original_endpoint_requests"]==0 and
            d["module"]=="P196.OriginalArithmeticGuard.GrowingOddWitnesses" and
            d["source"]["git_blob"]=="73f5af2991dba808df7ef88795f6bb314deafae5" and
            d["object"]=={"bytes":139400,"git_blob":"75f01f83d113161b6a109ba68f2e3ed6c2f22831",
                "sha256":"5a8f114774d0f84c46fe4e4e344b204b8ed86156e82eaf072229e159e97bb52e"},
            "Exact original proof object; no source replay")
    prior=json.loads(get_blob(d["original_manifest"]))
    batch=json.loads(get_blob(d["batch"]));cache=json.loads(get_blob(d["cache"]))
    inventory=json.loads(get_blob(d["inventory"]));review=json.loads(get_blob(d["root_custody_review"]))
    require(batch["run_id"]==d["run_id"] and batch["head"]==d["head"] and batch["attempt"]==1 and
            batch["manifest"]==d["original_manifest"] and batch["selection"]==d["original_selection"] and
            prior["build_order"][4]==d["original_subject"] and
            d["original_subject"]["source"]==d["source"] and
            d["original_subject"]["module"]==d["module"],"Original Guard8 subject and whole batch")
    require([r["index"] for r in batch["results"]]==[0,1,2,3,4,5] and
            [r["status"] for r in batch["results"]]==["PASS","PASS","PASS","PASS","IMPORT_TYPE_AUDIT_REJECTED","REJECTED"] and
            [r["index"] for r in batch["uninvoked"]]==[6] and
            batch["source_compiler_invocations"]==6 and batch["imported_type_audit_compiler_invocations"]==5 and
            batch["dependency_cache_compiler_invocations"]==batch["restored_provider_compiler_invocations"]==0 and
            [x["fresh"]["index"] for x in cache["verified_new_guard_objects"]]==[0,1,2,3] and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==23,
            "Four original Guard8 qualified admissions; this object remains quarantined")
    require(inventory["original_run"]==d["run_id"] and inventory["original_job"]==d["job_id"] and
            inventory["original_head"]==d["head"] and
            inventory["all_decoded_byte_identities_verified"] is True and
            inventory["all_raw_blobs_published"] is True and
            len(inventory["files"])==inventory["counts"]["files"]==379 and
            sum(x["bytes"] for x in inventory["files"])==3200056 and
            review["status"]=="COMPLETE_FOUR_FULL_PASS_ONE_SOURCE_PASS_TYPE_REJECTED_ONE_SOURCE_REJECTED_ONE_UNINVOKED" and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["fresh_cache"]==d["cache"] and review["checks"]["open_findings"]==0 and
            all(x["pass"] is True for x in review["checks"]["results"]),
            "Root complete original custody with explicit quarantine")
    indexed={x["path"]:x for x in inventory["files"]}
    require(len(indexed)==379 and len(d["evidence_members"])==13,
            "Unique original member paths and thirteen exact quarantine members")
    folder=OUT/"quarantined_guard8_finite21";folder.mkdir(exist_ok=False)
    raw={}
    for row in d["evidence_members"]:
        name=row["path"];pin=row["pin"]
        require(name in indexed and all(indexed[name][k]==pin[k] for k in ("git_blob","bytes","sha256")),
                "Exact quarantine member in original inventory")
        data=get_blob(pin);raw[name]=data
        dest=folder/"original"/name;dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f: f.write(data);f.flush();os.fsync(f.fileno())
    q=json.loads(raw["source_4/QUALIFIED_RECEIPT.json"])
    proof=json.loads(raw["source_4/RECEIPT.json"])
    oldaudit=json.loads(raw["source_4_public_types/RECEIPT.json"])
    consumed=json.loads(raw["source_4/SOURCE_CONSUMED.json"])
    started=json.loads(raw["source_4/PROCESS_STARTED.json"])
    require(q==batch["results"][4] and q["status"]=="IMPORT_TYPE_AUDIT_REJECTED" and
            q["usable_fresh_object"] is False and q["original"]==proof and
            q["imported_type_audit"]==oldaudit and proof["status"]=="PASS" and
            proof["exit_code"]==0 and proof["original_invocations"]==1 and
            proof["dependency_cache_compiler_invocations"]==0 and
            proof["source"]==d["source"] and proof["candidate_object"]==d["object"] and
            oldaudit["status"]=="REJECTED" and oldaudit["exit_code"]==1 and
            oldaudit["public_type_count"]==14 and oldaudit["source"]==d["old_driver"],
            "Preserve proof PASS and rejected imported audit separately")
    require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
            consumed["target"]==d["original_subject"] and consumed["reentry_allowed"] is False and
            started["source"]==d["source"] and started["module"]==d["module"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0,"Exact original one proof entry")
    for name,pin in (("source_4/SOURCE.lean.txt",d["source"]),
                     ("source_4/GrowingOddWitnesses.olean",d["object"]),
                     ("source_4/STDOUT.txt",proof["stdout"]),("source_4/STDERR.txt",proof["stderr"]),
                     ("source_4_public_types/AUDIT.lean.txt",d["old_driver"]),
                     ("source_4_public_types/STDOUT.txt",oldaudit["stdout"]),
                     ("source_4_public_types/STDERR.txt",oldaudit["stderr"])):
        check(raw[name],pin,"Original quarantine member "+name)
    require(raw["source_4/STDERR.txt"]==raw["source_4_public_types/STDERR.txt"]==b"" and
            audits(raw["source_4/STDOUT.txt"].decode("utf-8"),d["original_subject"]["audits"])==
            proof["printed_axioms"],"Original exact eight proof audits and empty stderr")
    require(d["new_driver"]==m["quarantined_public_type_audit"] and
            d["new_driver"]["public_type_count"]==14 and
            d["new_driver"]["audits"]==d["original_subject"]["audits"] and
            d["new_driver"]["source"]["git_blob"]=="f1e3052285a6ec25b76bd9374e7364283ec1819e",
            "Exact corrected full imported-type audit; not an admission")
    dest=imports/(d["module"].replace(".","/")+".olean")
    require(not dest.exists(),"Quarantined module was not already a ready provider")
    dest.parent.mkdir(parents=True,exist_ok=True)
    with dest.open("xb") as f:
        f.write(raw["source_4/GrowingOddWitnesses.olean"]);f.flush();os.fsync(f.fileno())
    dest.chmod(0o444)
    row={"module":d["module"],"source":d["source"],"object":d["object"],
         "status":"QUARANTINED_PENDING_CORRECTED_IMPORTED_TYPE_AUDIT","ready":False,
         "origin":"ORIGINAL_GUARD8_SAME_OBJECT","original_qualified_receipt":q,
         "descriptor":m["guard8_quarantine"],"proof_source_compiler_invocations":0,
         "provider_source_compiler_invocations":0,"original_endpoint_requests":0}
    save(folder/"COPY_RECEIPT.json",row);emit_cloud_files(folder)
    return row
