def restore_original_guard14_quarantine(m,imports):
    d=json.loads(get_blob(m["guard14_quarantine"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD15_QUARANTINED_GUARD14_OBJECT_V1" and
            d["status"]=="COPY_ORIGINAL_OBJECT_THEN_REQUIRE_FRESH_IMPORTED_TYPE_AUDIT" and
            d["run_id"]==52989664476 and d["job_id"]==164068783865 and
            d["head"]=="036ded3ca8fa54f2d9a86531f2096f8174026b45" and d["attempt"]==1,
            "Exact original Guard14 quarantine authority")
    require(d["proof_source_invocations"]==d["provider_compiler_invocations"]==
            d["original_endpoint_requests"]==0 and
            d["module"]=="P196.OriginalArithmeticGuard.SaturatedCanonicalReturn" and
            d["source"]["git_blob"]=="605f5a0550e698eeb8367b0f5dfa1d92df4f56d4" and
            d["object"]=={"bytes":147528,"git_blob":"9f04b6e177a1449b512df0d4365f5df54f4f53b5",
                "sha256":"ffbe9cc9a25646e33880ce72fc59e513152c0fbb29e40270a46e5e0af6a8aeb3"},
            "Exact original proof object; no source replay")
    prior=json.loads(get_blob(d["original_manifest"]))
    batch=json.loads(get_blob(d["batch"]));cache=json.loads(get_blob(d["cache"]))
    inventory=json.loads(get_blob(d["inventory"]));review=json.loads(get_blob(d["root_custody_review"]))
    held=json.loads(get_blob(d["root_held_custody"]));acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(batch["run_id"]==d["run_id"] and batch["head"]==d["head"] and batch["attempt"]==1 and
            batch["manifest"]==d["original_manifest"] and batch["selection"]==d["original_selection"] and
            prior["build_order"][5]==d["original_subject"] and
            d["original_subject"]["source"]==d["source"] and
            d["original_subject"]["module"]==d["module"],"Original Guard14 subject and whole batch")
    require([r["index"] for r in batch["results"]]==list(range(9)) and
            [r["status"] for r in batch["results"]]==["PASS","PASS","PASS","PASS","PASS",
                "IMPORT_TYPE_AUDIT_REJECTED","PASS","PASS","PASS"] and
            batch["uninvoked"]==[] and
            batch["source_compiler_invocations"]==batch["imported_type_audit_compiler_invocations"]==9 and
            batch["dependency_cache_compiler_invocations"]==batch["restored_provider_compiler_invocations"]==0 and
            [x["fresh"]["index"] for x in cache["verified_new_guard_objects"]]==[0,1,2,3,4,6,7,8] and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==45,
            "Eight original Guard14 qualified admissions; this object remains quarantined")
    require(inventory["schema"]=="P196_ROOT494839_GUARD14_ORIGINAL_STREAM_INVENTORY_V1" and
            inventory["run_id"]==d["run_id"] and inventory["job_id"]==d["job_id"] and
            inventory["head"]==d["head"] and
            inventory["original_endpoint_acquisitions"]=={"metadata":1,"job_log":1,"artifacts_metadata":1} and
            inventory["original_run_reexecutions"]==0 and
            len(inventory["files"])==inventory["file_count"]==725 and inventory["chunk_count"]==860 and
            sum(x["bytes"] for x in inventory["files"])==inventory["raw_bytes"]==6771878 and
            review["schema"]=="P196_ROOT494839_GUARD14_NATIVE_REVIEW_V1" and
            review["findings"]==[] and review["comparisons"]==len(review["checks"])==284 and
            all(x["pass"] is True for x in review["checks"]) and
            review["held_import_type_modules"]==[d["module"]] and
            held["schema"]=="P196_ROOT494839_GUARD14_HELD_RESTART_CUSTODY_V1" and
            held["status"]=="ORIGINAL_SOURCE_PASS_TYPE_AUDIT_REJECTED_PENDING_AUDIT_ONLY_REPAIR" and
            all(held[k]==d[{"root_review":"root_custody_review"}.get(k,k)]
                for k in ("root_review","inventory","batch","cache")) and
            held["original"]==d["original_held_record"] and
            held["original"]["module"]==d["module"] and held["original"]["source"]==d["source"] and
            held["original"]["object"]==d["object"] and
            acceptance["root_review"]==d["root_custody_review"] and
            acceptance["inventory"]==d["inventory"] and acceptance["batch"]==d["batch"] and
            acceptance["cache"]==d["cache"] and acceptance["held"]==[held["original"]] and
            all(r["module"]!=d["module"] for r in acceptance["accepted"]),
            "Root complete original custody with explicit held-object exclusion")
    indexed={x["path"]:x for x in inventory["files"]}
    require(len(indexed)==725 and len(d["evidence_members"])==13,
            "Unique original member paths and thirteen exact quarantine members")
    folder=OUT/"quarantined_guard14_restart";folder.mkdir(exist_ok=False)
    raw={}
    for row in d["evidence_members"]:
        name=row["path"];pin=row["pin"]
        require(name in indexed and all(indexed[name][k]==pin[k] for k in ("git_blob","bytes","sha256")),
                "Exact quarantine member in original inventory")
        data=get_blob(pin);raw[name]=data
        dest=folder/"original"/name;dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f: f.write(data);f.flush();os.fsync(f.fileno())
    q=json.loads(raw["source_5/QUALIFIED_RECEIPT.json"])
    proof=json.loads(raw["source_5/RECEIPT.json"])
    oldaudit=json.loads(raw["source_5_public_types/RECEIPT.json"])
    consumed=json.loads(raw["source_5/SOURCE_CONSUMED.json"])
    started=json.loads(raw["source_5/PROCESS_STARTED.json"])
    require(q==batch["results"][5] and q["status"]=="IMPORT_TYPE_AUDIT_REJECTED" and
            q["usable_fresh_object"] is False and q["original"]==proof and
            q["imported_type_audit"]==oldaudit and proof["status"]=="PASS" and
            proof["exit_code"]==0 and proof["original_invocations"]==1 and
            proof["dependency_cache_compiler_invocations"]==0 and
            proof["limits"]==m["limits"] and oldaudit["limits"]==m["limits"] and
            proof["source"]==d["source"] and proof["candidate_object"]==d["object"] and
            oldaudit["status"]=="REJECTED" and oldaudit["exit_code"]==1 and
            oldaudit["public_type_count"]==10 and oldaudit["source"]==d["old_driver"],
            "Preserve proof PASS and rejected imported audit separately")
    require(consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
            consumed["target"]==d["original_subject"] and consumed["reentry_allowed"] is False and
            started["source"]==d["source"] and started["module"]==d["module"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0,"Exact original one proof entry")
    for name,pin in (("source_5/SOURCE.lean.txt",d["source"]),
                     ("source_5/SaturatedCanonicalReturn.olean",d["object"]),
                     ("source_5/STDOUT.txt",proof["stdout"]),("source_5/STDERR.txt",proof["stderr"]),
                     ("source_5_public_types/AUDIT.lean.txt",d["old_driver"]),
                     ("source_5_public_types/STDOUT.txt",oldaudit["stdout"]),
                     ("source_5_public_types/STDERR.txt",oldaudit["stderr"])):
        check(raw[name],pin,"Original quarantine member "+name)
    require(raw["source_5/STDERR.txt"]==raw["source_5_public_types/STDERR.txt"]==b"" and
            audits(raw["source_5/STDOUT.txt"].decode("utf-8"),d["original_subject"]["audits"])==
            proof["printed_axioms"],"Original exact eight proof audits and empty stderr")
    require(d["new_driver"]==m["quarantined_public_type_audit"] and
            d["new_driver"]["public_type_count"]==10 and
            d["new_driver"]["audits"]==d["original_subject"]["audits"] and
            d["new_driver"]["source"]["git_blob"]=="f683a1c4c7a2d3027cd73938a3bdb4b3db093c87",
            "Exact corrected full imported-type audit; not an admission")
    dest=imports/(d["module"].replace(".","/")+".olean")
    require(not dest.exists(),"Quarantined module was not already a ready provider")
    dest.parent.mkdir(parents=True,exist_ok=True)
    with dest.open("xb") as f:
        f.write(raw["source_5/SaturatedCanonicalReturn.olean"]);f.flush();os.fsync(f.fileno())
    dest.chmod(0o444);check(dest.read_bytes(),d["object"],"Copied exact held original object")
    row={"module":d["module"],"source":d["source"],"object":d["object"],
         "status":"QUARANTINED_PENDING_CORRECTED_IMPORTED_TYPE_AUDIT","ready":False,
         "origin":"ORIGINAL_GUARD14_SAME_OBJECT","original_qualified_receipt":q,
         "descriptor":m["guard14_quarantine"],"proof_source_compiler_invocations":0,
         "provider_source_compiler_invocations":0,"original_endpoint_requests":0}
    save(folder/"COPY_RECEIPT.json",row);emit_cloud_files(folder)
    return row
