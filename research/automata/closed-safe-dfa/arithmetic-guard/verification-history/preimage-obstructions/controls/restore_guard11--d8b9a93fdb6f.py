def restore_original_guard11_passes(m,imports,prior_ready):
    d=json.loads(get_blob(m["guard11_restoration"]))
    require(d["schema"]=="P196_ORIGINAL_GUARD12_EXACT_GUARD11_PASS_RESTORATION_V1" and
            d["status"]=="COPY_THREE_ALREADY_QUALIFIED_OBJECTS_WITHOUT_REEXECUTION" and
            d["transport"]=="PUBLISHED_AUTHENTICATED_ORIGINAL_GIT_BLOBS" and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","historical_registry_or_ledger_writes")) and
            d["automatic_retry_allowed"] is False and d["separate_official_object_checker"] is False,
            "Exact three-object copy-only restoration")
    run=d["original_run"]
    require(run=={"run_id":52973407259,"job_id":164014676142,
                  "head":"22b2a71228b5c784eba61789a78d9b4929de6de7","attempt":1},
            "Exact completed Guard11 origin")
    inventory=json.loads(get_blob(d["inventory"]))
    review=json.loads(get_blob(d["root_custody_review"]))
    acceptance=json.loads(get_blob(d["root_acceptance"]))
    require(inventory["schema"]=="P196_ORIGINAL_GUARD11_RAW_INVENTORY_V1" and
            inventory["run"]==run["run_id"] and inventory["job"]==run["job_id"] and
            inventory["head"]==run["head"] and
            inventory["status"]=="ALL_RAW_FILES_HASH_VERIFIED_AND_STORED" and
            len(inventory["files"])==inventory["counts"]["files"]==496 and
            sum(x["bytes"] for x in inventory["files"])==inventory["counts"]["bytes"]==4220796,
            "Complete authenticated original496-member custody")
    require(review["schema"]=="P196_ROOT_GUARD11_ACTUAL_REVIEW_V1" and
            review["status"]=="PASS" and review["run"]==run["run_id"] and review["head"]==run["head"] and
            review["inventory"]==d["inventory"] and review["batch"]==d["batch"] and
            review["cache"]==d["cache"] and review["counts"]["findings"]==0 and
            review["counts"]["comparisons"]==len(review["checks"])==76 and
            all(x["pass"] is True for x in review["checks"]) and
            all(review["counts"][k]==v for k,v in {
                "new_source_audits":25,"new_public_types":30,"new_objects":3,"qualified_objects":37,
                "qualified_object_bytes":35934504,"qualified_source_audits":375,"qualified_public_types":323}.items()) and
            acceptance["schema"]=="P196_ORIGINAL_GUARD11_ACCEPTED_OBJECTS_V1" and
            acceptance["status"]=="THREE_QUALIFIED_ORIGINAL_OBJECTS" and
            acceptance["root_review"]==d["root_custody_review"] and
            acceptance["inventory"]==d["inventory"] and acceptance["batch"]==d["batch"] and
            acceptance["cache"]==d["cache"] and acceptance["provider_or_source_replay"]==0 and
            acceptance["counts"]=={"new_objects":3,"total_qualified_objects":37,
                "total_qualified_bytes":35934504,"total_source_audits":375,"total_public_types":323} and
            len(acceptance["accepted"])==3,
            "Root exact custody and three qualified admissions")
    indexed={x["path"]:{k:x[k] for k in ("git_blob","bytes","sha256")} for x in inventory["files"]}
    require(len(indexed)==496,"Unique original member paths")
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
            "Exact executed Guard11 control identities")
    require(b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
            b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
            [r["index"] for r in b["results"]]==[0,1,2] and
            [r["status"] for r in b["results"]]==["PASS","PASS","PASS"] and
            b["uninvoked"]==[] and
            b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==3 and
            b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==0 and
            b["prior_fresh_objects_copied"]==34 and b["prior_passed_type_audit_reexecutions"]==0 and
            b["imported_type_audit_compiler_invocations"]==3 and
            cache["copied_dependency_count"]==len(cache["restored_rows"])==34 and
            cache["rows"]==[] and len(cache["verified_new_guard_objects"])==3,
            "Preserved actual Guard11 three qualified source and imported-type passes")
    require(original["runtime"]==m["runtime"] and original["limits"]==m["limits"] and
            all(original[k]==m[k]==p for k,p in d["prior_restorations"].items()),
            "Same runtime, limits and prior copied-cache descriptors")
    ready=dict(prior_ready);restored=[]
    require(len(ready)==34 and len(d["rows"])==3 and
            [x["restored_index"] for x in d["rows"]]==[34,35,36] and
            [x["index"] for x in d["rows"]]==[0,1,2] and
            [x["module"] for x in d["rows"]]==["P196.OriginalArithmeticGuard.OddNearFullAllParity",
                "P196.OriginalArithmeticGuard.EvenCollarFamily",
                "P196.OriginalArithmeticGuard.CanonicalGrowingEntry"],
            "Exact three suppliers after thirty-four prior objects")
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
                row["audits"]==row["ordered_declarations"]==row["original_target"]["audits"] and
                row["source_audits"]==proof["printed_axioms"] and
                row["public_types"]["status"]=="PASS" and
                row["public_types"]["source"]==row["type_descriptor"]["source"] and
                row["public_types"]["count"]==row["imported_public_type_count"] and
                row["public_types"]["audits"]==audit["printed_axioms"],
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
        index=row["index"]
        require(row["kind"]=="ORIGINAL_GUARD11_FRESH_OBJECT" and
                row["original_target"]==original["build_order"][index] and
                qualified==next(x for x in b["results"] if x["index"]==index) and
                qualified["status"]=="PASS" and qualified["usable_fresh_object"] is True and
                qualified["original"]==proof and qualified["imported_type_audit"]==audit and
                row["evidence"]["qualified_receipt"]["pin"]==row["qualified_receipt"] and
                row["type_descriptor"]==original["new_source_public_type_audits"][index] and
                cache["verified_new_guard_objects"][position]=={"module":row["module"],"fresh":{
                    "index":index,"source":row["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD11_SOURCE_BUILD"}},
                "Exact original Guard11 source, type and object PASS joins")
        require(row["evidence_kind"]==qualified["evidence_kind"]==row["original_target"]["evidence_kind"]==
                    "LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Exact original theorem and definition qualification retained")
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
                  **{"type_"+k:v for k,v in typed.items()}}
        for kind,data in evidence.items():
            (folder/("ORIGINAL_"+kind.upper()+".txt")).write_bytes(data)
        record={"module":row["module"],"source":row["source"],"object":row["object"],
                "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","original_run":run,
                "evidence_kind":row["evidence_kind"],
                "original_source_run":row.get("source_origin_run",run["run_id"]),
                "original_receipt":row["receipt"],"qualified_receipt":row["qualified_receipt"],
                "imported_type_receipt":row["imported_type_receipt"],"original_inventory":d["inventory"],
                "source_compiler_invocations":0,"provider_compiler_invocations":0,
                "imported_type_audit_invocations":0,"original_endpoint_requests":0,
                "historical_registry_or_ledger_writes":0}
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder);restored.append(record)
        ready[row["module"]]={"source":row["source"],"object":row["object"],
                              "index":row["restored_index"],"origin":row["kind"]+"_COPIED"}
    require(len(ready)==37 and len(restored)==3 and
            sum(r["object"]["bytes"] for r in restored)==1764928 and
            sum(r["object"]["bytes"] for r in ready.values())==35934504 and
            sum(r["source_audit_count"] for r in d["rows"])==25 and
            sum(r["imported_public_type_count"] for r in d["rows"])==30,
            "Thirty-seven exact copied provider objects and retained passed audits")
    save(OUT/"RESTORED_GUARD11_CACHE.json",{"status":"THREE_GUARD11_QUALIFIED_OBJECTS_RESTORED",
        "descriptor":m["guard11_restoration"],"rows":restored,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "historical_registry_or_ledger_writes":0})
    return ready,restored
