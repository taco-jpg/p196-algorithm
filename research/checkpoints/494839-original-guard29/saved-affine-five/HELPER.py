def restore_saved_affine(m, imports, ready, restored):
    """Copy five already-qualified affine artifacts; no build or archive action."""
    descriptor_raw=get_blob(m["saved_affine_descriptor"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_GUARD29_SAVED_AFFINE_FIVE_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_GIT_COPY_ONLY" and len(ready)==len(restored)==42 and
        sum(r["object"]["bytes"] for r in restored)==32173088,"Exact saved42 precondition")
    raw={name:get_blob(pin) for name,pin in d["authorities"].items()}
    a,c,i,v,r,rt=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","verification","original_result","runtime"))
    require(a["schema"]=="P196_AFFINE_RESTORATION_ROOT_ARTIFACT_ADOPTION_V1" and
        a["status"]=="FOUR_EXACT_ORIGINAL_COPIES_AND_ONE_FRESH_DEPENDENCY_ARTIFACT_READY" and
        a["comparisons"]==v["comparisons"]==203 and a["findings"]==v["findings"]==[] and
        a["custody"]==d["authorities"]["custody"] and a["verification"]==d["authorities"]["verification"] and
        a["provider_count"]==len(a["providers"])==5 and a["object_bytes"]==2079136 and
        a["new_mathematical_credit"]==a["new_full_type_credit"]==0 and
        m["saved_affine_snapshot"]==d["authorities"],"Exact original artifact adoption")
    require(c["run_id"]==53064314278 and c["job_id"]==164316522205 and c["attempt"]==1 and
        c["status"]=="completed" and c["conclusion"]=="success" and
        c["inventory"]==d["authorities"]["inventory"] and c["actual_result"]==d["authorities"]["original_result"] and
        c["original_run_reexecutions"]==c["output_zip_downloads"]==c["original_history_metadata_requeries"]==0 and
        c["original_history_zip_acquisitions"]==1 and
        r["status"]=="FOUR_ORIGINAL_COPIES_AND_FRESH_GUARDS_ARTIFACT_READY" and
        r["original_archive_acquisitions"]==r["unchanged_guards_source_invocations"]==r["fresh_guards_import_audit_attempts"]==1 and
        r["copied_provider_source_type_invocations"]==r["new_mathematical_credit"]==r["new_full_public_type_credit"]==0,
        "Historical restoration counts retained; no current acquisition or build")
    require(rt["archive"]==m["runtime"]["archive"] and rt["executable"]==m["runtime"]["executable"] and
        rt["hydration_receipt"]==m["runtime"]["hydration_pin"] and rt["version_probe_invocations"]==0,
        "Same official Lean4.19 runtime")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(i["counts"]=={"files":52,"chunks":304,"raw_bytes":9096047,"binary_files":6} and
        i["published_unique_blobs"]==50 and len(members)==52 and i["all_selected_and_fresh_object_bytes_saved"] is True,
        "Original complete artifact inventory")
    evidence=OUT/"saved_affine_evidence";evidence.mkdir(exist_ok=False)
    (evidence/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence/(name.upper()+".json")).write_bytes(data)
    guard_raw={}
    for member in d["original_guard_evidence"]:
        require(members[member["path"]]==member["pin"],"Original Guards evidence identity")
        data=get_blob(member["pin"]);guard_raw[member["path"]]=data
        path=evidence/"original_guards"/member["path"];path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(data)
    source_receipt=json.loads(guard_raw["source_0/RECEIPT.json"])
    audit=json.loads(guard_raw["fresh_guards_audit/RECEIPT.json"]);g=a["providers"][4]
    require(source_receipt==r["fresh_guards"]["source_build_receipt"] and
        audit==r["fresh_guards"]["named_artifact_audit"] and
        source_receipt["status"]==audit["status"]=="PASS" and source_receipt["exit_code"]==audit["exit_code"]==0 and
        source_receipt["role"]=="dependency_cache_rebuild" and source_receipt["candidate_object"]==g["object"] and
        source_receipt["source"]==g["source"] and audit["public_type_count"]==0 and
        g["original_object_identity"] is None and g["fresh_object_original_key_equality_claimed"] is False,
        "Already-built Guards artifact; no original missing-object equality or full-type credit")
    for prefix,receipt in (("source_0",source_receipt),("fresh_guards_audit",audit)):
        for stream in ("stdout","stderr"):
            data=guard_raw[prefix+"/"+stream.upper()+".txt"]
            require(len(data)==receipt[stream]["bytes"] and sha(data)==receipt[stream]["sha256"],"Original artifact streams")
    require(audits((guard_raw["fresh_guards_audit/STDOUT.txt"]+guard_raw["fresh_guards_audit/STDERR.txt"]).decode("utf-8"),
        g["named_audits"])==audit["printed_axioms"],"Original five named audit reports")
    copies=[]
    for j,p in enumerate(d["providers"]):
        q=a["providers"][j]
        canonical=(json.dumps(q,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        require(p["index"]==42+j and p["module"] not in ready and
            all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and p["original_row"]==q and
            all(p[n]==q[n] for n in ("module","source","object","imports","kind")) and
            p["qualification"]["document"]==d["authorities"]["adoption"] and p["qualification"]["path"]==["providers",j] and
            p["qualification"]["whole_row_digest"]=={"git_blob":blobsha(canonical),"bytes":len(canonical),"sha256":sha(canonical)} and
            q["original_scope_unchanged"] is True and q["new_mathematical_credit"]==q["new_full_type_credit"]==0,
            "Exact affine provider row and original scope")
        for member in (p["original_source_member"],p["original_object_member"]):
            require(members[member["path"]]==member["pin"],"Original source and object membership")
        if j<4:
            old=r["original_copies"][j]
            require(old["module"]==q["module"] and old["source"]==q["source"] and old["object"]==q["object"] and
                old["status"]=="EXACT_ORIGINAL_OBJECT_COPIED" and old["source_or_type_invocations"]==0 and
                old["recomputed_key"]==q["original_accepted_key"]==q["recomputed_original_key"],
                "Four original accepted byte and key identities")
        source=get_blob(p["source"]);obj=get_blob(p["object"])
        require(imports_of(source)==p["imports"] and
            p["retained_path"]=="saved_affine/"+p["module"].replace(".","/")+".olean" and
            p["source_retained_path"]=="saved_affine/"+p["module"].replace(".","/")+".lean.txt" and
            p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,"Full affine bytes outside old38 omissions")
        dest=imports/(p["module"].replace(".","/")+".olean");retained=OUT/p["retained_path"]
        require(not dest.exists() and not retained.exists(),"Never replace installed providers")
        for path in (dest,retained):
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as stream:
                stream.write(obj);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444);check(path.read_bytes(),p["object"],"Copied affine object")
        (OUT/p["source_retained_path"]).write_bytes(source)
        record={"index":42+j,"module":p["module"],"source":p["source"],"object":p["object"],
            "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":p["qualification"]["document"],"path":p["qualification"]["path"]},
            "original_qualification_digest":p["qualification"]["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"retained_and_fully_emitted":{"path":p["retained_path"],"pin":p["object"]},
            "new_full_public_type_credit":0,"new_mathematical_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,"new_external_archive_acquisitions":0,
            "original_endpoint_requests":0,"old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(42+j));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
        ready[p["module"]]={"source":p["source"],"object":p["object"],"index":42+j,
            "origin":"SEPARATELY_ADMITTED_AFFINE_ARTIFACT_COPIED"}
        restored.append(record);copies.append(record)
    emit_cloud_files(evidence);emit_cloud_files(OUT/"saved_affine")
    require(all(p["retained_path"] in EMITTED_CLOUD_FILES and p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES
        for p in d["providers"]) and len(ready)==len(restored)==47 and
        sum(p["object"]["bytes"] for p in restored)==34252224,"Exactly47 providers; all five affine objects fully emitted")
    result={"schema":"P196_GUARD29_SAVED_AFFINE_COPY_RESULT_V1","status":"COMPLETE_EXACT_COPY_ONLY",
        "descriptor":m["saved_affine_descriptor"],"original_adoption":d["authorities"]["adoption"],
        "copies":copies,"counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_SAVED_AFFINE.json",result)
    return result
