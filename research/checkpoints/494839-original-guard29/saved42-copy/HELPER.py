def restore_adopted_guard28(m, imports, ready, restored):
    """Append one already-qualified object; preserve the literal saved41 restoration."""
    descriptor_raw=get_blob(m["adopted_guard28_descriptor"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_GUARD29_ADOPTED_GUARD28_PHYSICALPROFILESUCCESSOR_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECT" and
        d["parent_saved41"]["descriptor"]==m["prior_descriptor"] and
        d["parent_saved41"]["catalogue"]==m["saved_carrier_catalog"] and
        d["parent_saved41"]["helper"]==m["restoration_helper"] and
        d["parent_saved41"]["added_guard25_descriptor"]==m["adopted_guard25_descriptor"] and
        d["parent_saved41"]["added_guard25_helper"]==m["adopted_guard25_helper"] and
        d["parent_saved41"]["added_guard26_descriptor"]==m["adopted_guard26_descriptor"] and
        d["parent_saved41"]["added_guard26_helper"]==m["adopted_guard26_helper"] and
        d["parent_saved41"]["added_guard27_descriptor"]==m["adopted_guard27_descriptor"] and
        d["parent_saved41"]["added_guard27_helper"]==m["adopted_guard27_helper"] and
        len(ready)==len(restored)==41 and
        sum(r["object"]["bytes"] for r in restored)==31745776,
        "Exact original saved41 scope before one additive copy")
    raw={k:get_blob(d["authorities"][k]) for k in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    p=d["provider"];q=select_path(a,p["qualification"]["path"])
    def pin3(x): return {name:x[name] for name in ("git_blob","bytes","sha256")}
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_ORIGINAL_GUARD28_ROOT_ADOPTION_V1" and
        a["status"]=="EXACT_ORIGINAL_PARTITION_ADOPTED" and
        a["custody"]==d["authorities"]["custody"] and
        a["observer_result"]==d["authorities"]["observation"] and
        a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==980 and a["findings"]==[] and
        a["original_provider_count"]==41 and a["provider_count_after_admission"]==42 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        len(a["source_and_type_admissions"])==1 and
        len(a["rejected_sources"])==1 and len(a["consumed"])==2 and len(a["uninvoked"])==4 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original28 complete mixed partition and exact admission")
    require(c["schema"]=="P196_ORIGINAL_GUARD28_ROOT_CUSTODY_V1" and
        c["original_inventory"]==d["authorities"]["inventory"] and
        c["original_run"]["run_id"]==q["original_run"]["run_id"]==b["run_id"] and
        c["original_run"]["job_id"]==q["original_run"]["job_id"] and
        c["original_run"]["head"]==q["original_run"]["head"]==b["head"] and
        c["original_run"]["attempt"]==q["original_run"]["attempt"]==1 and
        c["original_run"]["status"]=="completed" and c["original_run"]["conclusion"]=="failure" and
        c["original_run_reexecutions"]==c["original_endpoint_reacquisitions"]==0 and
        c["source_provider_type_reexecutions"]==c["external_archive_acquisitions_in_guard28"]==0 and
        i["counts"]=={"files":149,"chunks":290,"raw_bytes":6848306,"binary_files":5} and
        i["published_unique_blobs"]==138 and len(i["files"])==149,
        "Exact saved original28 custody; terminal failure remains explicit")
    require(b["schema"]=="P196_ORIGINAL_GUARD28_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD28_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1] and
        [x["status"] for x in b["results"]]==["PASS","REJECTED"] and
        [x["index"] for x in b["uninvoked"]]==list(range(2,6)) and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==2 and
        b["imported_type_audit_compiler_invocations"]==1 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==1 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original28 admits source0 only; original41 qualification rows are literal")
    require(p["index"]==41 and p["module"]=="P196.CarrySwitchPhysicalProfileSuccessor" and
        p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
        p["qualification"]["document"]==d["authorities"]["adoption"] and
        p["qualification"]["path"]==["source_and_type_admissions",0] and
        digest(q)==p["qualification"]["whole_row_digest"] and
        all(q[name]==p[name] for name in ("module","source","object","driver")) and
        q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
        q["public_types"]==p["public_type_count"]==18 and
        q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
        len(p["ordered_audits"])==4 and p["kind"]=="ORIGINAL_GUARD28_SOURCE_AND_TYPES_PASS" and
        p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
        q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
        "Same admitted source/object, 18 original types and four ordered audits")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==149 and all(members[x["path"]]==x["pin"] for x in p["original_members"]) and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["source_0/CarrySwitchPhysicalProfileSuccessor.olean"]==p["object"],
        "Complete original member identities, including original source and audit objects")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard28_consumption_snapshot"]==d["authorities"] and
        b["guard23_snapshot"]==m["guard23_snapshot"] and
        b["guard24_consumption_snapshot"]==m["guard24_consumption_snapshot"] and
        k["guard23_snapshot"]==b["guard23_snapshot"] and
        k["guard24_consumption_snapshot"]==b["guard24_consumption_snapshot"] and
        b["guard25_consumption_snapshot"]==m["guard25_consumption_snapshot"] and
        k["guard25_consumption_snapshot"]==b["guard25_consumption_snapshot"] and
        b["guard26_consumption_snapshot"]==m["guard26_consumption_snapshot"] and
        k["guard26_consumption_snapshot"]==b["guard26_consumption_snapshot"] and
        b["guard27_consumption_snapshot"]==m["guard27_consumption_snapshot"] and
        k["guard27_consumption_snapshot"]==b["guard27_consumption_snapshot"],
        "Separate latest27 consumption and literal earlier authority anchors")
    evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
    consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
    original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
    audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
    require(consumed["target"]==d["original_target"] and
        consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
        consumed["unknown_outcome_requires_preservation"] is True and
        started["module"]==p["module"] and started["source"]==p["source"] and
        started["new_guard_source_compiler_invocations"]==1 and
        started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
        qualified==b["results"][0] and qualified["module"]==p["module"] and
        qualified["source"]==p["source"] and qualified["status"]=="PASS" and
        qualified["usable_fresh_object"] is True and qualified["original"]==original and
        qualified["imported_type_audit"]==audit,
        "Original entered source and qualified PASS")
    require(original["schema"]=="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1" and
        original["status"]=="PASS" and original["exit_code"]==0 and original["source"]==p["source"] and
        original["candidate_object"]==p["object"] and original["adoptable_object"] is True and
        original["original_invocations"]==original["new_guard_source_compiler_invocations"]==1 and
        original["dependency_cache_compiler_invocations"]==0 and original["limits"]==m["limits"] and
        original["historical_object_reused"] is False and
        audit==b["imported_type_audit_results"][0] and
        audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
        audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
        audit["public_type_count"]==18 and audit["structure_field_count"]==0 and
        audit["limits"]==m["limits"] and
        audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
        entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
        entry["source"]==p["driver"] and entry["command"]==audit["command"] and
        entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
        "Original source and exact imported types; no current replay")
    source=get_blob(p["source"]);driver=get_blob(p["driver"])
    require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
        p["source"]==d["original_target"]["source"] and
        p["driver"]==d["original_target"]["public_type_audit"]["source"] and
        d["original_target"]["public_type_count"]==18,
        "Exact originally compiled source and complete imported driver")
    for label,receipt in (("source",original),("type",audit)):
        out=evidence_raw[label+"_stdout"];err=evidence_raw[label+"_stderr"]
        require(len(out)==receipt["stdout"]["bytes"] and sha(out)==receipt["stdout"]["sha256"] and
            len(err)==receipt["stderr"]["bytes"] and sha(err)==receipt["stderr"]["sha256"],
            "Exact original stream identities")
        if "git_blob" in receipt["stdout"]: check(out,receipt["stdout"],"Original audit stdout")
        if "git_blob" in receipt["stderr"]: check(err,receipt["stderr"],"Original audit stderr")
        require(audits(out.decode("utf-8")+err.decode("utf-8"),p["ordered_audits"])==
            receipt["printed_axioms"],"Original exact ordered clean axiom reports")
    require(k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
        "source":p["source"],"object":p["object"],"index":0,"origin":"ORIGINAL_GUARD28_SOURCE_BUILD"}}],
        "Only original28 accepted object is reused")
    require(p["retained_path"]=="saved_guard28/CarrySwitchPhysicalProfileSuccessor.olean" and
        p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
        m["adopted_guard28_retention"]=={"path":p["retained_path"],"pin":p["object"]} and
        p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST,
        "Added saved object remains artifact-retained and fully emitted")
    obj=get_blob(p["object"])
    dest=imports/(p["module"].replace(".","/")+".olean")
    require(not dest.exists(),"Never replace an installed provider")
    retained=OUT/p["retained_path"]
    for path in (dest,retained):
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open("xb") as stream:
            stream.write(obj);stream.flush();os.fsync(stream.fileno())
        path.chmod(0o444);check(path.read_bytes(),p["object"],"Exact copied admitted object")
    record={"index":41,"module":p["module"],"source":p["source"],"object":p["object"],
        "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
        "original_qualification_locator":{"document":p["qualification"]["document"],
            "path":p["qualification"]["path"]},
        "original_qualification_digest":p["qualification"]["whole_row_digest"],
        "original_qualification_scope_unchanged":True,"original_public_types":18,
        "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
        "original_qualified_receipt":p["evidence"]["qualified_receipt"],
        "retained_and_fully_emitted":m["adopted_guard28_retention"],
        "new_full_public_type_credit":0,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
        "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
    folder=OUT/"restored_41";folder.mkdir(exist_ok=False)
    save(folder/"RESTORE_RECEIPT.json",record)
    evidence=OUT/"adopted_guard28_evidence";evidence.mkdir(exist_ok=False)
    (evidence/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence/(name.upper()+".json")).write_bytes(data)
    for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
    (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
    emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
    require(p["retained_path"] in EMITTED_CLOUD_FILES and
        p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
        "Admitted saved object fully emitted without widening the38-only omission scope")
    ready[p["module"]]={"source":p["source"],"object":p["object"],"index":41,
        "origin":"ORIGINAL_GUARD28_ADMITTED_OBJECT_COPIED"}
    restored.append(record)
    require(len(ready)==len(restored)==42 and
        sum(x["object"]["bytes"] for x in restored)==32173088,
        "Exactly42 saved providers; no prior compiler or type invocation")
    result={"schema":"P196_GUARD29_ADOPTED_GUARD28_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard28_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":[record],
        "retained_and_fully_emitted":[m["adopted_guard28_retention"]],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD28.json",result)
    return result

