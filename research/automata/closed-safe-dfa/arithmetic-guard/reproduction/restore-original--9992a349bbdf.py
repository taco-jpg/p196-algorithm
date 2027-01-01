def restore_adopted_guard37(m, imports, ready, restored):
    """Copy the eighteen Root-adopted original37 objects after the literal saved59 restoration."""
    descriptor_raw=get_blob(m["adopted_guard37_descriptor"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_GUARD38_ADOPTED_GUARD37_OBJECT_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS" and d["adoption_bound"] is True,
        "Original37 complete Root adoption must be bound before any added copy")
    parent=d["parent_saved59"]["manifest_bindings"]
    require(set(parent)==set(["restoration_helper","prior_descriptor","saved_carrier_catalog","adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard26_helper","adopted_guard26_descriptor","adopted_guard27_helper","adopted_guard27_descriptor","adopted_guard28_helper","adopted_guard28_descriptor","saved_affine_helper","saved_affine_descriptor","adopted_guard30_helper","adopted_guard30_descriptor","adopted_guard31_helper","adopted_guard31_descriptor","adopted_guard32_helper","adopted_guard32_descriptor","adopted_guard34_helper","adopted_guard34_descriptor","adopted_guard36_helper","adopted_guard36_descriptor"]) and
        all(m[name]==value for name,value in parent.items()) and
        len(ready)==len(restored)==59 and sum(x["object"]["bytes"] for x in restored)==38932776,
        "Exact unchanged59 provider scope before eighteen additive copies")
    raw={name:get_blob(d["authorities"][name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a==d["expected_original_adoption"] and c==d["expected_root_custody"] and
        a["schema"]=="P196_GUARD37_ROOT_ORIGINAL_PARTITION_ADOPTION_V1" and
        a["status"]=="VERIFIED_ORIGINAL_PARTITION_EIGHTEEN_SOURCE_AND_TYPE_ADMISSIONS" and
        a["custody"]==d["authorities"]["custody"] and a["inventory"]==d["authorities"]["inventory"] and
        a["observer_result"]==d["authorities"]["observation"] and
        a["observer_peer"]==d["authorities"]["observer_peer"] and a["findings"]==[] and
        a["comparisons"]==d["observation_comparisons"] and a["comparisons"]>0 and
        a["original_provider_count"]==59 and a["provider_count_after_admission"]==77 and
        a["new_original_object_bytes"]==d["counts"]["added_object_bytes"] and
        len(a["source_and_type_admissions"])==len(a["consumed"])==18 and
        a["rejected_sources"]==a["uninvoked"]==[] and
        [x["index"] for x in a["source_and_type_admissions"]]==list(range(18)) and
        a["consumed"]==d["original_partition"]["consumed"],
        "Exact complete original37 eighteen-admission Root authority")
    require(c["schema"]=="P196_ROOT_ORIGINAL37_AUTHENTICATED_ARCHIVE_CUSTODY_V1" and
        c["status"]=="AUTHENTICATED_COMPLETE_ORIGINAL_BYTES" and
        c["inventory"]==d["authorities"]["inventory"] and
        c["origin"]["run_id"]==a["origin"]["run_id"]==b["run_id"]==53109759010 and
        c["origin"]["job_id"]==a["origin"]["job_id"]==164460838351 and
        c["origin"]["activation_commit"]==a["origin"]["activation_commit"]==b["head"]==
            "cb37a5aeea25109135c4d9b6c822d32f6242cfde" and
        c["origin"]["attempt"]==a["origin"]["attempt"]==b["attempt"]==1 and
        a["origin"]["root_authenticated_original_custody"] is True and
        a["origin"]["complete_output_inventory"] is True and
        c["original_log_acquired"] is False and c["artifact_download_requests"]==1 and
        c["original_endpoint_reacquisitions"]==c["original_run_reexecutions"]==
            c["source_provider_type_reexecutions"]==0 and
        a["original_native_archive_acquisitions"]==0 and a["evidence_recovery_archive_acquisitions"]==1 and
        a["provider_recompilations"]==0 and
        c["archive"]==d["physical_evidence"]["archive"] and
        i["schema"]=="P196_ORIGINAL37_COMPLETE_ZIP_MEMBER_INVENTORY_V1" and
        i["status"]=="COMPLETE_EXACT_ORIGINAL_ARTIFACT_MEMBERS_PRESERVED" and
        {"files":i["file_count"],"raw_bytes":i["total_uncompressed_bytes"]}==
            d["original_inventory_counts"]=={"files":699,"raw_bytes":55270189} and
        i["unique_blob_count"]==d["original_inventory_unique_blobs"]==572 and
        len(i["files"])==699 and i["omissions"]==[] and i["original_decoded_log_acquired"] is False,
        "Exact Root archive custody: one historical evidence recovery, zero current acquisition")
    require(b["schema"]=="P196_ORIGINAL_GUARD37_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD37_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==list(range(18)) and
        all(x["status"]==x["original"]["status"]=="PASS" and x["usable_fresh_object"] is True
            for x in b["results"]) and b["uninvoked"]==[] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==18 and
        b["imported_type_audit_compiler_invocations"]==len(b["imported_type_audit_results"])==18 and
        all(x["status"]=="PASS" for x in b["imported_type_audit_results"]) and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==18 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Eighteen original source/type passes; all59 original restoration rows remain literal")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==len(i["files"]) and
        len(d["providers"])==len(d["original_targets"])==18 and
        d["original_targets"]==json.loads(get_blob(d["original_manifest"]))["build_order"] and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["control_evidence/RUNTIME.json"]==d["authorities"]["runtime"] and
        all(members[x["path"]]==x["pin"] for p in d["providers"] for x in p["original_members"]),
        "Exact original source/object/type member lists")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard37_consumption_snapshot"]==d["authorities"] and
        m["historical_original37_manifest"]==d["original_manifest"] and
        all(b[name]==k[name]==m[name] for name in d["inherited_snapshot_fields"]) and
        m["guard35_pre_entry_snapshot"]==d["historical35_pre_entry_snapshot"] and
        m["adopted_guard37_retention"]==
            [{"path":p["retained_path"],"pin":p["object"]} for p in d["providers"]] and
        k["verified_new_guard_objects"]==[{"module":p["module"],"fresh":{
            "source":p["source"],"object":p["object"],"index":p["original_index"],
            "origin":"ORIGINAL_GUARD37_SOURCE_BUILD"}} for p in d["providers"]],
        "Original37 authority and exact eighteen objects; inherited scopes stay literal")
    evidence_root=OUT/"adopted_guard37_evidence";evidence_root.mkdir(exist_ok=False)
    (evidence_root/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence_root/(name.upper()+".json")).write_bytes(data)
    copies=[]
    for j,p in enumerate(d["providers"]):
        oi=p["original_index"]
        q=select_path(a,p["qualification"]["path"])
        require(p["index"]==59+j and oi==j and q["index"]==oi and
            len(ready)==len(restored)==59+j and p["module"]==d["original_targets"][j]["module"] and
            p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
            p["qualification"]["document"]==d["authorities"]["adoption"] and
            p["qualification"]["path"]==["source_and_type_admissions",j] and
            digest(q)==p["qualification"]["whole_row_digest"] and
            all(q[name]==p[name] for name in ("module","source","object","driver")) and
            q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
            q["public_types"]==p["public_type_count"]==d["original_targets"][j]["public_type_count"] and
            q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
            p["ordered_audits"]==d["original_targets"][j]["audits"] and p["kind"]=="ORIGINAL_GUARD37_SOURCE_AND_TYPES_PASS" and
            p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
            q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
            "Same admitted source/object and exact original full types and ordered audits")
        evidence_raw={name:get_blob(pin) for name,pin in p["evidence"].items()}
        consumed=json.loads(evidence_raw["consumed"]);started=json.loads(evidence_raw["started"])
        original=json.loads(evidence_raw["source_receipt"]);qualified=json.loads(evidence_raw["qualified_receipt"])
        audit=json.loads(evidence_raw["type_receipt"]);entry=json.loads(evidence_raw["type_entry"])
        require(consumed["target"]==d["original_targets"][j] and
            consumed["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and consumed["reentry_allowed"] is False and
            consumed["unknown_outcome_requires_preservation"] is True and
            started["module"]==p["module"] and started["source"]==p["source"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0 and started["pid"]>0 and
            qualified==next(row for row in b["results"] if row["index"]==oi) and qualified["module"]==p["module"] and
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
            audit==b["imported_type_audit_results"][j] and
            audit["schema"]=="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1" and
            audit["status"]=="PASS" and audit["exit_code"]==0 and audit["source"]==p["driver"] and
            audit["public_type_count"]==p["public_type_count"] and audit["structure_field_count"]==0 and
            audit["limits"]==m["limits"] and
            audit["accepted_provider_source_invocations"]==audit["original_subject_proof_recompilations"]==0 and
            entry["schema"]=="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1" and
            entry["source"]==p["driver"] and entry["command"]==audit["command"] and
            entry["limits"]==m["limits"] and entry["automatic_retry_allowed"] is False,
            "Original source and exact imported types; no current replay")
        source=get_blob(p["source"]);driver=get_blob(p["driver"])
        require(imports_of(source)==p["imports"] and imports_of(driver)==[p["module"]] and
            p["source"]==d["original_targets"][j]["source"] and
            p["driver"]==d["original_targets"][j]["public_type_audit"]["source"] and
            d["original_targets"][j]["public_type_count"]==p["public_type_count"],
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
        require(p["retained_path"]=="saved_guard37/"+p["module"].split(".")[-1]+".olean" and
            p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
            m["adopted_guard37_retention"][j]=={"path":p["retained_path"],"pin":p["object"]} and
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
        record={"index":59+j,"module":p["module"],"source":p["source"],"object":p["object"],
            "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":p["qualification"]["document"],
                "path":p["qualification"]["path"]},
            "original_qualification_digest":p["qualification"]["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"original_public_types":p["public_type_count"],
            "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
            "original_qualified_receipt":p["evidence"]["qualified_receipt"],
            "retained_and_fully_emitted":m["adopted_guard37_retention"][j],
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(59+j));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record)
        evidence=evidence_root/("source_"+str(oi));evidence.mkdir(exist_ok=False)
        for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
        (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
        emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
        require(p["retained_path"] in EMITTED_CLOUD_FILES and
            p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
            "Admitted saved object fully emitted without widening the38-only omission scope")
        ready[p["module"]]={"source":p["source"],"object":p["object"],"index":59+j,
            "origin":"ORIGINAL_GUARD37_ADMITTED_OBJECT_COPIED"}
        restored.append(record)
        copies.append(record)
    require(len(ready)==len(restored)==77 and
        sum(x["object"]["bytes"] for x in restored)==d["counts"]["total_object_bytes"] and
        d["counts"]["added_original_objects"]==18 and d["counts"]["added_object_bytes"]==sum(p["object"]["bytes"] for p in d["providers"]) and
        d["counts"]["total_qualified_objects"]==77 and d["counts"]["total_object_bytes"]==38932776+d["counts"]["added_object_bytes"] and
        d["counts"]["new_full_public_type_credit"]==0,
        "Exactly77 saved providers; no prior compiler or type invocation")
    emit_cloud_files(evidence_root)
    result={"schema":"P196_GUARD38_ADOPTED_GUARD37_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard37_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":copies,
        "retained_and_fully_emitted":m["adopted_guard37_retention"],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD37.json",result)
    return result

