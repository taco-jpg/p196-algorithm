def restore_saved38(m, imports):
    import zlib
    global PRIOR_CARRIER_ALLOWLIST, PRIOR_CARRIER_CATALOG_PIN
    def pin3(p): return {k:p[k] for k in ("git_blob","bytes","sha256")}
    def digest(value):
        raw=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(raw),"bytes":len(raw),"sha256":sha(raw)}
    descriptor_raw=get_blob(m["prior_descriptor"]);d=json.loads(descriptor_raw)
    catalogue_raw=get_blob(m["saved_carrier_catalog"]);catalogue=json.loads(catalogue_raw)
    cache_raw=get_blob(d["authorities"]["guard23_cache"]);cache=json.loads(cache_raw)
    adoption_raw=get_blob(d["authorities"]["guard23_adoption"]);adoption=json.loads(adoption_raw)
    inventory_raw=get_blob(d["authorities"]["guard23_inventory"]);inventory=json.loads(inventory_raw)
    custody_raw=get_blob(d["authorities"]["guard23_custody"]);custody=json.loads(custody_raw)
    batch_raw=get_blob(d["authorities"]["guard23_batch"]);batch=json.loads(batch_raw)
    cloud_raw=get_blob(d["authorities"]["guard23_cloud_inventory"]);cloud=json.loads(cloud_raw)
    copy_raw=get_blob(d["authorities"]["guard23_copy1_result"]);copy=json.loads(copy_raw)
    require(d["schema"]=="P196_GUARD24_SAVED38_PRIOR_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_COPY_ONLY_SAVED_OBJECTS" and
        len(d["saved_git_providers"])==38 and d["counts"]==
            {"providers":38,"native":13,"external":25,"object_bytes":29677440,"payload_bytes":20377817,
             "raw":37,"bounded_zlib":1,"new_external_archive_acquisitions":0,
             "source_compiler_invocations":0,"provider_compiler_invocations":0,"imported_type_audit_invocations":0} and
        catalogue["schema"]=="P196_GUARD24_SAVED38_CARRIER_CATALOG_V1" and
        catalogue["prior_descriptor"]==m["prior_descriptor"] and
        catalogue["counts"]=={"providers":38,"native":13,"external":25,"object_bytes":29677440,
            "payload_bytes":20377817,"raw":37,"bounded_zlib":1},
        "Exact saved38 original object and transport scope")
    require(adoption["schema"]=="P196_ROOT_ORIGINAL_GUARD23_TERMINAL_ADOPTION_V1" and
        adoption["status"]=="COMPLETE_ORIGINAL_PARTITION_ZERO_NEW_THEOREMS" and
        adoption["original_custody"]==d["authorities"]["guard23_custody"] and
        adoption["observation"]==d["authorities"]["guard23_observation"] and
        adoption["comparisons"]==712 and adoption["findings"]==[] and
        adoption["source_and_type_admissions"]==[] and adoption["original_provider_count"]==38 and
        adoption["provider_recompilations"]==0 and
        adoption["rejected_source"]=="0a19622300e57b8ee24aced6de54dbefc47bf090" and
        len(adoption["consumed"])==1 and len(adoption["uninvoked"])==6 and
        cache["schema"]=="P196_ORIGINAL_GUARD23_FRESH_CACHE_V1" and
        batch["schema"]=="P196_ORIGINAL_GUARD23_COMPLETE_BATCH_V1" and
        batch["restored_original_cache"]==cache["restored_rows"] and len(cache["restored_rows"])==38 and
        cache["verified_new_guard_objects"]==cache["rows"]==[] and
        len(batch["results"])==1 and batch["results"][0]["index"]==0 and
        batch["results"][0]["status"]==batch["results"][0]["original"]["status"]=="REJECTED" and
        batch["results"][0]["usable_fresh_object"] is False and
        pin3(batch["results"][0]["source"])==adoption["consumed"][0]["source"] and
        [r["index"] for r in batch["uninvoked"]]==list(range(1,7)) and
        [r["source"] for r in batch["uninvoked"]]==[r["source"] for r in adoption["uninvoked"]] and
        batch["imported_type_audit_results"]==[] and
        batch["source_compiler_invocations"]==batch["new_guard_source_compiler_invocations"]==1 and
        batch["imported_type_audit_compiler_invocations"]==0,
        "Actual23 rejected one original source, six uninvoked, no new admission")
    require(custody["schema"]=="P196_GUARD23_ROOT_ORIGINAL_RESULT_CUSTODY_V1" and
        custody["original_inventory"]==d["authorities"]["guard23_inventory"] and
        custody["original_run"]["run_id"]==batch["run_id"] and
        custody["original_run"]["head"]==batch["head"] and custody["original_run"]["attempt"]==1 and
        custody["evidence"]["all_decoded_unique_blobs_published"] is True and
        custody["evidence"]["published_unique_blobs"]==81 and
        inventory["counts"]=={"files":90,"chunks":181,"raw_bytes":3206350,"binary_files":4} and
        inventory["published_unique_blobs"]==81 and inventory["omitted_prior_payloads"]==37 and
        len(inventory["omitted_prior_markers"])==37,
        "Saved original23 custody and complete emitted-byte inventory")
    members={r["path"]:r["pin"] for r in inventory["files"]}
    require(len(members)==90 and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["guard23_batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["guard23_cache"] and
        members["control_evidence/CLOUD_CARRIER_INVENTORY.json"]==d["authorities"]["guard23_cloud_inventory"] and
        cloud["schema"]=="P196_GUARD23_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1" and
        cloud["run_id"]==batch["run_id"] and cloud["head"]==batch["head"] and
        cloud["complete"] is True and cloud["artifact_retention"] is True and
        cloud["expected_count"]==cloud["omitted_count"]==37 and
        cloud["omitted_payload_bytes"]==19888945 and cloud["missing"]==[],
        "Original saved37 carrier-retention evidence")
    first=cloud["first_carrier_import"];norm=d["normalize"]
    require(copy["schema"]=="P196_GUARD23_RUN_NORMALIZE_COPY_RESULT_V1" and
        copy["status"]=="COMPLETE_EXACT_COPY_ONLY" and
        copy==cache["copy_only_run_normalize_result"]==batch["copy_only_run_normalize_result"] and
        copy["copies"]==cache["first_carrier_import_rows"]==[cache["restored_rows"][37]] and
        copy["counts"]==cache["copy_only_run_normalize_counts"]==batch["copy_only_run_normalize_counts"] and
        copy["counts"]["new_external_archive_acquisitions"]==copy["counts"]["providers_installed"]==1 and
        all(copy["counts"][k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
            "imported_type_audit_invocations","official_checker_invocations","new_full_public_type_credit",
            "existing_guard_1_through_22_endpoint_rereads")) and
        first["complete"] is True and first["object_count"]==1 and first["object_bytes"]==488872 and
        first["archive_acquisitions"]==1 and
        first["result"]=={"path":"COPY_ONLY_RUN_NORMALIZE/COPY_ONLY_RUN_NORMALIZE_RESULT.json",
            "pin":d["authorities"]["guard23_copy1_result"]} and
        first["retained_and_fully_emitted"]==[{"module":norm["module"],
            "path":norm["original_output_member"]["path"],"pin":norm["object"]}] and
        members[norm["original_output_member"]["path"]]==norm["object"] and
        adoption["normalize_original_object_now_saved"]["object"]==norm["object"]["git_blob"] and
        adoption["normalize_original_object_now_saved"]["acquisition_result"]==d["authorities"]["guard23_copy1_result"],
        "Original Normalize acquisition is consumed; exact raw object is now saved")
    by_module={r["module"]:r for r in d["saved_git_providers"]}
    require(len(by_module)==38 and [r["module"] for r in d["saved_git_providers"]]==
        [r["module"] for r in catalogue["rows"]]==[r["module"] for r in cache["restored_rows"]],
        "Exactly the38 original providers in preserved topological order")
    carriers=OUT/"prior_object_carriers";carriers.mkdir(exist_ok=False)
    (carriers/"CARRIER_CATALOG.json").write_bytes(catalogue_raw)
    PRIOR_CARRIER_CATALOG_PIN=m["saved_carrier_catalog"]
    PRIOR_CARRIER_ALLOWLIST={r["retained_path"]:r["payload"] for r in catalogue["rows"]}
    require(len(PRIOR_CARRIER_ALLOWLIST)==38,"Only38 exact prior binary omissions")
    evidence=OUT/"saved38_evidence";evidence.mkdir(exist_ok=False)
    for name,raw in (("PRIOR_DESCRIPTOR.json",descriptor_raw),("ORIGINAL23_CACHE.json",cache_raw),
                    ("ORIGINAL23_ADOPTION.json",adoption_raw),("ORIGINAL23_INVENTORY.json",inventory_raw),
                    ("ORIGINAL23_CUSTODY.json",custody_raw),("ORIGINAL23_BATCH.json",batch_raw),
                    ("ORIGINAL23_CLOUD_INVENTORY.json",cloud_raw),("ORIGINAL23_COPY1_RESULT.json",copy_raw)):
        (evidence/name).write_bytes(raw)
    ready={};restored=[]
    for index,route in enumerate(catalogue["rows"]):
        module=route["module"];row=by_module[module];binding=row["qualification"]
        qualified=select_path(cache,binding["path"])
        require(row["index"]==index and binding["document"]==d["authorities"]["guard23_cache"] and
            binding["path"]==["restored_rows",index] and digest(qualified)==binding["whole_row_digest"] and
            re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+",module) is not None and module not in ready and
            all(n in ready or n in OFFICIAL_SDK_MODULES for n in row["imports"]) and
            all(route[k]==row[k]==qualified[k] for k in ("module","source","object","imports","kind")) and
            row["carrier"]==route and binding["original_scope_preserved"] is True and
            binding["new_full_type_credit"]==qualified["new_full_public_type_credit"]==0 and
            qualified["source_compiler_invocations"]==qualified["provider_compiler_invocations"]==
                qualified["imported_type_audit_invocations"]==0,
            "Exact original23 whole-row qualification and unchanged provider scope")
        kind=qualified["kind"]
        if index<37:
            require(qualified["status"]=="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT" and
                qualified["original_qualification_scope_unchanged"] is True and
                qualified["retained_carrier"]==route and
                members["restored_"+str(index)+"/RESTORE_RECEIPT.json"]==row["original_restore_receipt"] and
                {"path":route["retained_path"],"pin":route["payload"]} in cloud["retained_and_omitted"] and
                {"path":route["retained_path"],"pin":route["payload"],"artifact_bytes_retained":True,
                 "catalogue":cloud["catalogue"]["pin"],"reason":"EXACT_PRIOR_PROVIDER_DUPLICATE"}
                    in inventory["omitted_prior_markers"],
                "Original37 copied scopes and exact original retention markers")
        else:
            require(index==37 and module=="P196.CarrySwitchRunNormalize" and
                qualified==copy["copies"][0] and qualified["status"]=="RESTORED_EXACT_ORIGINAL_THREE_STAGE_PASS" and
                qualified["source"]==norm["source"] and qualified["object"]==norm["object"] and
                qualified["original_receipt"]==norm["original_receipt"] and
                qualified["original_verification_scope"]==norm["original_verification_scope"]=="PUBLIC_THEOREM_AUDITS" and
                qualified["original_ordered_audits"]==norm["original_ordered_audits"] and
                len(norm["original_ordered_audits"])==6 and qualified["original_runtime"]==norm["original_runtime"] and
                norm["original_acquisitions_in_guard23"]==1 and norm["current_acquisitions"]==0 and
                route["route"]=="RAW_GIT" and route["payload"]==norm["object"] and
                row["original_output_member"]==norm["original_output_member"],
                "Same saved Normalize object, six original named audits, zero current acquisition")
        source=get_blob(row["source"])
        require(imports_of(source)==row["imports"],"Whole saved source imports")
        payload=get_blob(route["payload"])
        if route["route"]=="BOUNDED_ZLIB_GIT":
            carrier=json.loads(get_blob(route["carrier_descriptor"]))
            require(module=="P196.Foundations.LychrelDigitSums" and
                carrier["schema"]=="p196-exact-zlib-object-carrier-v1" and carrier["algorithm"]=="zlib" and
                carrier["compressed"]==route["payload"] and carrier["object"]==row["object"] and
                route["retained_path"]=="prior_object_carriers/"+module+".olean.zlib",
                "One exact bounded Foundation compressed carrier")
            decoder=zlib.decompressobj()
            obj=decoder.decompress(payload,row["object"]["bytes"]+1)
            require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
                    "Exactly one complete bounded zlib stream")
        else:
            require(route["route"]=="RAW_GIT" and route["payload"]==row["object"] and
                route["retained_path"]=="prior_object_carriers/"+module+".olean",
                "Exact saved raw Git object route")
            obj=payload
        check(obj,row["object"],"Authenticated original object "+module)
        dest=imports/(module.replace(".","/")+".olean")
        require(not dest.exists(),"No provider replacement")
        dest.parent.mkdir(parents=True,exist_ok=True)
        for path,raw,pin in ((dest,obj,row["object"]),(OUT/route["retained_path"],payload,route["payload"])):
            with path.open("xb") as stream:
                stream.write(raw);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444);check(path.read_bytes(),pin,"Exact copied and retained object "+module)
        record={"module":module,"source":row["source"],"object":row["object"],"imports":row["imports"],
            "kind":kind,"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
            "original_qualification_locator":{"document":binding["document"],"path":binding["path"]},
            "original_qualification_digest":binding["whole_row_digest"],
            "original_qualification_scope_unchanged":True,"retained_carrier":route,
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "new_external_archive_acquisitions":0,"original_endpoint_requests":0,"old_archive_downloads":0,
            "historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(index));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
        restored.append(record)
        ready[module]={"source":row["source"],"object":row["object"],"index":index,
            "origin":"ORIGINAL_GUARD23_QUALIFIED_SAVED_OBJECT_COPIED"}
    require(len(ready)==len(restored)==38 and sum(r["object"]["bytes"] for r in restored)==29677440 and
        sum(r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS" for r in restored)==25,
        "All38 saved originals with no historical source or imported-type entry")
    save(OUT/"RESTORED_GUARD23_SUBSET.json",{
        "schema":"P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1","descriptor":m["prior_descriptor"],
        "catalogue":m["saved_carrier_catalog"],"rows":restored,
        "original_qualification_scope_unchanged":True,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "new_external_archive_acquisitions":0,"original_endpoint_requests":0,"old_archive_downloads":0,
        "historical_registry_or_ledger_writes":0})
    emit_cloud_files(carriers);emit_cloud_files(evidence)
    return ready,restored

def restore_adopted_guard25(m, imports, ready, restored):
    """Append one already-qualified object; preserve the literal saved38 restoration."""
    descriptor_raw=get_blob(m["adopted_guard25_descriptor"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_GUARD26_ADOPTED_GUARD25_RUNPAIRING_DESCRIPTOR_V1" and
        d["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECT" and
        d["parent_saved38"]["descriptor"]==m["prior_descriptor"] and
        d["parent_saved38"]["catalogue"]==m["saved_carrier_catalog"] and
        d["parent_saved38"]["helper"]==m["restoration_helper"] and
        len(ready)==len(restored)==38 and
        sum(r["object"]["bytes"] for r in restored)==29677440,
        "Exact original saved38 scope before one additive copy")
    raw={k:get_blob(d["authorities"][k]) for k in
        ("adoption","custody","inventory","batch","cache","runtime")}
    a,c,i,b,k,r=(json.loads(raw[name]) for name in
        ("adoption","custody","inventory","batch","cache","runtime"))
    p=d["provider"];q=select_path(a,p["qualification"]["path"])
    def pin3(x): return {name:x[name] for name in ("git_blob","bytes","sha256")}
    def digest(value):
        data=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(data),"bytes":len(data),"sha256":sha(data)}
    require(a["schema"]=="P196_ROOT_ORIGINAL_GUARD25_TERMINAL_ADOPTION_V1" and
        a["status"]=="COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED" and
        a["original_custody"]==d["authorities"]["custody"] and
        a["observation"]==d["authorities"]["observation"] and
        a["observer_peer"]==d["authorities"]["observer_peer"] and
        a["comparisons"]==632 and a["findings"]==[] and
        a["original_provider_count"]==38 and a["provider_count_after_admission"]==39 and
        a["provider_recompilations"]==a["new_external_archive_acquisitions"]==0 and
        len(a["source_and_type_admissions"])==1 and
        len(a["rejected_sources"])==1 and len(a["consumed"])==2 and len(a["uninvoked"])==5 and
        a["consumed"]==d["original_partition"]["consumed"] and
        [x["source"] for x in a["uninvoked"]]==d["original_partition"]["uninvoked_sources"],
        "Original25 complete mixed partition and exact admission")
    require(c["schema"]=="P196_GUARD25_ROOT_ORIGINAL_RESULT_CUSTODY_V1" and
        c["original_inventory"]==d["authorities"]["inventory"] and
        c["original_run"]["run_id"]==q["original_run"]["run_id"]==b["run_id"] and
        c["original_run"]["job_id"]==q["original_run"]["job_id"] and
        c["original_run"]["head"]==q["original_run"]["head"]==b["head"] and
        c["original_run"]["attempt"]==q["original_run"]["attempt"]==1 and
        c["original_run"]["status"]=="completed" and c["original_run"]["conclusion"]=="failure" and
        c["original_run_reexecutions"]==c["original_endpoint_reacquisitions"]==0 and
        c["source_provider_type_reexecutions"]==c["external_archive_acquisitions_in_guard25"]==0 and
        i["counts"]=={"files":84,"chunks":139,"raw_bytes":2858169,"binary_files":2} and
        i["published_unique_blobs"]==82 and len(i["files"])==84,
        "Exact saved original25 custody; terminal failure remains explicit")
    require(b["schema"]=="P196_ORIGINAL_GUARD25_COMPLETE_BATCH_V1" and
        k["schema"]=="P196_ORIGINAL_GUARD25_FRESH_CACHE_V1" and
        b["restored_original_cache"]==k["restored_rows"]==restored and
        b["manifest"]==d["original_manifest"] and
        [x["index"] for x in b["results"]]==[0,1] and
        [x["status"] for x in b["results"]]==["PASS","REJECTED"] and
        [x["index"] for x in b["uninvoked"]]==list(range(2,7)) and
        [x["source"] for x in b["uninvoked"]]==d["original_partition"]["uninvoked_sources"] and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==2 and
        b["imported_type_audit_compiler_invocations"]==1 and
        b["restored_provider_compiler_invocations"]==b["dependency_cache_compiler_invocations"]==0 and
        k["rows"]==[] and len(k["verified_new_guard_objects"])==1 and
        all(b[name]==k[name]==0 for name in
            ("new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests",
             "prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits",
             "historical_registry_or_ledger_writes")),
        "Original25 admits source0 only; original38 qualification rows are literal")
    require(p["index"]==38 and p["module"]=="P196.CarrySwitchRunPairing" and
        p["module"] not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in p["imports"]) and
        p["qualification"]["document"]==d["authorities"]["adoption"] and
        p["qualification"]["path"]==["source_and_type_admissions",0] and
        digest(q)==p["qualification"]["whole_row_digest"] and
        all(q[name]==p[name] for name in ("module","source","object","driver")) and
        q["status"]==p["qualification"]["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
        q["public_types"]==p["public_type_count"]==10 and
        q["ordered_source_audits"]==q["ordered_type_audits"]==p["ordered_audits"] and
        len(p["ordered_audits"])==6 and p["kind"]=="ORIGINAL_GUARD25_SOURCE_AND_TYPES_PASS" and
        p["qualification"]["new_public_type_credit"]==0 and p["archive_acquisitions"]==0 and
        q["evidence"]==p["evidence"] and q["object_member"]==p["original_object_member"],
        "Same admitted source/object, ten original types and six ordered audits")
    members={x["path"]:x["pin"] for x in i["files"]}
    require(len(members)==84 and all(members[x["path"]]==x["pin"] for x in p["original_members"]) and
        members["control_evidence/BATCH_RECEIPT.json"]==d["authorities"]["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==d["authorities"]["cache"] and
        members["source_0/CarrySwitchRunPairing.olean"]==p["object"],
        "Complete original member identities, including original source and audit objects")
    require(r["archive"]==m["runtime"]["archive"] and r["executable"]==m["runtime"]["executable"] and
        r["hydration_receipt"]==m["runtime"]["hydration_pin"] and
        r["version_from_original"]==m["runtime"]["version"] and r["version_probe_invocations"]==0,
        "Identical official Lean4.19 runtime without a new version probe")
    require(m["guard25_consumption_snapshot"]==d["authorities"] and
        b["guard23_snapshot"]==m["guard23_snapshot"] and
        b["guard24_consumption_snapshot"]==m["guard24_consumption_snapshot"] and
        k["guard23_snapshot"]==b["guard23_snapshot"] and
        k["guard24_consumption_snapshot"]==b["guard24_consumption_snapshot"],
        "Separate latest25 consumption and literal earlier authority anchors")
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
        audit["public_type_count"]==10 and audit["structure_field_count"]==0 and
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
        d["original_target"]["public_type_count"]==10,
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
        "source":p["source"],"object":p["object"],"index":0,"origin":"ORIGINAL_GUARD25_SOURCE_BUILD"}}],
        "Only original25 accepted object is reused")
    require(p["retained_path"]=="saved_guard25/CarrySwitchRunPairing.olean" and
        p["cloud_bytes"]=="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION" and
        m["adopted_guard25_retention"]=={"path":p["retained_path"],"pin":p["object"]} and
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
    record={"index":38,"module":p["module"],"source":p["source"],"object":p["object"],
        "imports":p["imports"],"kind":p["kind"],"status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
        "original_qualification_locator":{"document":p["qualification"]["document"],
            "path":p["qualification"]["path"]},
        "original_qualification_digest":p["qualification"]["whole_row_digest"],
        "original_qualification_scope_unchanged":True,"original_public_types":10,
        "original_ordered_audits":p["ordered_audits"],"original_driver":p["driver"],
        "original_qualified_receipt":p["evidence"]["qualified_receipt"],
        "retained_and_fully_emitted":m["adopted_guard25_retention"],
        "new_full_public_type_credit":0,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "new_external_archive_acquisitions":0,"original_endpoint_requests":0,
        "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
    folder=OUT/"restored_38";folder.mkdir(exist_ok=False)
    save(folder/"RESTORE_RECEIPT.json",record)
    evidence=OUT/"adopted_guard25_evidence";evidence.mkdir(exist_ok=False)
    (evidence/"DESCRIPTOR.json").write_bytes(descriptor_raw)
    for name,data in raw.items(): (evidence/(name.upper()+".json")).write_bytes(data)
    for name,data in evidence_raw.items(): (evidence/(name+".original")).write_bytes(data)
    (evidence/"SOURCE.lean.txt").write_bytes(source);(evidence/"AUDIT.lean.txt").write_bytes(driver)
    emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)
    require(p["retained_path"] in EMITTED_CLOUD_FILES and
        p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES,
        "Admitted saved object fully emitted without widening the38-only omission scope")
    ready[p["module"]]={"source":p["source"],"object":p["object"],"index":38,
        "origin":"ORIGINAL_GUARD25_ADMITTED_OBJECT_COPIED"}
    restored.append(record)
    require(len(ready)==len(restored)==39 and
        sum(x["object"]["bytes"] for x in restored)==30611144,
        "Exactly39 saved providers; no prior compiler or type invocation")
    result={"schema":"P196_GUARD26_ADOPTED_GUARD25_COPY_RESULT_V1",
        "status":"COMPLETE_EXACT_COPY_ONLY","descriptor":m["adopted_guard25_descriptor"],
        "original_adoption":d["authorities"]["adoption"],"copies":[record],
        "retained_and_fully_emitted":[m["adopted_guard25_retention"]],
        "counts":d["counts"],"original_qualification_scope_unchanged":True,
        "new_source_provider_or_type_invocations":0,"new_external_archive_acquisitions":0}
    save(OUT/"RESTORED_ADOPTED_GUARD25.json",result)
    return result

