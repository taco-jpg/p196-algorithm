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

