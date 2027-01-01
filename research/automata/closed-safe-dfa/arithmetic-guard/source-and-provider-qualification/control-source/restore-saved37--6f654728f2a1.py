def restore_saved37(m, imports):
    import zlib
    global PRIOR_CARRIER_ALLOWLIST, PRIOR_CARRIER_CATALOG_PIN
    def pin3(p): return {k:p[k] for k in ("git_blob","bytes","sha256")}
    def digest(value):
        raw=(json.dumps(value,sort_keys=True,ensure_ascii=False,separators=(",",":"))+"\n").encode("utf-8")
        return {"git_blob":blobsha(raw),"bytes":len(raw),"sha256":sha(raw)}
    descriptor_raw=get_blob(m["prior_descriptor"]);d=json.loads(descriptor_raw)
    catalogue_raw=get_blob(m["saved_carrier_catalog"]);catalogue=json.loads(catalogue_raw)
    cache_raw=get_blob(d["authorities"]["guard22_cache"]);cache=json.loads(cache_raw)
    adoption_raw=get_blob(d["authorities"]["guard22_adoption"]);adoption=json.loads(adoption_raw)
    inventory_raw=get_blob(d["authorities"]["guard22_inventory"]);inventory=json.loads(inventory_raw)
    batch=json.loads(get_blob(adoption["batch"]))
    require(d["schema"]=="P196_PHYSICAL_CHAIN_FIRST_NATIVE_PRIOR38_DESCRIPTOR_V1" and
        len(d["saved_git_providers"])==37 and d["counts"]["providers"]==38 and
        d["counts"]["total_object_bytes"]==29677440 and
        catalogue["schema"]=="P196_GUARD23_SAVED37_CARRIER_CATALOG_V1" and
        catalogue["prior_descriptor"]==m["prior_descriptor"] and
        catalogue["counts"]=={"providers":37,"native":13,"external":24,"object_bytes":29188568,
            "payload_bytes":19888945,"raw":36,"bounded_zlib":1} and
        adoption["status"]=="FIVE_NEW_NATIVE_OBJECTS_AND_EXACT_IMPORTED_TYPES_ACCEPTED" and
        adoption["cache"]==d["authorities"]["guard22_cache"] and
        adoption["counts"]["observer_findings"]==0 and
        adoption["counts"]["source_passes"]==adoption["counts"]["type_invocations"]==5 and
        adoption["counts"]["new_public_types"]==36 and adoption["counts"]["new_ordered_source_audits"]==22 and
        cache["schema"]=="P196_ORIGINAL_GUARD22_FRESH_CACHE_V1" and
        batch["schema"]=="P196_ORIGINAL_GUARD22_COMPLETE_BATCH_V1" and
        batch["restored_original_cache"]==cache["restored_rows"] and
        len(cache["restored_rows"])==48 and len(adoption["accepted"])==len(batch["results"])==5 and
        batch["uninvoked"]==adoption["uninvoked"]==adoption["rejected"]==[] and
        all(r["status"]=="PASS" and r["usable_fresh_object"] is True for r in batch["results"]),
        "Exact original22 qualification and current saved37 subset")
    members={row["path"]:row["pin"] for row in inventory["members"]}
    docs={"guard22_cache":cache,"guard22_adoption":adoption}
    by_module={r["module"]:r for r in d["saved_git_providers"]}
    require(len(by_module)==37 and set(by_module)=={r["module"] for r in catalogue["rows"]},
        "Exactly the37 necessary saved provider identities")
    carriers=OUT/"prior_object_carriers";carriers.mkdir(exist_ok=False)
    (carriers/"CARRIER_CATALOG.json").write_bytes(catalogue_raw)
    PRIOR_CARRIER_CATALOG_PIN=m["saved_carrier_catalog"]
    PRIOR_CARRIER_ALLOWLIST={r["retained_path"]:r["payload"] for r in catalogue["rows"]}
    require(len(PRIOR_CARRIER_ALLOWLIST)==37,"Only37 exact prior binary omissions")
    evidence=OUT/"saved37_evidence";evidence.mkdir(exist_ok=False)
    for name,raw in (("PRIOR_DESCRIPTOR.json",descriptor_raw),("ORIGINAL22_CACHE.json",cache_raw),
                     ("ORIGINAL22_ADOPTION.json",adoption_raw),("ORIGINAL22_INVENTORY.json",inventory_raw)):
        (evidence/name).write_bytes(raw)
    ready={};restored=[]
    for index,route in enumerate(catalogue["rows"]):
        module=route["module"];row=by_module[module];binding=row["qualification"]
        require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+",module) is not None and
            module not in ready and all(n in ready or n in OFFICIAL_SDK_MODULES for n in row["imports"]) and
            all(route[k]==row[k] for k in ("module","source","object","imports")) and
            route["payload"]==row["carrier"]["payload"],
            "Unique topological saved provider and exact transport")
        qualified=select_path(docs[binding["authority"]],binding["path"])
        require(qualified["module"]==module and pin3(qualified["source"])==row["source"] and
            pin3(qualified["object"])==row["object"],"Literal original qualification locator")
        kind=qualified.get("kind","ORIGINAL_GUARD22_SOURCE_AND_TYPES_PASS")
        require(route["kind"]==kind,"Original qualification category retained")
        if binding["authority"]=="guard22_adoption":
            require(qualified in adoption["accepted"] and
                qualified["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
                binding["full_public_types"]==qualified["public_types"] and
                binding["ordered_source_audits"]==qualified["ordered_source_audits"] and
                binding["ordered_type_audits"]==qualified["ordered_type_audits"],
                "The four newly qualified22 parent contracts")
            ev=qualified["evidence"]
            q=json.loads(get_blob(ev["qualified_receipt"]))
            original=json.loads(get_blob(ev["source_receipt"]))
            typed=json.loads(get_blob(ev["type_receipt"]))
            require(q in batch["results"] and q["module"]==module and
                pin3(q["source"])==row["source"] and q["status"]=="PASS" and q["usable_fresh_object"] is True and
                q["original"]==original and original["status"]=="PASS" and original["exit_code"]==0 and
                original["adoptable_object"] is True and original["candidate_object"]==row["object"] and
                q["imported_type_audit"]==typed and typed["status"]=="PASS" and typed["exit_code"]==0 and
                typed["source"]==qualified["driver"] and typed["public_type_count"]==qualified["public_types"] and
                binding["source_receipt"]==ev["source_receipt"] and
                binding["qualified_receipt"]==ev["qualified_receipt"] and binding["type_receipt"]==ev["type_receipt"],
                "Exact original source and imported-type PASS, without replay")
            for prefix,receipt,names in (("source",original,qualified["ordered_source_audits"]),
                                         ("type",typed,qualified["ordered_type_audits"])):
                stdout=get_blob(ev[prefix+"_stdout"]).decode("utf-8")
                stderr=get_blob(ev[prefix+"_stderr"]).decode("utf-8")
                require(audits(stdout+"\n"+stderr,names)==receipt["printed_axioms"],
                        "Original ordered source/type evidence")
            require(row["carrier"]["original_output_member"]["pin"]==row["object"] and
                members[row["carrier"]["original_output_member"]["path"]]==row["object"],
                "Original22 fully emitted new parent object")
        else:
            require(binding["authority"]=="guard22_cache" and qualified in cache["restored_rows"] and
                qualified["status"] in ("RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",
                    "EXACT_ORIGINAL_QUALIFIED_OBJECT_COPIED_AFTER_FIRST_CARRIER_VERIFICATION") and
                binding["original_scope_preserved"] is True and binding["new_full_type_credit"]==0 and
                qualified["new_full_public_type_credit"]==0 and
                qualified["provider_compiler_invocations"]==qualified["imported_type_audit_invocations"]==0,
                "Exact previously qualified copied object, original scope preserved")
            if row["carrier"]["kind"]=="RAW_GIT_OBJECT_PUBLISHED_IN_GUARD22":
                item=row["carrier"]["original_output_member"]
                require(item["pin"]==row["object"] and members[item["path"]]==row["object"],
                        "Exact fully emitted first-copy rank object")
            else:
                require(qualified["retained_carrier"]==row["carrier"],"Exact earlier saved carrier route")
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
            "original_qualification_locator":{"document":d["authorities"][binding["authority"]],
                "path":binding["path"]},"original_qualification_digest":digest(qualified),
            "original_qualification_scope_unchanged":True,"retained_carrier":route,
            "new_full_public_type_credit":0,"source_compiler_invocations":0,
            "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
            "original_endpoint_requests":0,"old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(index));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
        restored.append(record)
        ready[module]={"source":row["source"],"object":row["object"],"index":index,
            "origin":"ORIGINAL_GUARD22_QUALIFIED_SUBSET_COPIED"}
    require(len(ready)==len(restored)==37 and sum(r["object"]["bytes"] for r in restored)==29188568 and
        sum(r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS" for r in restored)==24,
        "All37 originals with no historical source or imported-type entry")
    save(OUT/"RESTORED_GUARD22_SUBSET.json",{
        "schema":"P196_ORIGINAL_GUARD23_EXACT_SUBSET_COPY_RESULT_V1","descriptor":m["prior_descriptor"],
        "catalogue":m["saved_carrier_catalog"],"rows":restored,
        "original_qualification_scope_unchanged":True,"source_compiler_invocations":0,
        "provider_compiler_invocations":0,"imported_type_audit_invocations":0,
        "original_endpoint_requests":0,"old_archive_downloads":0,"historical_registry_or_ledger_writes":0})
    emit_cloud_files(carriers);emit_cloud_files(evidence)
    return ready,restored

