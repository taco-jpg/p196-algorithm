def restore_guard19_subset(m, imports):
    """Copy41 exact necessary providers; preserve original native and external scopes."""
    global PRIOR_CARRIER_ALLOWLIST, PRIOR_CARRIER_CATALOG_PIN
    import zlib
    descriptor_raw=get_blob(m["guard19_snapshot"]);d=json.loads(descriptor_raw)
    require(d["schema"]=="P196_ORIGINAL_GUARD20_EXACT_GUARD19_SUBSET_V1" and
            d["status"]=="EXACT_ORIGINAL_GUARD19_SUBSET_COPY_ONLY" and
            d["actual_source_compilations_allowed"] is False and
            d["passed_type_replay_allowed"] is False and d["automatic_retry_allowed"] is False and
            d["separate_official_object_checker"] is False and
            all(d[k]==0 for k in ("source_compiler_invocations","provider_compiler_invocations",
                "imported_type_audit_invocations","original_endpoint_requests","old_archive_downloads",
                "historical_registry_or_ledger_writes")),"Exact qualified-subset copy only")
    run=d["original_run"]
    require(run=={"run_id":53021627327,"job_id":164176009816,
        "head":"7ef6c9c8360672fd8058a93b540b408f06e7dc3a",
        "stage":"bf732ddebe015109bc52a936e35b3d7fa91da2e1","attempt":1},
        "Exact executed Guard19 origin")
    keys=("batch","cache","inventory","root_adoption","root_observation","reader_qualification",
          "artifact_custody","original_carrier_catalog")
    docs={d[k]["git_blob"]:json.loads(get_blob(d[k])) for k in keys}
    b=docs[d["batch"]["git_blob"]];cache=docs[d["cache"]["git_blob"]]
    inventory=docs[d["inventory"]["git_blob"]];adoption=docs[d["root_adoption"]["git_blob"]]
    observation=docs[d["root_observation"]["git_blob"]]
    reader=docs[d["reader_qualification"]["git_blob"]]
    custody=docs[d["artifact_custody"]["git_blob"]]
    old_catalog=docs[d["original_carrier_catalog"]["git_blob"]]
    require(inventory["schema"]=="P196_ORIGINAL_GUARD19_ARTIFACT_INVENTORY_V1" and
        inventory["run_id"]==run["run_id"] and
        inventory["artifact_id"]==d["original_artifact"]["id"]==18353680191 and
        inventory["artifact_zip_sha256"]==d["original_artifact"]["sha256"] and
        d["original_artifact"]=={"id":18353680191,"bytes":15954500,
            "sha256":"ab255220be3fdf24c68e1fc6b01e626b9120036c5a40cf63276aad7622773d46"},
        "Exact authenticated original artifact")
    members={row["path"]:row["pin"] for row in inventory["members"]}
    require(len(members)==len(inventory["members"])==187 and
        members["BATCH_RECEIPT.json"]==d["batch"] and
        members["FRESH_CACHE_MANIFEST.json"]==d["cache"] and
        members["prior_object_carriers/CARRIER_CATALOG.json"]==d["original_carrier_catalog"],
        "Complete original inventory and carrier catalogue")
    require(custody["inventory"]==d["inventory"] and custody["artifact"]==d["original_artifact"] and
        custody["original"]["run_id"]==run["run_id"] and
        custody["original"]["job_id"]==run["job_id"] and custody["original"]["head"]==run["head"] and
        custody["original"]["stage"]==run["stage"] and
        custody["source_or_provider_or_audit_execution_by_recovery"]==0 and
        custody["original_run_reexecutions"]==0 and
        custody["transport"]["original_decoded_log_acquired"] is False and
        custody["decoder"]["complete187member_inventory"] is True and
        custody["decoder"]["all_emitted_git_sha256_size_checks"] is True and
        custody["decoder"]["duplicate_prior_carriers_omitted"]==59,
        "Preserve actual artifact custody; no false original-log claim")
    require(adoption["schema"]=="P196_ROOT494839_GUARD19_NATIVE_ADOPTION_V1" and
        adoption["status"]=="THREE_WHOLE_SOURCES_AND_TYPES_ADOPTED_ONE_REJECTED_ONE_UNINVOKED" and
        adoption["original_run"]==run["run_id"] and adoption["original_job"]==run["job_id"] and
        adoption["activation"]==run["head"] and adoption["stage"]==run["stage"] and
        adoption["custody"]==d["artifact_custody"] and adoption["original_inventory"]==d["inventory"] and
        adoption["batch"]==d["batch"] and adoption["cache"]==d["cache"] and
        adoption["observation"]==d["root_observation"] and
        adoption["reader_qualification"]==d["reader_qualification"] and
        adoption["original_decoded_log_acquired"] is False and adoption["original_run_reexecutions"]==0 and
        observation["status"]=="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES" and
        observation["expected_plan"]==adoption["expected_plan"] and
        observation["comparisons"]==len(observation["checks"])==1556 and observation["findings"]==[] and
        all(x["pass"] is True for x in observation["checks"]) and
        reader["status"]=="RESOLVED_ADAPTER_ONLY" and
        reader["final_comparisons"]==1556 and reader["final_findings"]==0 and
        reader["observer"]==adoption["observer"] and reader["source_or_provider_or_audit_reexecutions"]==0,
        "Closed original source-and-type adoption; resolved reader adapter")
    controls={}
    for key,item in d["control_members"].items():
        require(members[item["path"]]==item["pin"],"Original control member "+key)
        controls[key]=json.loads(get_blob(item["pin"]))
    act=controls["activation"];whole=act["whole_activation"]
    require(act["activation_commit"]==run["head"] and act["stage_commit"]==run["stage"] and
        act["run_id"]==run["run_id"] and act["run_attempt"]==1 and
        act["controller"]==whole["controller"]==d["original_controller"] and
        act["authority"]==whole["authority"]==d["original_authority"] and
        act["workflow"]==whole["workflow"]==d["original_workflow"] and
        whole["manifest"]==d["original_manifest"] and whole["selection"]==d["original_selection"] and
        d["control_members"]["manifest"]["pin"]==d["original_manifest"] and
        d["control_members"]["selection"]["pin"]==d["original_selection"] and
        d["control_members"]["authority"]["pin"]==d["original_authority"] and
        controls["manifest"]["runtime"]==m["runtime"] and controls["manifest"]["limits"]==m["limits"],
        "Exact executed controls, runtime and limits")
    require(b["schema"]=="P196_ORIGINAL_GUARD19_COMPLETE_BATCH_V1" and
        b["manifest"]==d["original_manifest"] and b["selection"]==d["original_selection"] and
        b["run_id"]==run["run_id"] and b["head"]==run["head"] and b["attempt"]==1 and
        [r["index"] for r in b["results"]]==[0,1,3,4] and
        [r["status"] for r in b["results"]]==["PASS","REJECTED","PASS","PASS"] and
        [r["index"] for r in b["uninvoked"]]==[2] and
        b["uninvoked"][0]["status"]=="EXPLICIT_UNINVOKED" and
        b["uninvoked"][0]["compiler_invocations"]==0 and
        b["source_compiler_invocations"]==b["new_guard_source_compiler_invocations"]==4 and
        b["imported_type_audit_compiler_invocations"]==3 and
        b["dependency_cache_compiler_invocations"]==b["restored_provider_compiler_invocations"]==
            b["prior_passed_type_audit_reexecutions"]==0 and
        [r["index"] for r in adoption["accepted"]]==[0,3,4] and
        [r["index"] for r in adoption["rejected"]]==[1] and
        [r["index"] for r in adoption["uninvoked"]]==[2],
        "Three full passes, one consumed failure and one uninvoked source")
    require(cache["schema"]=="P196_ORIGINAL_GUARD19_FRESH_CACHE_V1" and
        cache["copied_dependency_count"]==len(cache["restored_rows"])==58 and
        len(cache["native_restored_rows"])==37 and len(cache["root361_restored_rows"])==21 and
        cache["native_restored_rows"]==
            [r for r in cache["restored_rows"] if r["kind"]!="ROOT361_ORIGINAL_NAMED_AUDITS"] and
        cache["root361_restored_rows"]==
            [r for r in cache["restored_rows"] if r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS"] and
        cache["rows"]==[] and len(cache["verified_new_guard_objects"])==3 and
        cache["root361_new_full_public_type_audits"]==0 and cache["omitted_qualified_objects"]==28 and
        len(old_catalog["rows"])==58,"Exact61 available objects; historical scopes preserved")
    def pin3(pin):
        return {key:pin[key] for key in ("git_blob","bytes","sha256")}
    def resolve(locator):
        require(locator["document"] in (d["cache"],d["root_adoption"]),"Current authority locators only")
        return select_path(docs[locator["document"]["git_blob"]],locator["path"])
    def row_digest(value):
        raw=json.dumps(value,sort_keys=True,separators=(",",":"),ensure_ascii=False).encode("utf-8")
        return {"git_blob":blobsha(raw),"bytes":len(raw),"sha256":sha(raw)}
    rows=d["rows"]
    require(len(rows)==len(d["provider_order"])==41 and
        [r["index"] for r in rows]==list(range(41)) and
        [r["module"] for r in rows]==d["provider_order"] and len(set(d["provider_order"]))==41 and
        sum(r["object"]["bytes"] for r in rows)==37121016 and
        sum(r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS" for r in rows)==21 and
        d["counts"]=={"available_current":61,"available_native":40,"available_external":21,
            "restored":41,"native":20,"external_original":21,"object_bytes":37121016,
            "native_object_bytes":28186344,"external_object_bytes":8934672,
            "compressed_carriers":1,"raw_carriers":40,"payload_bytes":27821393,
            "new_full_public_type_credit":0,"omitted_available_current":20,
            "historical_qualified_omissions_retained":28} and
        imports.is_dir() and not any(imports.iterdir()),"Exact empty-cache41-object subset")
    catalogue_raw=get_blob(m["prior_carrier_catalog"]);catalogue=json.loads(catalogue_raw)
    expected_catalogue_rows=[{"module":r["module"],"source":r["source"],"object":r["object"],
        "kind":r["kind"],"path":r["transport"]["retained_path"],"pin":r["transport"]["payload"],
        "transport_kind":r["transport"]["kind"],"qualification_locator":r["qualification_locator"],
        "qualification_digest":r["qualification_digest"],"original_scope_unchanged":True,
        "new_full_public_type_credit":0} for r in rows]
    require(catalogue["schema"]=="P196_GUARD20_EXACT_PRIOR_CARRIER_CATALOG_V1" and
        catalogue["status"]=="EXPECTED_ALLOWLIST_NOT_RUNTIME_EVIDENCE" and
        catalogue["descriptor"]==m["guard19_snapshot"] and catalogue["rows"]==expected_catalogue_rows and
        catalogue["counts"]=={"providers":41,"compressed":1,"raw":40,
            "object_bytes":37121016,"payload_bytes":27821393} and
        not PRIOR_CARRIER_ALLOWLIST and not OMITTED_PRIOR_CLOUD_FILES and
        PRIOR_CARRIER_CATALOG_PIN is None,"Exact omission catalogue; expected identities are not outcomes")
    carriers=OUT/"prior_object_carriers";carriers.mkdir(exist_ok=False)
    catalogue_path=carriers/"CARRIER_CATALOG.json"
    with catalogue_path.open("xb") as stream:
        stream.write(catalogue_raw);stream.flush();os.fsync(stream.fileno())
    catalogue_path.chmod(0o444)
    check(catalogue_path.read_bytes(),m["prior_carrier_catalog"],"Exact retained catalogue")
    PRIOR_CARRIER_ALLOWLIST={r["path"]:r["pin"] for r in expected_catalogue_rows}
    require(len(PRIOR_CARRIER_ALLOWLIST)==41,"Unique exact prior payload paths")
    PRIOR_CARRIER_CATALOG_PIN=m["prior_carrier_catalog"]
    ready={};restored=[]
    for row in rows:
        module=row["module"]
        require(re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+",module) is not None and
            module not in ready and row["original_scope_unchanged"] is True and
            row["new_source_or_type_credit"]==0 and
            all(name in ready or name in OFFICIAL_SDK_MODULES for name in row["imports"]),
            "Unique exact provider and complete import order")
        snapshot=resolve(row["snapshot_locator"]);qualification=resolve(row["qualification_locator"])
        require(row_digest(snapshot)==row["snapshot_digest"] and
            row_digest(qualification)==row["qualification_digest"],
            "Complete original qualification retained by immutable locator and canonical digest")
        if row["kind"]=="ORIGINAL_GUARD19_SOURCE_AND_TYPES_PASS":
            target=next(t for t in controls["manifest"]["build_order"] if t["module"]==module)
            q=next(r for r in b["results"] if r["index"]==target["index"])
            require(qualification in adoption["accepted"] and
                qualification["status"]=="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS" and
                qualification["original_run"]=={k:run[k] for k in ("run_id","job_id","head","attempt")} and
                pin3(qualification["source"])==row["source"] and
                qualification["object"]==row["object"] and q["source"]==row["source"] and
                q["status"]=="PASS" and q["usable_fresh_object"] is True and
                q["original"]["status"]=="PASS" and q["original"]["exit_code"]==0 and
                q["original"]["adoptable_object"] is True and
                q["original"]["candidate_object"]==row["object"] and
                q["imported_type_audit"]["status"]=="PASS" and
                q["imported_type_audit"]["exit_code"]==0 and
                q["imported_type_audit"]["source"]==target["public_type_audit"]["source"] and
                q["imported_type_audit"]["public_type_count"]==target["public_type_count"] and
                snapshot=={"module":module,"fresh":{"index":target["index"],
                    "source":target["source"],"object":row["object"],
                    "origin":"ORIGINAL_GUARD19_SOURCE_BUILD"}},
                "Exact original source and imported-type PASS")
            evidence=qualification["evidence"]
            require(json.loads(get_blob(evidence["qualified_receipt"]))==q and
                json.loads(get_blob(evidence["source_receipt"]))==q["original"] and
                json.loads(get_blob(evidence["type_receipt"]))==q["imported_type_audit"] and
                audits(get_blob(evidence["source_stdout"]).decode("utf-8"),target["audits"])==
                    q["original"]["printed_axioms"] and
                audits(get_blob(evidence["type_stdout"]).decode("utf-8"),target["audits"])==
                    q["imported_type_audit"]["printed_axioms"],
                "Original source and type receipt text only; no compiler replay")
        else:
            require(snapshot in cache["restored_rows"] and snapshot["module"]==module and
                pin3(snapshot["source"])==row["source"] and snapshot["object"]==row["object"] and
                snapshot["original_qualification"]==qualification and
                snapshot["status"]=="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT" and
                snapshot["original_qualification_scope_unchanged"] is True and
                snapshot["new_full_public_type_credit"]==0,
                "Previously qualified provider actually copied by original19")
            if row["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS":
                require(snapshot in cache["root361_restored_rows"] and
                    qualification["imports"]==row["imports"] and
                    qualification["origin"]==row["original_scope"] and
                    row["original_scope"]["no_compile"] is True and
                    row["original_scope"]["no_replay"] is True and
                    row["original_scope"]["full_public_type_audits_granted"]==0,
                    "External original named-audit scope; no new full-type credit")
            else:
                require(row["kind"]=="QUALIFIED_NATIVE_COPIED_IN_GUARD19" and
                    snapshot in cache["native_restored_rows"],"Unchanged original native scope")
        for name in row["imports"]:
            if name in ready:
                check((imports/(name.replace(".","/")+".olean")).read_bytes(),
                      ready[name]["object"],"Unchanged exact supplier "+name)
        transport=row["transport"];item=row["guard19_member"]
        require(transport["object"]==row["object"] and
            members[item["path"]]==item["pin"]==transport["payload"],
            "Original19 artifact inventory witnesses the exact prior carrier")
        payload=get_blob(transport["payload"])
        if transport["kind"] == "EXACT_ZLIB_ORIGINAL_OBJECT":
            carrier = json.loads(get_blob(transport["carrier_descriptor"]))
            require(module == "P196.Foundations.LychrelDigitSums" and
                    carrier["schema"] == "p196-exact-zlib-object-carrier-v1" and
                    carrier["algorithm"] == transport["algorithm"] == "zlib" and
                    carrier["compressed"] == transport["payload"] and
                    carrier["object"] == row["object"] and
                    row["object"]["bytes"] == 13922984 and
                    transport["retained_path"] == "prior_object_carriers/"+module+".olean.zlib",
                    "Documented exact Foundation compressed carrier, no raw-blob assumption")
            decoder = zlib.decompressobj()
            raw = decoder.decompress(payload, row["object"]["bytes"] + 1)
            require(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
                    "Exactly one complete bounded zlib stream")
        else:
            require(transport["kind"] == "EXACT_RAW_GIT_OBJECT" and
                    transport["payload"] == row["object"] and
                    transport["retained_path"] == "prior_object_carriers/"+module+".olean",
                    "Exact published raw object carrier")
            raw = payload
        check(raw, row["object"], "Authenticated original object "+module)
        dest = imports/(module.replace(".","/")+".olean")
        require(not dest.exists(), "No original object is replaced")
        dest.parent.mkdir(parents=True, exist_ok=True)
        for path,data,pin in ((dest,raw,row["object"]),
                              (OUT/transport["retained_path"],payload,transport["payload"])):
            with path.open("xb") as stream:
                stream.write(data);stream.flush();os.fsync(stream.fileno())
            path.chmod(0o444)
            check(path.read_bytes(), pin, "Exact copied and retained bytes "+module)
        record={"module":module,"source":row["source"],"object":row["object"],
            "status":"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT","kind":row["kind"],
            "original_guard19_cache":d["cache"],"original_guard19_adoption":d["root_adoption"],
            "original_snapshot_locator":row["snapshot_locator"],"original_snapshot_digest":row["snapshot_digest"],
            "original_qualification_locator":row["qualification_locator"],
            "original_qualification_digest":row["qualification_digest"],"retained_carrier":transport,
            "original_qualification_scope_unchanged":True,"new_full_public_type_credit":0,
            "source_compiler_invocations":0,"provider_compiler_invocations":0,
            "imported_type_audit_invocations":0,"original_endpoint_requests":0,
            "old_archive_downloads":0,"historical_registry_or_ledger_writes":0}
        folder=OUT/("restored_"+str(row["index"]));folder.mkdir(exist_ok=False)
        save(folder/"RESTORE_RECEIPT.json",record);emit_cloud_files(folder)
        restored.append(record)
        ready[module]={"source":row["source"],"object":row["object"],
            "index":row["index"],"origin":"ORIGINAL_GUARD19_QUALIFIED_SUBSET_COPIED"}
    require(len(ready)==len(restored)==41 and
        sum(r["object"]["bytes"] for r in restored)==37121016 and
        sum(r["kind"]=="ROOT361_ORIGINAL_NAMED_AUDITS" for r in restored)==21,
        "All41 exact providers; no prior source or type entry")
    (OUT/"PRIOR_PROVIDER_DESCRIPTOR.json").write_bytes(descriptor_raw)
    (OUT/"PRIOR_PROVIDER_ADOPTION.json").write_bytes(get_blob(d["root_adoption"]))
    (OUT/"PRIOR_ARTIFACT_CUSTODY.json").write_bytes(get_blob(d["artifact_custody"]))
    emit_cloud_files(carriers)
    save(OUT/"RESTORED_GUARD19_SUBSET.json",{
        "schema":"P196_ORIGINAL_GUARD20_EXACT_SUBSET_COPY_RESULT_V1",
        "descriptor":m["guard19_snapshot"],"rows":restored,
        "scope_retention":"Immutable whole-row locators and canonical digests; no original scope changed",
        "source_compiler_invocations":0,"provider_compiler_invocations":0,
        "imported_type_audit_invocations":0,"original_endpoint_requests":0,
        "old_archive_downloads":0,"historical_registry_or_ledger_writes":0})
    return ready,restored

