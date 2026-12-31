def validate_inputs(a):
    global CURRENT_MANIFEST
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw);CURRENT_MANIFEST=m
    require(m["schema"]=="P196_ORIGINAL_GUARD3_FOLLOWUP_MANIFEST_V1" and
            m["task"]==a["task"]==TASK and
            m["result_scope"]==a["result_scope"]=="ACTUAL_LEAN_SOURCE_BUILD_ORDERED_AXIOMS_AND_IMPORTED_PUBLIC_TYPES",
            "Exact measured six-source followup scope")
    require(m["limits"]==a["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1},
            "Unchanged per-process native limits")
    for key in ("selection","counts","historical_dependency_authority","current_consumption_context",
                "restoration","guard2_restoration","source_reviews"):
        require(m[key]==a[key],"Authority field "+key)
    require(a["dependency_cache_rebuild_authorized"] is False and
            a["source_invocations_per_identity_in_this_run"]==1 and
            a["prior_fresh_objects_copied"]==9 and a["restored_provider_compiler_invocations"]==0 and
            a["historical_objects_copied"]==a["historical_registry_or_ledger_writes"]==0 and
            a["automatic_retry_allowed"] is False and a["separate_official_object_checker"] is False and
            a["source_reviews"]["all_selected_source_peers_closed"] is True,
            "Nine copy-only providers and six new guards")
    selection_raw=get_blob(m["selection"]);s=json.loads(selection_raw)
    require(s["schema"]=="P196_ORIGINAL_GUARD3_FOLLOWUP_SELECTION_V1" and
            all(s[key]==m[key] for key in ("build_order","counts","limits","restoration",
                "guard2_restoration","source_bundle","public_types","source_reviews")),
            "Exact six-source selection")
    history=json.loads(get_blob(m["historical_dependency_authority"]))
    require(history["status"]=="ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE" and
            history["count"]==len(history["records"])==47 and history["provider_native_calls"]==0,
            "Literal historical reference only")
    ledger=json.loads(get_blob(m["current_consumption_context"]))
    consumed=ledger["consumed_source_ids"]
    require(len(consumed)==len(set(consumed))==ledger["count"]==803,"Pinned earlier consumed context")
    restoration=json.loads(get_blob(m["restoration"]))
    prior1=json.loads(get_blob(restoration["original_manifest"]))
    batch1=json.loads(get_blob(restoration["batch"]))
    r2=json.loads(get_blob(m["guard2_restoration"]))
    prior=json.loads(get_blob(r2["original_manifest"]))
    batch=json.loads(get_blob(r2["batch"]))
    require(prior1["runtime"]==prior["runtime"]==m["runtime"] and
            prior1["limits"]==prior["limits"]==m["limits"],"Same original toolchain and limits")
    require(prior["restoration"]==m["restoration"] and
            batch1["run_id"]==52932851288 and batch1["head"]=="56565d7b06b2dcefe605af6047f0139a7272a8fd" and
            batch1["attempt"]==1 and batch1["manifest"]==restoration["original_manifest"] and
            batch1["selection"]==restoration["original_selection"] and
            [r["index"] for r in batch1["results"]]==list(range(8)) and
            [r["status"] for r in batch1["results"]]==["PASS"]*7+["REJECTED"],
            "Exact first original evidence retained")
    require(batch["run_id"]==52936714817 and batch["head"]=="c0bf360d6f944af9b646794a78ab0c9a099430eb" and
            batch["attempt"]==1 and batch["manifest"]==r2["original_manifest"] and
            batch["selection"]==r2["original_selection"] and
            [r["index"] for r in batch["results"]]==[0,1,2,3] and
            [r["status"] for r in batch["results"]]==["PASS","PASS","REJECTED","REJECTED"] and
            [r["index"] for r in batch["uninvoked"]]==[4,5,6,7] and
            all(r["status"]=="EXPLICIT_UNINVOKED" and r["compiler_invocations"]==0 for r in batch["uninvoked"]) and
            batch["source_compiler_invocations"]==4 and batch["dependency_cache_compiler_invocations"]==2 and
            batch["new_guard_source_compiler_invocations"]==2 and batch["prior_fresh_objects_copied"]==7 and
            batch["restored_provider_compiler_invocations"]==0 and
            batch["imported_type_audit_compiler_invocations"]==1 and
            batch["imported_type_audit_results"]==[r2["prior_core_type_audit"]["receipt"]] and
            r2["prior_core_type_audit"]["receipt"]["status"]=="PASS" and
            r2["prior_core_type_audit"]["receipt"]["public_type_count"]==19,
            "Measured Guard2 two pass, two consumed failures, four uninvoked and prior Core19")
    entered={r["source"]["git_blob"] for r in batch1["results"]+batch["results"]}
    uninvoked={r["index"]:r for r in batch["uninvoked"]}
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==6 and
            ids==a["source_ids"]==a["new_guard_source_ids"] and a["dependency_cache_source_ids"]==[],
            "Exactly six new-guard source processes")
    require(not set(ids).intersection(entered) and not set(ids).intersection(consumed),
            "No successful-provider or consumed-source reentry")
    require(m["counts"]=={"restored_fresh_objects":9,"restored_object_bytes":18538448,"restored_original_ordered_axioms":167,"prior_core_public_types":19,"dependency_cache_sources":0,"new_guard_sources":6,"source_processes_max":6,"dependency_ordered_axioms":0,"new_guard_ordered_axioms":57,"total_source_ordered_axioms":57,"source_bytes":46721,"imported_type_audits_max":6,"core_public_types":0,"new_public_types":76},"Exact six-source and nine-object totals")
    require(sum(t["source"]["bytes"] for t in targets)==46721 and
            sum(len(t["audits"]) for t in targets)==57,"Exact selected source and audit totals")
    bundle=json.loads(get_blob(m["source_bundle"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD3_EXACT_SOURCE_BUNDLE_V1" and
            len(bundle["rows"])==6 and bundle["source_byte_total"]==46721,"Whole six-source carrier")
    seen={r["module"] for r in restoration["rows"]+r2["rows"]}
    require(len(seen)==9 and [r["module"] for r in restoration["rows"]]==
            [r["module"] for r in prior1["build_order"][:7]] and
            [r["module"] for r in r2["rows"]]==[r["module"] for r in prior["build_order"][:2]],
            "Exact nine copied cache modules")
    for i,t in enumerate(targets):
        source=get_blob(t["source"]);text=source.decode("utf-8")
        require(t["index"]==t["new_subject_index"]==i and t["role"]=="new_guard_source" and
                t["relative_source"]==t["module"].replace(".","/")+".lean" and
                t["original_guard2_index"]==i+2 and
                t["historical_guard2_descriptor"]==prior["build_order"][i+2] and
                t["original_guard2_source"]==prior["build_order"][i+2]["source"],
                "Exact current and preserved historical subject bindings")
        require(imports_of(source)==t["imports"]==prior["build_order"][i+2]["imports"] and
                all(n in seen or n in OFFICIAL_SDK_MODULES for n in t["imports"]),"Closed followup imports")
        require([x for x in text.splitlines() if x.startswith("set_option ")]==t["options"] and
                [x for x in text.splitlines() if x.startswith("#print axioms ")]==t["literal_ordered_audits"] and
                t["audits"]==prior["build_order"][i+2]["audits"],
                "Exact preserved options and ordered source audits")
        row=bundle["rows"][i]
        require(row["module"]==t["module"] and row["source"]==t["source"] and
                row["role"]==t["role"] and row["full_source"].encode("utf-8")==source,"Whole exact source")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b",text,re.M),
                "No new-source proof bypass")
        if i<2:
            old=get_blob(t["original_guard2_source"]).decode("utf-8")
            inv=json.loads(get_blob(t["measured_repair"]["inverse"]))
            require(batch["results"][i+2]["source"]==t["original_guard2_source"] and
                    t["original_guard2_disposition"]=="REJECTED" and
                    t["status"]=="FRESH_MEASURED_REPAIR_UNCOMPILED","Exact consumed predecessor")
            if i==0:
                require(inv["before"]==t["original_guard2_source"] and inv["after"]==t["source"] and
                        inv["full_before"]==old and inv["full_after"]==text and
                        inv["original_receipt"]==t["measured_repair"]["original_receipt"] and
                        inv["original_stdout"]==t["measured_repair"]["original_stdout"],
                        "Exact Product repair inverse")
                ops=[inv["operation"]]
            else:
                require(inv["original"]==t["original_guard2_source"] and inv["successor"]==t["source"] and
                        inv["original_source"]==old and inv["successor_source"]==text,
                        "Exact Numeric repair inverse")
                ops=inv["operations"]
            repaired=old
            for op in ops:
                require(repaired.count(op["before"])==1,"Unique measured repair region")
                repaired=repaired.replace(op["before"],op["after"],1)
            require(repaired==text and len(ops)==(1 if i==0 else 3),"Whole exact measured successor")
        else:
            previous=uninvoked[i+2]
            require(previous["module"]==t["module"] and previous["source"]==t["source"]==
                    t["original_guard2_source"] and t["original_guard2_disposition"]=="EXPLICIT_UNINVOKED" and
                    t["status"]=="UNCHANGED_EXPLICIT_UNINVOKED","Unchanged prior no-entry source")
        seen.add(t["module"])
    types=json.loads(get_blob(m["public_types"]))
    require(types["schema"]=="P196_ORIGINAL_GUARD3_PUBLIC_TYPE_CONTRACTS_V1" and
            len(types["core"]["rows"])==19 and [len(x["rows"]) for x in types["new_modules"]]==[15,18,18,9,6,10],
            "Retained Core reference and76 new public types")
    drivers=m["new_source_public_type_audits"]
    require(len(drivers)==6 and drivers==types["drivers"] and
            m["prior_core_public_type_audit"]==r2["prior_core_type_audit"] and
            m["public_type_audits_by_module"]==dict(zip([t["module"] for t in targets],drivers)),
            "Six current imported-type drivers; passed Core19 is not rerun")
    for i,d in enumerate(drivers):
        require(types["new_modules"][i]["module"]==targets[i]["module"] and
                types["new_modules"][i]["source"]==targets[i]["source"],"Current public-type source binding")
        text=get_blob(d["source"]).decode("utf-8")
        require([x for x in text.splitlines() if x.startswith("#print axioms ")]==
                ["#print axioms "+name for name in d["audits"]],"Exact imported-type ordered audits")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M),
                "No imported-type proof bypass")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{"status":"EXACT_NINE_OBJECT_RESTORES_PLUS_SIX_NEW_SOURCE_BUILDS",
        "selection":m["selection"],"restoration":m["restoration"],"guard2_restoration":m["guard2_restoration"],
        "prior_batches":[restoration["batch"],r2["batch"]],"source_bundle":m["source_bundle"],
        "public_types":m["public_types"],"prior_fresh_objects_to_copy":9,
        "restored_provider_compiler_invocations":0,"prior_core_type_audit_reexecutions":0,
        "historical_registry_or_ledger_writes":0,"private_library_transfer_used":False})
    return m
