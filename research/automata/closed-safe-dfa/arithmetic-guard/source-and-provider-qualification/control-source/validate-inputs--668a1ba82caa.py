def validate_inputs(a):
    global CURRENT_MANIFEST
    def pin3(p): return {k:p[k] for k in ("git_blob","bytes","sha256")}
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw)
    require(m["schema"]=="P196_ORIGINAL_GUARD22_NATIVE_MANIFEST_V1" and
            m["task"]==a["task"]==TASK and a["manifest"]==MANIFEST_PIN,
            "Exact current manifest and Root authority")
    for key in ("selection","counts","limits","guard20_snapshot","restoration_helper",
                "current_consumption_context","source_bundle","public_types",
                "current_dependency_bindings","source_reviews","prior_carrier_catalog",
                "current_owner_overlay","workflow_path","activation_path","guard21_snapshot",
                "copy_only_carrier_import","saved_provider_component_peer","global_pool_accounting"):
        require(m[key]==a[key], "Authority field "+key)
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1} and
            a["dependency_cache_rebuild_authorized"] is False and
            a["dependency_cache_source_ids"]==[] and
            a["source_invocations_per_identity_in_this_run"]==1 and
            a["prior_qualified_objects_copied"]==48 and
            a["native_qualified_objects_copied"]==24 and
            a["root361_qualified_objects_copied"]==24 and
            a["saved_git_qualified_objects_copied"]==45 and
            a["new_external_carrier_objects_copied"]==3 and
            a["new_external_archive_acquisitions"]==3 and
            a["root361_new_full_public_type_credit"]==0 and
            all(a[key]==0 for key in ("restored_provider_compiler_invocations",
                "prior_imported_type_audit_reexecutions","old_archive_downloads",
                "old_original_endpoint_requests","historical_registry_or_ledger_writes")) and
            a["automatic_retry_allowed"] is False and
            a["separate_official_object_checker"] is False,
            "Fixed fresh-source entry, no prior proof or audit replay")
    selection_raw=get_blob(m["selection"]);s=json.loads(selection_raw)
    require(s["schema"]=="P196_ORIGINAL_GUARD22_EXACT_SELECTION_V1" and
            s["status"]=="FIXED_FIVE_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY" and
            {k:v for k,v in s.items() if k not in ("schema","status")}==
            {k:v for k,v in m.items() if k not in ("schema","selection")},
            "Literal immutable selection and manifest")
    expected_counts={"restored_qualified_objects":48,"native_qualified_objects":24,"external_original_objects":24,"restored_object_bytes":39372480,"native_object_bytes":29968016,"external_object_bytes":9404464,"saved_git_objects":45,"saved_git_object_bytes":38902688,"saved_git_payload_bytes":29603065,"first_carrier_objects":3,"first_carrier_object_bytes":469792,"new_external_archive_acquisitions":3,"external_new_full_public_type_credit":0,"dependency_cache_sources":0,"new_guard_sources":5,"source_processes_max":5,"source_bytes":56700,"total_source_ordered_axioms":22,"new_public_types":36,"imported_type_audits_max":5,"driver_bytes":22323,"bounded_computational_sources":0,"quarantined_objects":0,"quarantined_type_audits":0,"old_source_or_type_replays":0}
    require(m["counts"]==expected_counts and
            m["workflow_path"]==WORKFLOW_PATH and m["checkpoint_root"]==CHECKPOINT_ROOT and
            m["activation_path"]==ACTIVATION_PATH and
            m["automatic_retry_allowed"] is False and
            m["separate_official_object_checker"] is False,
            "Exact fixed48/five/36/22 scope")
    d=json.loads(get_blob(m["guard20_snapshot"]))
    helper=get_blob(m["restoration_helper"]).decode("utf-8")
    require(helper in Path(__file__).read_text(encoding="utf-8"),
            "Exact independently reviewable literal restoration function")
    component=m["copy_only_carrier_import"]
    carrier=json.loads(get_blob(component["descriptor"]))
    interface=json.loads(get_blob(component["interface"]))
    carrier_peer=json.loads(get_blob(component["independent_peer"]))
    saved_peer=json.loads(get_blob(m["saved_provider_component_peer"]))
    require(component["artifact_ids"]==carrier["allowed_artifacts"]==
                [18347819412,18348108675,18355108777] and
            component["modules"]==[p["module"] for p in carrier["providers"]] and
            component["evidence_directory"]=="COPY_ONLY_CARRIER_IMPORT" and
            component["result_path"]=="COPY_ONLY_CARRIER_IMPORT/COPY_ONLY_CARRIER_IMPORT_RESULT.json" and
            component["object_count"]==3 and component["object_bytes"]==469792 and
            component["new_external_archive_acquisitions"]==3 and
            component["existing_guard_1_through_21_endpoint_rereads"]==0 and
            component["new_full_public_type_credit"]==0 and
            component["new_object_payloads"]=="EMIT_IN_FULL" and
            component["failed_copy_stops_source_entry"] is True and
            carrier["official_runtime"]==m["runtime"] and
            interface["helper"]==carrier_peer["current"]["helper"]==component["helper"] and
            interface["descriptor"]==carrier_peer["current"]["descriptor"]==component["descriptor"] and
            carrier_peer["current"]["interface"]==component["interface"] and
            carrier_peer["status"]=="CLOSED_CURRENT_COMPONENT_NO_EXECUTION" and
            saved_peer["current"]["helper"]==m["restoration_helper"] and
            saved_peer["current"]["descriptor"]==m["guard20_snapshot"] and
            saved_peer["current"]["catalogue"]==m["prior_carrier_catalog"] and
            saved_peer["status"]=="CLOSED_UNCHANGED_CURRENT_COMPONENT_NO_EXECUTION" and
            get_blob(component["wrapper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8"),
            "Two exact closed copy components; new archives are separate from saved Git reuse")
    get_blob(component["helper"])
    consumed=json.loads(get_blob(m["current_consumption_context"]))
    previous=json.loads(get_blob(consumed["prior_context"]))
    parent_batch=json.loads(get_blob(consumed["guard21_batch"]))
    parent_adoption=json.loads(get_blob(consumed["guard21_adoption"]))
    inventory=json.loads(get_blob(consumed["guard21_inventory"]))
    snapshot=m["guard21_snapshot"]
    require(consumed["schema"]=="P196_GUARD22_EXACT_SOURCE_NONREENTRY_CONTEXT_V1" and
            consumed["status"]=="DATA_ONLY_NO_LEDGER_REWRITE" and
            previous["count"]==len(previous["excluded_source_ids"])==
                len(set(previous["excluded_source_ids"]))==921 and
            consumed["prior_count"]==921 and consumed["count"]==925 and
            consumed["guard21_batch"]==snapshot["batch"] and
            consumed["guard21_adoption"]==snapshot["adoption"] and
            consumed["guard21_inventory"]==snapshot["inventory"] and
            parent_adoption["batch"]==snapshot["batch"] and
            parent_adoption["cache"]==snapshot["cache"] and
            parent_adoption["observation"]==snapshot["observation"] and
            parent_adoption["status"]==
                "TWO_NEW_NATIVE_OBJECTS_AND_EXACT_IMPORTED_TYPES_ACCEPTED_TWO_WHOLE_SOURCE_REJECTIONS_PRESERVED",
            "Exact executed Guard21 nonreentry authority")
    entered=consumed["entered_guard21"]
    require([r["index"] for r in entered]==[r["index"] for r in parent_batch["results"]]==list(range(4)) and
            [r["source"] for r in entered]==[pin3(r["source"]) for r in parent_batch["results"]] and
            [r["status"] for r in entered]==[r["status"] for r in parent_batch["results"]]==
                ["REJECTED","REJECTED","PASS","PASS"] and
            consumed["entered_guard21_count"]==len(entered)==4 and
            consumed["excluded_source_ids"]==previous["excluded_source_ids"]+
                [r["source"]["git_blob"] for r in entered] and
            len(set(consumed["excluded_source_ids"]))==925 and
            consumed["guard21_uninvoked"]==parent_batch["uninvoked"]==[],
            "Add exactly all four actual Guard21 entries; none was uninvoked")
    members={r["path"]:r["pin"] for r in inventory["members"]}
    for row in entered:
        require(members[row["consumed"]["path"]]==row["consumed"]["pin"] and
                members[row["started"]["path"]]==row["started"]["pin"],
                "Exact original consumption and process-start members")
        marker=json.loads(get_blob(row["consumed"]["pin"]))
        started=json.loads(get_blob(row["started"]["pin"]))
        require(pin3(marker["target"]["source"])==row["source"]==pin3(started["source"]) and
                marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                marker["reentry_allowed"] is False and
                started["module"]==row["module"] and
                started["new_guard_source_compiler_invocations"]==1 and
                started["dependency_cache_compiler_invocations"]==0,
                "Actual original process entry, not a blocked source")
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==5 and
            ids==a["source_ids"]==a["new_guard_source_ids"] and
            not set(ids).intersection(consumed["excluded_source_ids"]) and
            sum(t["source"]["bytes"] for t in targets)==56700 and
            [t["public_type_count"] for t in targets]==[11,3,9,5,8] and
            [len(t["audits"]) for t in targets]==[6,3,3,4,6],
            "Exact five fresh identities, preserved type and audit counts")
    CURRENT_MANIFEST=m
    graph=json.loads(get_blob(m["current_dependency_bindings"]))
    expected_providers=[{k:row[k] for k in ("module","source","object","imports","kind")}
                        for row in d["rows"]]+[
                        {**{k:row[k] for k in ("module","source","object","imports")},
                         "kind":"ROOT361_ORIGINAL_NAMED_AUDITS"} for row in carrier["providers"]]
    require(graph["schema"]=="P196_ORIGINAL_GUARD22_EXACT_DEPENDENCIES_V1" and
            graph["guard20_snapshot"]==m["guard20_snapshot"] and
            graph["first_carrier_descriptor"]==component["descriptor"] and
            graph["providers"]==expected_providers and
            graph["selected"]==[{k:t[k] for k in ("index","module","source","imports")}
                                for t in targets] and
            graph["counts"]=={"providers":48,"native":24,"external":24,"saved_git_providers":45,"first_carrier_providers":3,"selected":5,"modules":53,"missing":0,"cycles":0,"unnecessary":0},
            "Exact current dependency cone")
    seen=set(OFFICIAL_SDK_MODULES)
    for provider in graph["providers"]:
        require(provider["module"] not in seen and
                all(name in seen for name in provider["imports"]),
                "Topological qualified original provider")
        seen.add(provider["module"])
    require(len(seen)-len(OFFICIAL_SDK_MODULES)==48, "Exactly48 unique providers")
    bundle=json.loads(get_blob(m["source_bundle"]))
    types=json.loads(get_blob(m["public_types"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD22_COMPLETE_SOURCE_BUNDLE_V1" and
            len(bundle["rows"])==5 and bundle["source_bytes"]==56700 and bundle["driver_bytes"]==22323 and
            types["schema"]=="P196_GUARD22_EXACT_36_IMPORTED_PUBLIC_TYPE_BINDINGS_V1" and
            types["status"]=="SOURCE_AND_DRIVER_LITERAL_BINDINGS_NO_EXECUTION" and
            types["counts"]=={"sources":5,"source_bytes":56700,"driver_bytes":22323,"public_types":36,"ordered_audits":22} and
            len(types["modules"])==5 and len(types["rows"])==36 and
            m["new_source_public_type_audits"]==[t["public_type_audit"] for t in targets] and
            m["public_type_audits_by_module"]=={t["module"]:t["public_type_audit"] for t in targets},
            "Complete literal five-source and36 imported-type binding")
    owner=json.loads(get_blob(m["current_owner_overlay"]))
    require(owner["schema"]=="P196_GUARD22_EXACT_CURRENT_OWNER_OVERLAY_V1" and
            owner["guard20_adoption"]==d["root_adoption"] and
            owner["guard21_adoption"]==snapshot["adoption"] and
            owner["first_carrier_descriptor"]==component["descriptor"] and
            m["global_pool_accounting"]=={"available_current_provider_count":50,
                "required_prior_object_count":48,"omitted_available_current":2,
                "historical_qualified_omissions_retained":48,"omitted_qualified_objects":50,
                "unselected_current_native_objects":owner["unselected_guard21_qualifications"]} and
            owner["unselected_guard21_qualifications"]==[
                {k:r[k] for k in ("module","source","object")} for r in parent_adoption["accepted"]] and
            owner["provider_owners"]==graph["providers"] and owner["selected_owners"]==graph["selected"] and
            owner["prior_source_or_driver_replays"]==0 and
            owner["historical_author_api_mutations"]==0,
            "Explicit current source ownership; historical pending APIs remain unchanged")
    for i,t in enumerate(targets):
        source=get_blob(t["source"]);text=source.decode("utf-8")
        row=bundle["rows"][i];driver=t["public_type_audit"]
        driver_raw=get_blob(driver["source"]);driver_text=driver_raw.decode("utf-8")
        require(t["index"]==t["new_subject_index"]==row["index"]==i and
                t["role"]==row["role"]=="new_guard_source" and
                t["relative_source"]==t["module"].replace(".","/")+".lean" and
                row["source"]==t["source"] and row["module"]==t["module"] and
                row["full_source"].encode("utf-8")==source and
                row["driver"]==driver and row["full_driver"].encode("utf-8")==driver_raw,
                "Exact whole current source and driver")
        require(t["module"] not in seen and imports_of(source)==t["imports"] and
                all(name in seen for name in t["imports"]) and
                [x for x in text.splitlines() if x.startswith("set_option ")]==t["options"] and
                [x.removeprefix("#print axioms ") for x in text.splitlines() if x.startswith("#print axioms ")]==t["literal_ordered_audits"] and
                all(cmd==name or
                    cmd==name.removeprefix(t["audit_namespace"]+".")
                    for cmd,name in zip(t["literal_ordered_audits"],t["audits"])) and
                len(t["literal_ordered_audits"])==len(t["audits"]),
                "Exact imports, options and ordered source audits")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M) and
                not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",driver_text,re.M),
                "No new-source or imported-driver proof bypass")
        api=json.loads(get_blob(t["author_api"]));peer=json.loads(get_blob(t["independent_peer"]))
        binding=t["source_authority_binding"]
        require(pin3(select_path(api,binding["api_source_path"]))==
                pin3(select_path(peer,binding["peer_source_path"]))==t["source"] and
                peer["status"]==binding["peer_status"],
                "Exact independently reviewed current source")
        db=t["driver_authority"];dp=json.loads(get_blob(db["independent_peer"]))
        require(pin3(select_path(dp,db["peer_driver_path"]))==driver["source"] and
                dp["status"]==db["peer_status"] and
                pin3(select_path(api,db["api_driver_path"]))==driver["source"] and
                (db["api_driver_text_path"] is None or
                 select_path(api,db["api_driver_text_path"])==driver_text),
                "Exact unchanged independently reviewed full-type driver")
        require(m["source_reviews"]["subjects"][i]=={"module":t["module"],"source":t["source"],
                "author_api":t["author_api"],"independent_peer":t["independent_peer"],
                "source_authority_binding":binding,"driver_authority":db},
                "Current closed source and driver review bindings")
        expected_status=["FRESH_MEASURED_REPAIR_UNCOMPILED",
            "FRESH_MEASURED_REPAIR_UNCOMPILED","FRESH_NEW_SOURCE_UNCOMPILED",
            "FRESH_NEW_SOURCE_UNCOMPILED","FRESH_NEW_SOURCE_UNCOMPILED"][i]
        require(t["status"]==expected_status and
                t["evidence_kind"]=="LEAN_THEOREM_AND_DEFINITION_SOURCE",
                "Five exact proof sources only, no computational probe")
        require(driver==m["new_source_public_type_audits"][i] and
                driver["relative_source"]==driver["module"].replace(".","/")+".lean" and
                imports_of(driver_raw)==[t["module"]] and
                driver["public_type_count"]==t["public_type_count"] and
                driver["audits"]==t["audits"] and
                [x.removeprefix("#print axioms ") for x in driver_text.splitlines() if x.startswith("#print axioms ")]==
                    driver["literal_ordered_audits"] and
                len(driver["literal_ordered_audits"])==len(driver["audits"]) and
                all(cmd==name or
                    cmd==name.removeprefix(t["audit_namespace"]+".")
                    for cmd,name in zip(driver["literal_ordered_audits"],driver["audits"])) and
                len(re.findall(r"^example\b",driver_text,re.M))==driver["public_type_count"],
                "Exact complete imported-type examples and ordered labels")
        tm=types["modules"][i]
        declarations=[x for x in select_path(api,t["type_authority"]["declarations_path"])
                      if x["visibility"]=="public"]
        contracts=[x for x in types["rows"] if x["source_index"]==i]
        require(tm["source_index"]==i and tm["module"]==t["module"] and
                tm["namespace"]==t["audit_namespace"] and pin3(tm["source"])==t["source"] and
                pin3(tm["driver"])==driver["source"] and tm["api"]==t["author_api"] and
                tm["ordered_qualified_audits"]==t["audits"] and
                tm["source_literal_audits"]==t["literal_ordered_audits"] and
                tm["driver_literal_audits"]==driver["literal_ordered_audits"] and
                len(contracts)==len(declarations)==t["public_type_count"]==tm["public_type_count"],
                "All public declarations have complete source and imported-type contracts")
        for j,(contract,declaration) in enumerate(zip(contracts,declarations)):
            parts=re.findall(r"[A-Za-z_][A-Za-z0-9_]*|[0-9]+",contract["api_declaration_locator"])
            path=[int(p) if p.isdigit() else p for p in parts]
            require(select_path(api,path)==declaration and
                    contract["type_index"]==j and contract["module"]==t["module"] and
                    pin3(contract["source"])==t["source"] and pin3(contract["driver"])==driver["source"] and
                    contract["qualified_name"]==declaration["qualified_name"] and
                    contract["complete_source_header"]==declaration["full_header"] and
                    contract["complete_source_type"]==declaration["full_type"] and
                    contract["complete_source_header"] in text and
                    contract["complete_imported_example"] in driver_text and
                    contract["complete_imported_example"].startswith("example") and
                    contract["qualified_name"] in contract["complete_imported_example"] and
                    contract["imported_example_header"] in contract["complete_imported_example"],
                    "Exact complete public type and unchanged whole driver example")
        seen.add(t["module"])
    all_rows={row["module"]:row for row in graph["providers"]+graph["selected"]}
    reached=set()
    def visit(name):
        if name in OFFICIAL_SDK_MODULES or name in reached: return
        require(name in all_rows,"No missing import")
        reached.add(name)
        for imported in all_rows[name]["imports"]: visit(imported)
    for t in targets: visit(t["module"])
    require(reached==set(all_rows) and len(reached)==53 and
            graph["module_order"]==[p["module"] for p in graph["providers"]]+
                [t["module"] for t in targets],
            "Exact necessary53-module cone, no extra prior object")
    (OUT/"MANIFEST.json").write_bytes(raw)
    (OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{
        "status":"EXACT_FIXED48_FIVE_SOURCE_INPUTS_VERIFIED",
        "selection":m["selection"],"source_bundle":m["source_bundle"],
        "public_types":m["public_types"],"guard20_snapshot":m["guard20_snapshot"],
        "restoration_helper":m["restoration_helper"],
        "current_consumption_context":m["current_consumption_context"],
        "current_dependency_bindings":m["current_dependency_bindings"],
        "providers_to_copy":48,"native_providers_to_copy":24,"external_providers_to_copy":24,
        "provider_object_bytes":39372480,"saved_git_objects_to_copy":45,
        "first_carrier_objects_to_copy":3,"new_external_archive_acquisitions_planned":3,
        "copy_only_carrier_import":component,"guard21_snapshot":snapshot,
        "new_sources":5,"new_source_bytes":56700,
        "new_full_public_types":36,"new_ordered_source_audits":22,
        "excluded_previously_entered_or_qualified_source_ids":925,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "external_new_full_public_type_credit":0,"old_archive_downloads":0,
        "old_original_endpoint_requests":0,"historical_registry_or_ledger_writes":0})
    CURRENT_MANIFEST=m
    return m

