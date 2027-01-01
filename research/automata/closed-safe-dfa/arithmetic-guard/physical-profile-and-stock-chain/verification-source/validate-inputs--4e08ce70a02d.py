def validate_inputs(a):
    global CURRENT_MANIFEST
    def pin3(p): return {k:p[k] for k in ("git_blob","bytes","sha256")}
    def utf16_slice(text,start,end):
        return text.encode("utf-16-le")[2*start:2*end].decode("utf-16-le")
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw)
    require(m["schema"]=="P196_ORIGINAL_GUARD26_NATIVE_MANIFEST_V1" and
        m["task"]==a["task"]==TASK and a["manifest"]==MANIFEST_PIN,
        "Exact current manifest and Root authority")
    shared=("selection","counts","limits","runtime","prior_descriptor","saved_carrier_catalog",
        "restoration_helper","adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard25_retention",
        "guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","current_consumption_context",
        "source_bundle","public_types","current_dependency_bindings","source_reviews",
        "workflow_path","checkpoint_root","activation_path","global_qualification_policy","owner_freeze")
    require(all(m[k]==a[k] for k in shared),"Literal Root-frozen current inputs")
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1} and
        a["dependency_cache_rebuild_authorized"] is False and a["dependency_cache_source_ids"]==[] and
        a["source_invocations_per_identity_in_this_run"]==1 and
        a["prior_qualified_objects_copied"]==39 and a["saved_git_qualified_objects_copied"]==39 and
        a["native_qualified_objects_copied"]==14 and a["root361_qualified_objects_copied"]==25 and
        a["new_external_carrier_objects_copied"]==0 and a["new_external_archive_acquisitions"]==0 and
        all(a[k]==0 for k in ("root361_new_full_public_type_credit","restored_provider_compiler_invocations",
            "prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests",
            "historical_registry_or_ledger_writes")) and
        a["automatic_retry_allowed"] is False and a["separate_official_object_checker"] is False,
        "One fresh six-source batch, no prior proof or audit replay")
    selection_raw=get_blob(m["selection"]);selection=json.loads(selection_raw)
    require(selection["schema"]=="P196_ORIGINAL_GUARD26_EXACT_SELECTION_V1" and
        selection["status"]=="FIXED_SIX_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY" and
        {k:v for k,v in selection.items() if k not in ("schema","status")}==
        {k:v for k,v in m.items() if k not in ("schema","selection")},
        "Literal immutable selection and manifest")
    expected_counts={"restored_qualified_objects":39,"native_qualified_objects":14,"external_original_objects":25,"restored_object_bytes":30611144,"native_object_bytes":20717808,"external_object_bytes":9893336,"saved_git_objects":39,"saved_git_object_bytes":30611144,"saved_git_payload_bytes":21311521,"first_carrier_objects":0,"first_carrier_object_bytes":0,"new_external_archive_acquisitions":0,"external_new_full_public_type_credit":0,"dependency_cache_sources":0,"new_guard_sources":6,"source_processes_max":6,"source_bytes":76964,"total_source_ordered_axioms":31,"new_public_types":78,"imported_type_audits_max":6,"driver_bytes":28990,"bounded_computational_sources":0,"quarantined_objects":0,"quarantined_type_audits":0,"old_source_or_type_replays":0}
    require(m["counts"]==expected_counts and m["workflow_path"]==WORKFLOW_PATH and
        m["checkpoint_root"]==CHECKPOINT_ROOT and m["activation_path"]==ACTIVATION_PATH and
        m["automatic_retry_allowed"] is False and m["separate_official_object_checker"] is False and
        m["runtime"]["archive"]["sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
        m["runtime"]["executable"]["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
        "Exact selected39/six/78/31 scope and official runtime")
    require(get_blob(m["restoration_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8"),
        "Exact separately reviewed saved38 restoration section")
    d=json.loads(get_blob(m["prior_descriptor"]))
    catalog=json.loads(get_blob(m["saved_carrier_catalog"]))
    adopted=json.loads(get_blob(m["adopted_guard25_descriptor"]))
    ap=adopted["provider"]
    require(get_blob(m["adopted_guard25_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        adopted["parent_saved38"]["descriptor"]==m["prior_descriptor"] and
        adopted["parent_saved38"]["catalogue"]==m["saved_carrier_catalog"] and
        adopted["parent_saved38"]["helper"]==m["restoration_helper"] and
        adopted["authorities"]==m["guard25_consumption_snapshot"] and
        ap["index"]==38 and ap["module"]=="P196.CarrySwitchRunPairing" and
        m["adopted_guard25_retention"]=={"path":ap["retained_path"],"pin":ap["object"]},
        "Exact additive previously-admitted source0 restoration")
    snapshot=m["guard23_snapshot"]
    require(all(d["authorities"]["guard23_"+k]==snapshot[k] for k in
        ("adoption","cache","batch","inventory","custody","observation","cloud_inventory","copy1_result")),
        "Exact original23 saved authority and retained Normalize evidence")
    snapshot=m["guard25_consumption_snapshot"]
    consumed=json.loads(get_blob(m["current_consumption_context"]))
    previous_pin={"git_blob":"59fb8eac19c681cf9d429c6873a2d5b17549c07d","bytes":49995,"sha256":"308baffac4225f7b6a281fc0426ad2dadd0b8bc2317fc3b2c29abc49ac15735a"}
    require(consumed["prior_context"]==previous_pin,
        "Root context references the exact complete prior932 pin")
    previous=json.loads(get_blob(previous_pin))
    old_batch=json.loads(get_blob(snapshot["batch"]));adoption=json.loads(get_blob(snapshot["adoption"]))
    inventory=json.loads(get_blob(snapshot["inventory"]));custody=json.loads(get_blob(snapshot["custody"]))
    require(consumed["schema"]=="P196_CURRENT_ORIGINAL_GUARD26_CONSUMPTION_CONTEXT_V1" and
        consumed["status"]=="ACTUAL_ORIGINAL25_COMPLETE_PARTITION_EXCLUDED" and
        consumed["prior_count"]==previous["count"]==len(previous["excluded_source_ids"])==
            len(set(previous["excluded_source_ids"]))==932 and
        consumed["count"]==934 and consumed["guard25_batch"]==snapshot["batch"] and
        consumed["guard25_adoption"]==snapshot["adoption"] and consumed["guard25_inventory"]==snapshot["inventory"] and
        consumed["guard25_observation"]==adoption["observation"]==snapshot["observation"] and
        adoption["original_custody"]==snapshot["custody"] and
        adoption["status"]=="COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED" and
        len(adoption["source_and_type_admissions"])==1 and adoption["findings"]==[] and
        custody["original_inventory"]==snapshot["inventory"] and
        custody["original_run"]["run_id"]==old_batch["run_id"] and
        custody["original_run"]["head"]==old_batch["head"],
        "Preserve original25 rejection and all earlier nonreentry identities")
    entered=consumed["entered_guard25"]
    require(entered==adoption["consumed"] and
        [r["index"] for r in entered]==[r["index"] for r in old_batch["results"]]==[0,1] and
        [r["source"] for r in entered]==[pin3(r["source"]) for r in old_batch["results"]] and
        [r["status"] for r in old_batch["results"]]==["PASS","REJECTED"] and
        old_batch["results"][0]["original"]["status"]=="PASS" and
        old_batch["results"][1]["original"]["status"]=="REJECTED" and
        old_batch["results"][0]["usable_fresh_object"] is True and
        old_batch["results"][1]["usable_fresh_object"] is False and
        len(old_batch["imported_type_audit_results"])==1 and
        old_batch["imported_type_audit_results"][0]["status"]=="PASS" and
        consumed["entered_guard25_count"]==len(entered)==2 and
        consumed["excluded_source_ids"]==previous["excluded_source_ids"]+
            [r["source"]["git_blob"] for r in entered] and
        len(set(consumed["excluded_source_ids"]))==934 and
        consumed["guard25_uninvoked"]==adoption["uninvoked"] and
        [r["index"] for r in consumed["guard25_uninvoked"]]==
            [r["index"] for r in old_batch["uninvoked"]]==list(range(2,7)) and
        [r["source"] for r in consumed["guard25_uninvoked"]]==
            [pin3(r["source"]) for r in old_batch["uninvoked"]],
        "Add only the two actually entered sources; preserve five uninvoked identities")
    members={r["path"]:r["pin"] for r in inventory["files"]}
    require(members["control_evidence/BATCH_RECEIPT.json"]==snapshot["batch"] and
        members["control_evidence/FRESH_CACHE_MANIFEST.json"]==snapshot["cache"],
        "Exact original batch and cache inventory members")
    for row in entered:
        folder="source_"+str(row["index"])
        require(members[folder+"/SOURCE_CONSUMED.json"]==row["marker"],
            "Original scope-entry marker identity")
        marker=json.loads(get_blob(row["marker"]))
        started=json.loads(get_blob(members[folder+"/PROCESS_STARTED.json"]))
        require(pin3(marker["target"]["source"])==row["source"]==pin3(started["source"]) and
            marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and marker["reentry_allowed"] is False and
            row["reentry_allowed"] is False and started["module"]==row["module"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0,
            "Actual original25 process entry, never a blocked-source guess")
    for row,old in zip(consumed["guard25_uninvoked"],old_batch["uninvoked"]):
        folder="source_"+str(row["index"])
        require(members[folder+"/UNINVOKED.json"]==row["evidence"]["uninvoked"] and
            json.loads(get_blob(row["evidence"]["uninvoked"]))==old and
            old["status"]==row["status"]=="EXPLICIT_UNINVOKED" and old["compiler_invocations"]==0 and
            old["blocked_imports"] and folder+"/SOURCE_CONSUMED.json" not in members and
            folder+"/PROCESS_STARTED.json" not in members and
            m["build_order"][row["index"]-1]["source"]==row["source"] and
            row["source"]["git_blob"] not in consumed["excluded_source_ids"],
            "Five exact blocked sources stay unentered and eligible")
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==6 and
        ids==a["source_ids"]==a["new_guard_source_ids"] and
        not set(ids).intersection(consumed["excluded_source_ids"]) and
        sum(t["source"]["bytes"] for t in targets)==76964 and
        [t["public_type_count"] for t in targets]==[8,24,18,9,6,13] and
        [len(t["audits"]) for t in targets]==[3,4,4,4,5,11] and
        a["source_owner_conflict_checked"] is True and
        m["owner_freeze"]["root_rechecks_first_native_ownership_before_activation"] is True,
        "Six exact new identities; explicit Root first-entry ownership check")
    CURRENT_MANIFEST=m
    graph=json.loads(get_blob(m["current_dependency_bindings"]))
    prior_by_name={r["module"]:r for r in d["saved_git_providers"]}
    expected_providers=[{**{k:r[k] for k in ("module","source","object","imports","kind")},
        "transport_kind":"SAVED_GIT_PROVIDER"} for r in catalog["rows"]]+[
        {**{k:ap[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD25_RAW_GIT_PROVIDER"}]
    require(graph["schema"]=="P196_ORIGINAL_GUARD26_EXACT_DEPENDENCIES_V1" and
        graph["prior_descriptor"]==m["prior_descriptor"] and
        graph["saved_carrier_catalog"]==m["saved_carrier_catalog"] and
        graph["adopted_guard25_descriptor"]==m["adopted_guard25_descriptor"] and
        graph["providers"]==expected_providers and
        graph["selected"]==[{k:t[k] for k in ("index","module","source","imports")} for t in targets] and
        graph["counts"]=={"providers":39,"native":14,"external":25,"saved_git_providers":39,
            "first_carrier_providers":0,"selected":6,"modules":45,"missing":0,"cycles":0,"unnecessary":0},
        "Exact required45-module import cone")
    seen=set(OFFICIAL_SDK_MODULES)
    for provider in graph["providers"]:
        require(provider["module"] not in seen and all(n in seen for n in provider["imports"]),
                "Topological exact prior import")
        if provider["transport_kind"]=="SAVED_GIT_PROVIDER":
            require(all(provider[k]==prior_by_name[provider["module"]][k]
                for k in ("module","source","object","imports")),"Exact saved38 source ownership")
        else:
            require(provider["transport_kind"]=="ADOPTED_GUARD25_RAW_GIT_PROVIDER" and
                all(provider[k]==ap[k] for k in ("module","source","object","imports","kind")),
                "Exact original25 admitted provider ownership")
        seen.add(provider["module"])
    bundle=json.loads(get_blob(m["source_bundle"]));types=json.loads(get_blob(m["public_types"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD26_COMPLETE_SOURCE_BUNDLE_V1" and
        len(bundle["rows"])==6 and bundle["source_bytes"]==76964 and bundle["driver_bytes"]==28990 and
        types["schema"]=="P196_ORIGINAL_GUARD26_78_COMPLETE_PUBLIC_TYPES_V1" and
        types["status"]=="SIX_FRESH_IDENTITIES_78_COMPLETE_TYPES_SOURCE0_WORD_QUALIFIED" and
        types["counts"]=={"sources":6,"source_bytes":76964,"driver_bytes":28990,
            "public_types":78,"ordered_audits":31} and
        len(types["modules"])==6 and len(types["rows"])==78 and
        m["public_type_audits_by_module"]=={t["module"]:t["public_type_audit"] for t in targets},
        "Whole six sources and78 exact public-type bindings")
    for i,t in enumerate(targets):
        source=get_blob(t["source"]);text=source.decode("utf-8");row=bundle["rows"][i]
        driver=t["public_type_audit"];driver_raw=get_blob(driver["source"]);driver_text=driver_raw.decode("utf-8")
        require(t["index"]==t["new_subject_index"]==row["index"]==i and
            t["role"]==row["role"]=="new_guard_source" and
            t["relative_source"]==t["module"].replace(".","/")+".lean" and
            row["module"]==t["module"] and row["source"]==t["source"] and
            row["full_source"].encode("utf-8")==source and row["driver"]==driver and
            row["full_driver"].encode("utf-8")==driver_raw,
            "Exact current whole source and driver")
        require(t["module"] not in seen and imports_of(source)==t["imports"] and
            all(n in seen for n in t["imports"]) and
            [x for x in text.splitlines() if x.startswith("set_option ")]==t["options"] and
            [x.removeprefix("#print axioms ") for x in text.splitlines() if x.startswith("#print axioms ")]==
                t["literal_ordered_audits"] and len(t["literal_ordered_audits"])==len(t["audits"]) and
            all(cmd==name or cmd==name.removeprefix(t["audit_namespace"]+".")
                for cmd,name in zip(t["literal_ordered_audits"],t["audits"])),
            "Literal imports, options and source audit names")
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",text,re.M) and
            not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",driver_text,re.M),
            "No proof or imported-driver bypass")
        api=json.loads(get_blob(t["author_api"]));peer=json.loads(get_blob(t["independent_peer"]))
        binding=t["source_authority_binding"]
        require(pin3(select_path(api,binding["api_source_path"]))==
            pin3(select_path(peer,binding["peer_source_path"]))==t["source"] and
            peer["status"]==binding["peer_status"],"Exact independently reviewed original source")
        db=t["driver_authority"];type_api=json.loads(get_blob(db["api"]))
        driver_peer=json.loads(get_blob(db["independent_peer"]))
        require(pin3(select_path(driver_peer,db["peer_driver_path"]))==driver["source"] and
            driver_peer["status"]==db["peer_status"] and
            pin3(select_path(type_api,db["api_driver_path"]))==driver["source"] and
            (db["api_driver_text_path"] is None or
                select_path(type_api,db["api_driver_text_path"])==driver_text),
            "Exact full imported-driver authority, including separate new chain drivers")
        require(m["source_reviews"]["subjects"][i]=={"module":t["module"],"source":t["source"],
            "author_api":t["author_api"],"independent_peer":t["independent_peer"],
            "source_authority_binding":binding,"driver_authority":db} and
            t["status"]=="FRESH_NEW_SOURCE_UNCOMPILED" and
            t["evidence_kind"]=="LEAN_THEOREM_AND_DEFINITION_SOURCE",
            "Source and driver reviews remain distinct from native acceptance")
        require(driver["relative_source"]==driver["module"].replace(".","/")+".lean" and
            imports_of(driver_raw)==[t["module"]] and driver["public_type_count"]==t["public_type_count"] and
            driver["audits"]==t["audits"] and
            [x.removeprefix("#print axioms ") for x in driver_text.splitlines()
                if x.startswith("#print axioms ")]==driver["literal_ordered_audits"] and
            len(driver["literal_ordered_audits"])==len(driver["audits"]) and
            all(cmd==name or cmd==name.removeprefix(t["audit_namespace"]+".")
                for cmd,name in zip(driver["literal_ordered_audits"],driver["audits"])) and
            len(re.findall(r"^example\b",driver_text,re.M))==driver["public_type_count"],
            "Complete imported examples and ordered names")
        all_declarations=select_path(api,t["type_authority"]["declarations_path"])
        if t["type_authority"]["public_predicate"]=="NOT_PRIVATE":
            declarations=[x for x in all_declarations if not x["private"]]
        else:
            require(t["type_authority"]["public_predicate"]=="VISIBILITY_PUBLIC","Known declaration schema")
            declarations=[x for x in all_declarations if x["visibility"]=="public"]
        contracts=[x for x in types["rows"] if x["source_index"]==i];tm=types["modules"][i]
        require(tm["source_index"]==i and tm["module"]==t["module"] and
            tm["namespace"]==t["audit_namespace"] and tm["source"]==t["source"] and
            tm["driver"]==driver["source"] and tm["api"]==t["author_api"] and tm["type_api"]==db["api"] and
            tm["source_literal_audits"]==t["literal_ordered_audits"] and
            tm["driver_literal_audits"]==driver["literal_ordered_audits"] and
            tm["ordered_qualified_audits"]==t["audits"] and
            len(contracts)==len(declarations)==tm["public_type_count"]==t["public_type_count"],
            "Every public declaration has exactly one complete imported type")
        for j,(contract,declaration) in enumerate(zip(contracts,declarations)):
            typed=select_path(type_api,contract["type_contract_path"])
            header=contract["complete_source_header"];example=contract["complete_imported_example"]
            require(select_path(api,contract["source_declaration_path"])==declaration and
                declaration[contract["source_declaration_text_key"]]==contract["complete_source_declaration"] and
                declaration[contract["source_declaration_name_key"]]==contract["source_declaration_name"] and
                contract["complete_source_declaration"].startswith(header) and
                contract["complete_source_declaration"] in text and
                contract["type_index"]==j and contract["module"]==t["module"] and
                contract["source"]==t["source"] and contract["driver"]==driver["source"] and
                contract["api"]==t["author_api"] and contract["type_api"]==db["api"] and
                typed[contract["type_header_key"]]==header and
                typed.get("full_type",typed.get("complete_type"))==contract["complete_source_type"] and
                (typed.get("qualified_name",typed["name"])==contract["qualified_name"]) and
                utf16_slice(text,contract["source_header_start_utf16"],
                    contract["source_header_end_utf16"])==header and
                utf16_slice(driver_text,contract["driver_example_start_utf16"],
                    contract["driver_example_end_utf16"])==example and
                example.startswith("example") and contract["qualified_name"] in example,
                "Whole exact source declaration, dependent type and driver span")
            check(header.encode("utf-8"),contract["source_header_identity"],"Exact full type header")
            check(example.encode("utf-8"),contract["imported_example_identity"],"Exact imported example")
            if "imported_example" in typed:
                require(example==typed["imported_example"],"Existing exact complete example")
            elif "complete_imported_example" in typed:
                require(example==typed["complete_imported_example"],"Exact current complete imported example")
            else:
                require(example=="example :\n  ("+typed.get("full_type",typed.get("complete_type")).replace("\n","\n   ")+") :=\n  @"+
                    contract["qualified_name"],"Exact reviewed chain full-type example")
        seen.add(t["module"])
    all_rows={r["module"]:r for r in graph["providers"]+graph["selected"]}
    reached=set()
    def visit(name):
        if name in OFFICIAL_SDK_MODULES or name in reached: return
        require(name in all_rows,"No missing original import")
        reached.add(name)
        for dependency in all_rows[name]["imports"]: visit(dependency)
    for t in targets: visit(t["module"])
    require(reached==set(all_rows) and len(reached)==45 and
        graph["module_order"]==[p["module"] for p in graph["providers"]]+[t["module"] for t in targets],
        "Exact necessary import closure, no extra provider or source")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    save(OUT/"INPUTS_VERIFIED.json",{
        "status":"EXACT_FIXED39_SIX_SOURCE_INPUTS_VERIFIED","selection":m["selection"],
        "source_bundle":m["source_bundle"],"public_types":m["public_types"],
        "prior_descriptor":m["prior_descriptor"],"saved_carrier_catalog":m["saved_carrier_catalog"],
        "current_consumption_context":m["current_consumption_context"],
        "guard24_consumption_snapshot":m["guard24_consumption_snapshot"],
        "guard25_consumption_snapshot":m["guard25_consumption_snapshot"],
        "adopted_guard25_descriptor":m["adopted_guard25_descriptor"],
        "current_dependency_bindings":m["current_dependency_bindings"],
        "providers_to_copy":39,"saved_git_providers_to_copy":39,"first_carrier_provider_to_copy":0,
        "native_providers_to_copy":14,"external_providers_to_copy":25,"provider_object_bytes":30611144,
        "new_external_archive_acquisitions_planned":0,"new_sources":6,"new_source_bytes":76964,
        "new_full_public_types":78,"new_ordered_source_audits":31,
        "excluded_previously_entered_or_qualified_source_ids":934,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "external_new_full_public_type_credit":0,"old_archive_downloads":0,
        "old_original_endpoint_requests":0,"historical_registry_or_ledger_writes":0})
    return m
