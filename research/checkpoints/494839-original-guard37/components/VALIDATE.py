def validate_inputs(a):
    global CURRENT_MANIFEST
    def pin3(p): return {k:p[k] for k in ("git_blob","bytes","sha256")}
    def utf16_slice(text,start,end):
        return text.encode("utf-16-le")[2*start:2*end].decode("utf-16-le")
    def lean_code(text):
        out=[];i=0;depth=0;quoted=False;escaped=False
        while i<len(text):
            c=text[i];pair=text[i:i+2]
            if depth:
                if pair=="/-": depth+=1;out.extend("  ");i+=2
                elif pair=="-/": depth-=1;out.extend("  ");i+=2
                else: out.append("\n" if c=="\n" else " ");i+=1
            elif quoted:
                out.append(c);i+=1
                if escaped: escaped=False
                elif c=="\\": escaped=True
                elif c=='"': quoted=False
            elif pair=="--":
                while i<len(text) and text[i]!="\n": out.append(" ");i+=1
            elif pair=="/-": depth=1;out.extend("  ");i+=2
            else:
                out.append(c);i+=1
                if c=='"': quoted=True
        require(depth==0,"Complete nested Lean comments")
        return "".join(out)
    raw=get_blob(MANIFEST_PIN);m=json.loads(raw)
    require(m["schema"]=="P196_ORIGINAL_GUARD37_NATIVE_MANIFEST_V1" and
        m["task"]==a["task"]==TASK and a["manifest"]==MANIFEST_PIN,
        "Exact current manifest and Root authority")
    shared=("selection","counts","limits","runtime","prior_descriptor","saved_carrier_catalog",
        "restoration_helper","adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard25_retention",
        "adopted_guard26_helper","adopted_guard26_descriptor","adopted_guard26_retention",
        "guard26_consumption_snapshot","adopted_guard27_helper","adopted_guard27_descriptor",
        "adopted_guard28_helper","adopted_guard28_descriptor","adopted_guard28_retention",
        "guard28_consumption_snapshot","guard29_consumption_snapshot","guard30_consumption_snapshot",
        "guard31_consumption_snapshot","adopted_guard31_helper","adopted_guard31_descriptor","adopted_guard31_retention",
        "guard32_consumption_snapshot","adopted_guard32_helper","adopted_guard32_descriptor","adopted_guard32_retention",
        "guard33_consumption_snapshot",
        "guard34_consumption_snapshot","guard35_pre_entry_snapshot","adopted_guard34_helper","adopted_guard34_descriptor","adopted_guard34_retention",
        "guard36_consumption_snapshot","historical_original36_manifest","adopted_guard36_helper","adopted_guard36_descriptor","adopted_guard36_retention",
        "adopted_guard30_helper","adopted_guard30_descriptor","adopted_guard30_retention","saved_affine_helper","saved_affine_descriptor","saved_affine_retention","saved_affine_snapshot",
        "adopted_guard27_retention","guard27_consumption_snapshot","current_owner_qualification",
        "guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","current_consumption_context",
        "source_bundle","public_types","current_dependency_bindings","source_reviews",
        "workflow_path","checkpoint_root","activation_path","global_qualification_policy","owner_freeze")
    require(all(m[k]==a[k] for k in shared),"Literal Root-frozen current inputs")
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1} and
        a["dependency_cache_rebuild_authorized"] is False and a["dependency_cache_source_ids"]==[] and
        a["source_invocations_per_identity_in_this_run"]==1 and
        a["prior_qualified_objects_copied"]==59 and a["saved_git_qualified_objects_copied"]==59 and
        a["native_qualified_objects_copied"]==34 and a["root361_qualified_objects_copied"]==25 and
        a["new_external_carrier_objects_copied"]==0 and a["new_external_archive_acquisitions"]==0 and
        all(a[k]==0 for k in ("root361_new_full_public_type_credit","restored_provider_compiler_invocations",
            "prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests",
            "historical_registry_or_ledger_writes")) and
        a["automatic_retry_allowed"] is False and a["separate_official_object_checker"] is False,
        "One fresh eighteen-source batch, no prior proof or audit replay")
    selection_raw=get_blob(m["selection"]);selection=json.loads(selection_raw)
    require(selection["schema"]=="P196_ORIGINAL_GUARD37_EXACT_SELECTION_V1" and
        selection["status"]=="FIXED_EIGHTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY" and
        {k:v for k,v in selection.items() if k not in ("schema","status")}==
        {k:v for k,v in m.items() if k not in ("schema","selection")},
        "Literal immutable selection and manifest")
    expected_counts={"restored_qualified_objects":59,"native_qualified_objects":34,"external_original_objects":25,"restored_object_bytes":38932776,"native_object_bytes":29039440,"external_object_bytes":9893336,"saved_git_objects":59,"saved_git_object_bytes":38932776,"saved_git_payload_bytes":29633153,"first_carrier_objects":0,"first_carrier_object_bytes":0,"new_external_archive_acquisitions":0,"external_new_full_public_type_credit":0,"dependency_cache_sources":0,"new_guard_sources":18,"source_processes_max":18,"source_bytes":222415,"total_source_ordered_axioms":57,"new_public_types":70,"imported_type_audits_max":18,"driver_bytes":93577,"bounded_computational_sources":0,"quarantined_objects":0,"quarantined_type_audits":0,"old_source_or_type_replays":0}
    require(m["counts"]==expected_counts and m["workflow_path"]==WORKFLOW_PATH and
        m["checkpoint_root"]==CHECKPOINT_ROOT and m["activation_path"]==ACTIVATION_PATH and
        m["automatic_retry_allowed"] is False and m["separate_official_object_checker"] is False and
        m["runtime"]["archive"]["sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
        m["runtime"]["executable"]["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
        "Exact selected59/eighteen/70/57 scope and official runtime")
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
    adopted26=json.loads(get_blob(m["adopted_guard26_descriptor"]))
    ap26=adopted26["provider"]
    require(get_blob(m["adopted_guard26_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        adopted26["parent_saved39"]["descriptor"]==m["prior_descriptor"] and
        adopted26["parent_saved39"]["catalogue"]==m["saved_carrier_catalog"] and
        adopted26["parent_saved39"]["helper"]==m["restoration_helper"] and
        adopted26["parent_saved39"]["added_guard25_helper"]==m["adopted_guard25_helper"] and
        adopted26["parent_saved39"]["added_guard25_descriptor"]==m["adopted_guard25_descriptor"] and
        adopted26["authorities"]==m["guard26_consumption_snapshot"] and
        ap26["index"]==39 and ap26["module"]=="P196.CarrySwitchRunControl" and
        m["adopted_guard26_retention"]=={"path":ap26["retained_path"],"pin":ap26["object"]},
        "Exact second admitted provider restoration and original26 authority")
    adopted27=json.loads(get_blob(m["adopted_guard27_descriptor"]))
    ap27=adopted27["provider"]
    require(get_blob(m["adopted_guard27_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        adopted27["parent_saved40"]["descriptor"]==m["prior_descriptor"] and
        adopted27["parent_saved40"]["catalogue"]==m["saved_carrier_catalog"] and
        adopted27["parent_saved40"]["helper"]==m["restoration_helper"] and
        adopted27["parent_saved40"]["added_guard25_helper"]==m["adopted_guard25_helper"] and
        adopted27["parent_saved40"]["added_guard25_descriptor"]==m["adopted_guard25_descriptor"] and
        adopted27["parent_saved40"]["added_guard26_helper"]==m["adopted_guard26_helper"] and
        adopted27["parent_saved40"]["added_guard26_descriptor"]==m["adopted_guard26_descriptor"] and
        adopted27["authorities"]==m["guard27_consumption_snapshot"] and
        ap27["index"]==40 and ap27["module"]=="P196.CarrySwitchProfileFragments" and
        m["adopted_guard27_retention"]=={"path":ap27["retained_path"],"pin":ap27["object"]},
        "Exact third admitted provider restoration and original27 authority")
    adopted28=json.loads(get_blob(m["adopted_guard28_descriptor"]))
    ap28=adopted28["provider"]
    parent=adopted28["parent_saved41"]
    require(get_blob(m["adopted_guard28_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        parent["descriptor"]==m["prior_descriptor"] and parent["catalogue"]==m["saved_carrier_catalog"] and
        parent["helper"]==m["restoration_helper"] and
        all(parent["added_guard"+str(n)+"_"+k]==m["adopted_guard"+str(n)+"_"+k]
            for n in (25,26,27) for k in ("helper","descriptor")) and
        adopted28["authorities"]==m["guard28_consumption_snapshot"] and
        ap28["index"]==41 and ap28["module"]=="P196.CarrySwitchPhysicalProfileSuccessor" and
        m["adopted_guard28_retention"]=={"path":ap28["retained_path"],"pin":ap28["object"]},
        "Exact fourth admitted provider restoration and original28 authority")
    affine=json.loads(get_blob(m["saved_affine_descriptor"]))
    require(get_blob(m["saved_affine_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        affine["authorities"]==m["saved_affine_snapshot"] and
        m["saved_affine_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in affine["providers"]] and
        len(affine["providers"])==5 and sum(p["object"]["bytes"] for p in affine["providers"])==2079136 and
        affine["counts"]["new_source_provider_type_invocations"]==0 and
        affine["counts"]["new_archive_acquisitions"]==0,
        "Five separately restored affine artifacts copied without new proof or type credit")
    adopted30=json.loads(get_blob(m["adopted_guard30_descriptor"]))
    ap30=adopted30["providers"]
    require(get_blob(m["adopted_guard30_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==p for k,p in adopted30["parent_saved47"]["manifest_bindings"].items()) and
        adopted30["authorities"]==m["guard30_consumption_snapshot"] and
        [p["index"] for p in ap30]==[47,48] and
        [p["module"] for p in ap30]==["P196.CarrySwitchOriginalProfileSuccessor",
            "P196.CarrySwitchOriginalPhysicalPeriodicity"] and
        m["adopted_guard30_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in ap30] and
        sum(p["object"]["bytes"] for p in ap30)==536560 and
        adopted30["counts"]["new_full_public_type_credit"]==0,
        "Exact two original30 admissions appended after unchanged47 providers")
    adopted31=json.loads(get_blob(m["adopted_guard31_descriptor"]))
    ap31=adopted31["providers"]
    require(get_blob(m["adopted_guard31_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==p for k,p in adopted31["parent_saved49"]["manifest_bindings"].items()) and
        adopted31["authorities"]==m["guard31_consumption_snapshot"] and
        [p["index"] for p in ap31]==[49] and
        [p["module"] for p in ap31]==["P196.CarrySwitchOriginalProfileGrowth"] and
        m["adopted_guard31_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in ap31] and
        sum(p["object"]["bytes"] for p in ap31)==544112 and
        adopted31["counts"]["new_full_public_type_credit"]==0,
        "Exact original31 Growth admission appended after unchanged49 providers")
    adopted32=json.loads(get_blob(m["adopted_guard32_descriptor"]))
    ap32=adopted32["providers"]
    require(get_blob(m["adopted_guard32_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==p for k,p in adopted32["parent_saved50"]["manifest_bindings"].items()) and
        adopted32["authorities"]==m["guard32_consumption_snapshot"] and
        [p["index"] for p in ap32]==[50,51,52,53] and
        [p["original_index"] for p in ap32]==[0,1,2,15] and
        [p["module"] for p in ap32]==["P196.CarrySwitchStockLineage",
            "P196.CarrySwitchOriginalStockMass","P196.CarrySwitchStockCycleReturns",
            "P196.CarrySwitchOriginalActualProfilePositiveRank"] and
        m["adopted_guard32_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in ap32] and
        sum(p["object"]["bytes"] for p in ap32)==2132680 and
        adopted32["counts"]["new_full_public_type_credit"]==0,
        "Exact four original32 admissions appended after unchanged50 providers")
    adopted34=json.loads(get_blob(m["adopted_guard34_descriptor"]))
    ap34=adopted34["providers"]
    require(get_blob(m["adopted_guard34_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==p for k,p in adopted34["parent_saved54"]["manifest_bindings"].items()) and
        adopted34["authorities"]==m["guard34_consumption_snapshot"] and
        [p["index"] for p in ap34]==[54,55,56,57] and
        [p["original_index"] for p in ap34]==[0,1,15,16] and
        [p["module"] for p in ap34]==["P196.CarrySwitchPositiveStockCycle",
            "P196.CarrySwitchOriginalNondepletingTail","P196.CarrySwitchOriginalActualProfileControls",
            "P196.CarrySwitchOriginalFiniteRenewal"] and
        m["adopted_guard34_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in ap34] and
        sum(p["object"]["bytes"] for p in ap34)==1188328 and
        adopted34["counts"]["new_full_public_type_credit"]==0,
        "Exact four original34 admissions appended after unchanged54 providers")
    adopted36=json.loads(get_blob(m["adopted_guard36_descriptor"]))
    ap36=adopted36["providers"]
    require(get_blob(m["adopted_guard36_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==p for k,p in adopted36["parent_saved58"]["manifest_bindings"].items()) and
        adopted36["authorities"]==m["guard36_consumption_snapshot"] and
        [p["index"] for p in ap36]==[58] and
        [p["original_index"] for p in ap36]==[0] and
        [p["module"] for p in ap36]==["P196.CarrySwitchOriginalFirstReserveLoss"] and
        m["adopted_guard36_retention"]==[{"path":p["retained_path"],"pin":p["object"]} for p in ap36] and
        sum(p["object"]["bytes"] for p in ap36)==278872 and
        adopted36["counts"]["new_full_public_type_credit"]==0,
        "Exact original36 FirstReserveLoss admission appended after unchanged58 providers")
    snapshot=m["guard23_snapshot"]
    require(all(d["authorities"]["guard23_"+k]==snapshot[k] for k in
        ("adoption","cache","batch","inventory","custody","observation","cloud_inventory","copy1_result")),
        "Exact original23 saved authority and retained Normalize evidence")
    historical36_manifest_raw=get_blob(m["historical_original36_manifest"])
    historical36_manifest=json.loads(historical36_manifest_raw)
    require(m["historical_original36_manifest"]=={"git_blob":"2d40919d295f762ffa3dda4f5d0b37cfad4a93cf","bytes":262045,"sha256":"f53e70964ead00ce33e6377cce9acf98d97c6089024c5ddb509131ca10288e37"} and
        historical36_manifest["schema"]=="P196_ORIGINAL_GUARD36_NATIVE_MANIFEST_V1" and
        historical36_manifest["guard35_pre_entry_snapshot"]==m["guard35_pre_entry_snapshot"],
        "Exact historical36 nineteen-source manifest, distinct from current18 selection")
    snapshot=m["guard34_consumption_snapshot"]
    consumed=json.loads(get_blob(historical36_manifest["current_consumption_context"]))
    previous_pin={"git_blob":"0ab5eed11152e1b288258ccbd597b69bcb64d368","bytes":55030,"sha256":"347535349f6e8e0e08214a7b9b68691e6d488a0424d6f243c1cf8d97beae8d73"}
    require(consumed["prior_context"]==previous_pin,
        "Root context references the exact complete prior955 pin")
    previous=json.loads(get_blob(previous_pin))
    old_batch=json.loads(get_blob(snapshot["batch"]));adoption=json.loads(get_blob(snapshot["adoption"]))
    inventory=json.loads(get_blob(snapshot["inventory"]));custody=json.loads(get_blob(snapshot["custody"]))
    require(consumed["schema"]=="P196_CURRENT_CONSUMPTION_CONTEXT_AFTER_GUARD34_V1" and
        consumed["status"]=="CURRENT_AFTER_COMPLETE_ORIGINAL34_PARTITION" and
        consumed["prior_count"]==previous["count"]==len(previous["excluded_source_ids"])==
            len(set(previous["excluded_source_ids"]))==955 and
        consumed["count"]==960 and consumed["guard34_batch"]==snapshot["batch"] and
        consumed["guard34_adoption"]==snapshot["adoption"] and consumed["guard34_inventory"]==snapshot["inventory"] and
        consumed["guard34_observation"]==adoption["observer_result"]==snapshot["observation"] and
        adoption["custody"]==snapshot["custody"] and
        adoption["status"]=="VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS" and
        len(adoption["source_and_type_admissions"])==4 and adoption["original_pool_unchanged"]==49 and
        adoption["original_provider_count"]==54 and adoption["provider_count_after_admission"]==58 and
        adoption["new_original_object_bytes"]==1188328 and
        adoption["findings"]==[] and custody["inventory"]==snapshot["inventory"] and
        custody["run_id"]==old_batch["run_id"] and
        custody["activation_commit"]==old_batch["head"],
        "Preserve actual34 four admissions, one rejection and all earlier nonreentry identities")
    entered=consumed["entered_guard34"]
    require(entered==adoption["consumed"] and
        [r["index"] for r in entered]==[r["index"] for r in old_batch["results"]]==[0,1,2,15,16] and
        [r["source"] for r in entered]==[pin3(r["source"]) for r in old_batch["results"]] and
        [r["status"] for r in old_batch["results"]]==["PASS","PASS","REJECTED","PASS","PASS"] and
        [r["original"]["status"] for r in old_batch["results"]]==["PASS","PASS","REJECTED","PASS","PASS"] and
        [r["usable_fresh_object"] for r in old_batch["results"]]==[True,True,False,True,True] and
        len(old_batch["imported_type_audit_results"])==4 and
        all(r["status"]=="PASS" for r in old_batch["imported_type_audit_results"]) and
        [r["index"] for r in adoption["source_and_type_admissions"]]==[0,1,15,16] and
        old_batch["imported_type_audit_compiler_invocations"]==4 and
        consumed["entered_guard34_count"]==len(entered)==5 and
        consumed["excluded_source_ids"]==previous["excluded_source_ids"]+
            [r["source"]["git_blob"] for r in entered] and
        len(set(consumed["excluded_source_ids"]))==960 and
        consumed["guard34_uninvoked"]==adoption["uninvoked"] and
        [r["index"] for r in consumed["guard34_uninvoked"]]==
            [r["index"] for r in old_batch["uninvoked"]]==[3,4,5,6,7,8,9,10,11,12,13,14,17,18] and
        [r["source"] for r in consumed["guard34_uninvoked"]]==
            [pin3(r["source"]) for r in old_batch["uninvoked"]],
        "Add only five actually entered identities; preserve fourteen uninvoked identities")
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
            "Actual original34 process entry, never a blocked-source guess")
    uninvoked_source_successors={
        "1218a587933117c49f57cb91ad1053f4e96ddf06":"96fbdc63a4dd4e8be713f6eec413a5c1ee19f154",
        "34658817b3b06bcf92270c2a3e00f348ede0a402":"124c545326a12657d8d69b628e6fc2fdc3188e0b",
        "54f9ba1b5bdf74bdabae4b22eb14bb32fefccdd1":"c56b1280b2539236641c1229ed71e15384487c63",
        "ccdb5585d11720f3aca12f9a19ef5735cd7b750d":"e9693b33232c3598cdca136ea76d528dd2363a60",
        "93fac4b9379131f89e00c40992d3db40b9a29b15":"0fe24f7155cb7c8d437b743de35e658f7a7b1e1d",
        "c427153d20782ccc54aa55d8756c0922bd472fea":"845def6c4bcb5a3d70f812bca3cd943d37f24a77",
        "6fe2f84407e68f48c24c40171283d475fad41be4":"e73cf055da4434cd84d90baa2c4b74f1b0f5cfd8"}
    for row,old in zip(consumed["guard34_uninvoked"],old_batch["uninvoked"]):
        folder="source_"+str(row["index"])
        require(members[folder+"/UNINVOKED.json"]==row["evidence"]["uninvoked"] and
            json.loads(get_blob(row["evidence"]["uninvoked"]))==old and
            old["status"]==row["status"]=="EXPLICIT_UNINVOKED" and old["compiler_invocations"]==0 and
            old["blocked_imports"] and folder+"/SOURCE_CONSUMED.json" not in members and
            folder+"/PROCESS_STARTED.json" not in members and
            any(t["module"]==row["module"] and
                t["source"]["git_blob"]==uninvoked_source_successors.get(row["source"]["git_blob"],row["source"]["git_blob"])
                for t in historical36_manifest["build_order"]) and
            row["source"]["git_blob"] not in consumed["excluded_source_ids"],
            "Fourteen original blocked identities stay unentered; only the seven exact reviewed proof-only successors replace their current owners")
    preentry35_snapshot=m["guard35_pre_entry_snapshot"]
    preentry35_raw=get_blob(preentry35_snapshot["closure"])
    preentry35=json.loads(preentry35_raw)
    failure35_raw=get_blob(preentry35_snapshot["controller_failure"])
    failure35=json.loads(failure35_raw)
    require(preentry35["schema"]=="P196_ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE_V1" and
        preentry35["status"]=="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY" and
        preentry35["repository"]==REPO and preentry35["task"]=="root494839-original-guard35" and
        preentry35["run_id"]==53101158695 and preentry35["job_id"]==164434244347 and
        preentry35["attempt"]==preentry35["workflow_run_number"]==1 and
        preentry35["source_result_partition_complete"] is False and
        preentry35["execution_facts"]=={"failed_in_validate_inputs_before_restoration":True,"official_sdk_install_started":False,"source_processes":0,"provider_processes":0,"imported_type_processes":0,"consumed_source_ids":[],"new_object_admissions":0,"new_full_type_admissions":0,"actual_result_observer_invocations":0} and
        preentry35["findings"]==[] and all(r["ok"] is True for r in preentry35["checks"]) and
        preentry35["unchanged_consumption_context"]==historical36_manifest["current_consumption_context"] and
        preentry35["unchanged_qualified_pool"]=={"git_blob":"edb0d12c9d12857363871e9f7e15de64aff14d50","bytes":175636,"sha256":"b88d4e1033a6024d3c814473ee5a569cb2a1fc1779f5f9f5969aa74847cff62d"} and
        preentry35["controller_failure"]==preentry35_snapshot["controller_failure"] and
        failure35["schema"]=="P196_ORIGINAL_GUARD_CONTROLLER_FAILURE_V1" and
        failure35["error_type"]=="RuntimeError" and
        failure35["confirmed_process_starts"]==failure35["consumed_markers"]==[] and
        failure35["automatic_retry_allowed"] is False and
        failure35["historical_registry_or_ledger_writes"]==0 and
        failure35["message"]=="Fourteen original blocked identities stay unentered; only the four exact reviewed proof-only successors replace their current owners",
        "Historical original35 pre-entry failure grants zero source, type, or provider credit")
    require(len(preentry35["unentered_selected_sources"])==len(historical36_manifest["build_order"])==19 and
        all(r["index"]==i and r["module"]==t["module"] and r["source"]==t["source"] and
            r["driver"]==t["public_type_audit"]["source"] and
            r["status"]=="NOT_STARTED_DUE_TO_PRE_ENTRY_CONTROLLER_FAILURE"
            for i,(r,t) in enumerate(zip(preentry35["unentered_selected_sources"],historical36_manifest["build_order"]))),
        "All nineteen exact selected sources remain unentered after original35")
    snapshot36=m["guard36_consumption_snapshot"]
    previous36=consumed
    consumed=json.loads(get_blob(m["current_consumption_context"]))
    batch36=json.loads(get_blob(snapshot36["batch"]))
    adoption36=json.loads(get_blob(snapshot36["adoption"]))
    inventory36=json.loads(get_blob(snapshot36["inventory"]))
    custody36=json.loads(get_blob(snapshot36["custody"]))
    require(consumed["schema"]=="P196_CURRENT_CONSUMPTION_CONTEXT_AFTER_GUARD36_V1" and
        consumed["status"]=="CURRENT_AFTER_COMPLETE_ORIGINAL36_PARTITION" and
        consumed["prior_context"]==historical36_manifest["current_consumption_context"] and
        consumed["prior_count"]==previous36["count"]==960 and
        consumed["count"]==962 and consumed["guard35_zero_entry_history"]==m["guard35_pre_entry_snapshot"] and
        consumed["guard36_batch"]==snapshot36["batch"] and
        consumed["guard36_adoption"]==snapshot36["adoption"] and
        consumed["guard36_inventory"]==snapshot36["inventory"] and
        consumed["guard36_observation"]==adoption36["observer_result"]==snapshot36["observation"] and
        adoption36["status"]=="VERIFIED_ORIGINAL_PARTITION_ONE_SOURCE_AND_TYPE_ADMISSION" and
        adoption36["original_provider_count"]==58 and adoption36["provider_count_after_admission"]==59 and
        adoption36["original_pool_unchanged"] is True and
        adoption36["separate_affine_providers_unchanged"] is True and
        adoption36["new_original_object_bytes"]==278872 and adoption36["findings"]==[] and
        adoption36["custody"]==snapshot36["custody"] and
        custody36["inventory"]==snapshot36["inventory"] and
        custody36["run_id"]==batch36["run_id"] and
        custody36["activation_commit"]==batch36["head"] and
        batch36["manifest"]==m["historical_original36_manifest"],
        "Exact original36 complete one-admission partition extends only the historical960 context")
    entered36=consumed["entered_guard36"]
    require(entered36==adoption36["consumed"] and
        [r["index"] for r in entered36]==[r["index"] for r in batch36["results"]]==[0,1] and
        [r["source"] for r in entered36]==[pin3(r["source"]) for r in batch36["results"]] and
        [r["status"] for r in batch36["results"]]==["PASS","REJECTED"] and
        [r["original"]["status"] for r in batch36["results"]]==["PASS","REJECTED"] and
        [r["usable_fresh_object"] for r in batch36["results"]]==[True,False] and
        [r["index"] for r in adoption36["source_and_type_admissions"]]==[0] and
        len(batch36["imported_type_audit_results"])==1 and
        all(r["status"]=="PASS" for r in batch36["imported_type_audit_results"]) and
        batch36["imported_type_audit_compiler_invocations"]==1 and
        consumed["entered_guard36_count"]==len(entered36)==2 and
        consumed["excluded_source_ids"]==previous36["excluded_source_ids"]+
            [r["source"]["git_blob"] for r in entered36] and
        len(set(consumed["excluded_source_ids"]))==962 and
        all(r["reentry_allowed"] is False for r in entered36) and
        consumed["guard36_uninvoked"]==adoption36["uninvoked"] and
        [r["index"] for r in consumed["guard36_uninvoked"]]==
            [r["index"] for r in batch36["uninvoked"]]==list(range(2,19)) and
        [r["source"] for r in consumed["guard36_uninvoked"]]==
            [pin3(r["source"]) for r in batch36["uninvoked"]],
        "Only two actual36 entries are consumed; seventeen blocked identities remain unentered")
    members36={r["path"]:r["pin"] for r in inventory36["files"]}
    require(members36["control_evidence/BATCH_RECEIPT.json"]==snapshot36["batch"] and
        members36["control_evidence/FRESH_CACHE_MANIFEST.json"]==snapshot36["cache"],
        "Exact original36 batch/cache inventory identities")
    for row in entered36:
        folder="source_"+str(row["index"])
        require(members36[folder+"/SOURCE_CONSUMED.json"]==row["marker"],
            "Original36 actual scope marker")
        marker=json.loads(get_blob(row["marker"]))
        started=json.loads(get_blob(members36[folder+"/PROCESS_STARTED.json"]))
        require(pin3(marker["target"]["source"])==row["source"]==pin3(started["source"]) and
            marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and marker["reentry_allowed"] is False and
            row["reentry_allowed"] is False and started["module"]==row["module"] and
            started["new_guard_source_compiler_invocations"]==1 and
            started["dependency_cache_compiler_invocations"]==0,
            "Original36 exact process entry, never an uninvoked-source inference")
    guard36_source_successors={
        "c56b1280b2539236641c1229ed71e15384487c63":"08ebe8c6d82c2e591b2f09a26ce45d3c7a866c7a",
        "e9693b33232c3598cdca136ea76d528dd2363a60":"42373d1a4e7050f39bcc50a73550d44111550222",
        "0fe24f7155cb7c8d437b743de35e658f7a7b1e1d":"836fbe257ac9ec435f6059ebe336573089a7e488",
        "845def6c4bcb5a3d70f812bca3cd943d37f24a77":"31b2b30c1d1f013489270ca2b7f625968c10b1c3",
        "e73cf055da4434cd84d90baa2c4b74f1b0f5cfd8":"12f5eb8ac5a85010fe0274a6a2a0e27da05c0929",
        "ac9dfb005559c5cf75fc2a25bf67d0f0c8b43cb2":"9f404f1a29ed7785aa2f08d38316238cb7fa5dd9",
        "647931d92762f078948d37979aacb684c37fb18c":"874cbba148990f8daa6b0e1c0b2610e79cc9b7ff"}
    for row,old in zip(consumed["guard36_uninvoked"],batch36["uninvoked"]):
        folder="source_"+str(row["index"])
        require(members36[folder+"/UNINVOKED.json"]==row["evidence"]["uninvoked"] and
            json.loads(get_blob(row["evidence"]["uninvoked"]))==old and
            old["status"]==row["status"]=="EXPLICIT_UNINVOKED" and old["compiler_invocations"]==0 and
            old["blocked_imports"] and folder+"/SOURCE_CONSUMED.json" not in members36 and
            folder+"/PROCESS_STARTED.json" not in members36 and
            any(t["module"]==row["module"] and
                t["source"]["git_blob"]==guard36_source_successors.get(row["source"]["git_blob"],row["source"]["git_blob"])
                for t in m["build_order"]) and
            row["source"]["git_blob"] not in consumed["excluded_source_ids"],
            "Seventeen original36 uninvoked modules remain available under only exact reviewed successor bytes")
    require(len(historical36_manifest["build_order"])==19 and len(m["build_order"])==18 and
        all(t["index"]==i and t["module"]==old["module"] and
            t["source"]["git_blob"]==guard36_source_successors.get(old["source"]["git_blob"],old["source"]["git_blob"]) and
            t["public_type_audit"]["source"]==old["public_type_audit"]["source"]
            for i,(t,old) in enumerate(zip(m["build_order"],historical36_manifest["build_order"][1:]))) and
        "P196.CarrySwitchOriginalFirstReserveLoss" not in [t["module"] for t in m["build_order"]],
        "Exactly eighteen selected modules after the sole admitted provider moves to the copied cone")
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==18 and
        ids==a["source_ids"]==a["new_guard_source_ids"] and
        not set(ids).intersection(consumed["excluded_source_ids"]) and
        sum(t["source"]["bytes"] for t in targets)==222415 and
        [t["public_type_count"] for t in targets]==[3,2,2,3,3,6,16,8,3,1,3,3,1,4,4,3,3,2] and
        [len(t["audits"]) for t in targets]==[3,2,2,3,3,3,7,7,3,1,3,3,1,4,4,3,3,2] and
        a["source_owner_conflict_checked"] is True and
        m["owner_freeze"]["root_rechecks_first_native_ownership_before_activation"] is True,
        "Nineteen exact new identities; explicit Root first-entry ownership check")
    CURRENT_MANIFEST=m
    graph=json.loads(get_blob(m["current_dependency_bindings"]))
    prior_by_name={r["module"]:r for r in d["saved_git_providers"]}
    expected_providers=[{**{k:r[k] for k in ("module","source","object","imports","kind")},
        "transport_kind":"SAVED_GIT_PROVIDER"} for r in catalog["rows"]]+[
        {**{k:ap[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD25_RAW_GIT_PROVIDER"},
        {**{k:ap26[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD26_RAW_GIT_PROVIDER"},
        {**{k:ap27[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD27_RAW_GIT_PROVIDER"},
        {**{k:ap28[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD28_RAW_GIT_PROVIDER"}]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"SEPARATELY_ADMITTED_AFFINE_RAW_GIT_PROVIDER"} for p in affine["providers"]]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD30_RAW_GIT_PROVIDER"} for p in ap30]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD31_RAW_GIT_PROVIDER"} for p in ap31]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD32_RAW_GIT_PROVIDER"} for p in ap32]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD34_RAW_GIT_PROVIDER"} for p in ap34]+[
        {**{k:p[k] for k in ("module","source","object","imports","kind")},
         "transport_kind":"ADOPTED_GUARD36_RAW_GIT_PROVIDER"} for p in ap36]
    require(graph["schema"]=="P196_ORIGINAL_GUARD37_EXACT_DEPENDENCIES_V1" and
        graph["prior_descriptor"]==m["prior_descriptor"] and
        graph["saved_carrier_catalog"]==m["saved_carrier_catalog"] and
        graph["adopted_guard25_descriptor"]==m["adopted_guard25_descriptor"] and
        graph["adopted_guard26_descriptor"]==m["adopted_guard26_descriptor"] and
        graph["adopted_guard27_descriptor"]==m["adopted_guard27_descriptor"] and
        graph["adopted_guard28_descriptor"]==m["adopted_guard28_descriptor"] and
        graph["saved_affine_descriptor"]==m["saved_affine_descriptor"] and
        graph["adopted_guard30_descriptor"]==m["adopted_guard30_descriptor"] and
        graph["adopted_guard31_descriptor"]==m["adopted_guard31_descriptor"] and
        graph["adopted_guard32_descriptor"]==m["adopted_guard32_descriptor"] and
        graph["adopted_guard34_descriptor"]==m["adopted_guard34_descriptor"] and
        graph["adopted_guard36_descriptor"]==m["adopted_guard36_descriptor"] and
        graph["current_owner_qualification"]==m["current_owner_qualification"] and
        graph["providers"]==expected_providers and
        graph["selected"]==[{k:t[k] for k in ("index","module","source","imports")} for t in targets] and
        graph["counts"]=={"providers":59,"native":34,"external":25,"saved_git_providers":59,"first_carrier_providers":0,"selected":18,"modules":77,"missing":0,"cycles":0,"unnecessary":0},
        "Exact required77-module import cone")
    owner=json.loads(get_blob(m["current_owner_qualification"]))
    require(owner["schema"]=="P196_GUARD37_CURRENT_SOURCE_OWNER_QUALIFICATION_V1" and
        owner["status"]=="CURRENT_59_QUALIFIED_PLUS_18_UNCOMPILED_ALL_AFFINE_CARRIERS_AVAILABLE" and
        owner["historical_documents_unchanged"] is True and owner["new_compiler_or_type_credit"]==0 and
        owner["counts"]=={"prior_qualified":59,"selected_uncompiled":18,"whole_modules":77,"additional_providers":0,"affine_missing_carriers_required":0} and
        len(owner["current_owners"])==77 and
        [{k:r[k] for k in ("module","source","object","imports","kind","transport_kind")}
            for r in owner["current_owners"][:59]]==graph["providers"] and
        all(r["status"]=="QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY" and r["new_full_type_credit"]==0
            for r in owner["current_owners"][:59]) and
        [{k:r[k] for k in ("module","source","imports")}
            for r in owner["current_owners"][59:]]==
            [{k:t[k] for k in ("module","source","imports")} for t in targets] and
        all(r["status"]=="SELECTED_SOURCE_ONLY_UNCOMPILED" and r["object"] is None and
            r["new_native_credit"]==0 for r in owner["current_owners"][59:]),
        "Additive current-owner qualification preserves historical APIs and pending subjects")
    seen=set(OFFICIAL_SDK_MODULES)
    for provider in graph["providers"]:
        require(provider["module"] not in seen and all(n in seen for n in provider["imports"]),
                "Topological exact prior import")
        if provider["transport_kind"]=="SAVED_GIT_PROVIDER":
            require(all(provider[k]==prior_by_name[provider["module"]][k]
                for k in ("module","source","object","imports")),"Exact saved38 source ownership")
        elif provider["transport_kind"]=="ADOPTED_GUARD25_RAW_GIT_PROVIDER":
            require(all(provider[k]==ap[k] for k in ("module","source","object","imports","kind")),
                "Exact original25 admitted provider ownership")
        elif provider["transport_kind"]=="ADOPTED_GUARD26_RAW_GIT_PROVIDER":
            require(all(provider[k]==ap26[k] for k in ("module","source","object","imports","kind")),
                "Exact original26 admitted provider ownership")
        elif provider["transport_kind"]=="ADOPTED_GUARD27_RAW_GIT_PROVIDER":
            require(all(provider[k]==ap27[k] for k in ("module","source","object","imports","kind")),
                "Exact original27 admitted provider ownership")
        elif provider["transport_kind"]=="ADOPTED_GUARD28_RAW_GIT_PROVIDER":
            require(all(provider[k]==ap28[k] for k in ("module","source","object","imports","kind")),
                "Exact original28 admitted provider ownership")
        elif provider["transport_kind"]=="ADOPTED_GUARD30_RAW_GIT_PROVIDER":
            p=next((r for r in ap30 if r["module"]==provider["module"]),None)
            require(p is not None and all(provider[k]==p[k]
                for k in ("module","source","object","imports","kind")),
                "Exact original30 two admitted provider ownership")
        elif provider["transport_kind"]=="ADOPTED_GUARD31_RAW_GIT_PROVIDER":
            p=next((r for r in ap31 if r["module"]==provider["module"]),None)
            require(p is not None and all(provider[k]==p[k]
                for k in ("module","source","object","imports","kind")),
                "Exact original31 admitted Growth provider ownership")
        elif provider["transport_kind"]=="ADOPTED_GUARD32_RAW_GIT_PROVIDER":
            p=next((r for r in ap32 if r["module"]==provider["module"]),None)
            require(p is not None and all(provider[k]==p[k]
                for k in ("module","source","object","imports","kind")),
                "Exact original32 four admitted provider ownership")
        elif provider["transport_kind"]=="ADOPTED_GUARD34_RAW_GIT_PROVIDER":
            p=next((r for r in ap34 if r["module"]==provider["module"]),None)
            require(p is not None and all(provider[k]==p[k]
                for k in ("module","source","object","imports","kind")),
                "Exact original34 four admitted provider ownership")
        elif provider["transport_kind"]=="ADOPTED_GUARD36_RAW_GIT_PROVIDER":
            p=next((r for r in ap36 if r["module"]==provider["module"]),None)
            require(p is not None and all(provider[k]==p[k]
                for k in ("module","source","object","imports","kind")),
                "Exact original36 one admitted provider ownership")
        else:
            p=next((r for r in affine["providers"] if r["module"]==provider["module"]),None)
            require(p is not None and provider["transport_kind"]=="SEPARATELY_ADMITTED_AFFINE_RAW_GIT_PROVIDER" and
                all(provider[k]==p[k] for k in ("module","source","object","imports","kind")),
                "Exact separate affine artifact ownership and original scope")
        seen.add(provider["module"])
    bundle=json.loads(get_blob(m["source_bundle"]));types=json.loads(get_blob(m["public_types"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD37_COMPLETE_SOURCE_BUNDLE_V1" and
        len(bundle["rows"])==18 and bundle["source_bytes"]==222415 and bundle["driver_bytes"]==93577 and
        types["schema"]=="P196_ORIGINAL_GUARD37_70_COMPLETE_PUBLIC_TYPES_V1" and
        types["status"]=="EIGHTEEN_FRESH_IDENTITIES_70_COMPLETE_TYPES" and
        types["counts"]=={"sources":18,"source_bytes":222415,"driver_bytes":93577,"public_types":70,"ordered_audits":57} and
        len(types["modules"])==18 and len(types["rows"])==70 and
        m["public_type_audits_by_module"]=={t["module"]:t["public_type_audit"] for t in targets},
        "Whole eighteen sources and70 exact public-type bindings")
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
        require(not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",lean_code(text),re.M) and
            not re.search(r"\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b",lean_code(driver_text),re.M),
            "No proof or imported-driver bypass")
        api=json.loads(get_blob(t["author_api"]));peer=json.loads(get_blob(t["independent_peer"]))
        binding=t["source_authority_binding"]
        require(pin3(select_path(api,binding["api_source_path"]))==
            pin3(select_path(peer,binding["peer_source_path"]))==t["source"] and
            peer["status"]==binding["peer_status"],"Exact independently reviewed original source")
        if "prior_whole_peer" in binding:
            hp=binding["prior_whole_peer"];historical_peer=json.loads(get_blob(hp["document"]))
            require(historical_peer["status"]==hp["status"] and
                pin3(select_path(historical_peer,hp["source_path"]))==
                    pin3(select_path(peer,binding["delta_prior_source_path"])) and
                pin3(select_path(historical_peer,hp["driver_path"]))==driver["source"],
                "Closed original whole-source review plus exact current proof-only delta")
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
        elif t["type_authority"]["public_predicate"]=="VISIBILITY_PUBLIC_UPPERCASE":
            require(all(x["visibility"] in ("PUBLIC","PRIVATE") for x in all_declarations),
                "Exact uppercase declaration visibility schema")
            declarations=[x for x in all_declarations if x["visibility"]=="PUBLIC"]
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
                typed.get("full_type",typed.get("complete_type",typed.get("complete_source_type")))==contract["complete_source_type"] and
                (typed.get("qualified_name",typed.get("name"))==contract["qualified_name"]) and
                utf16_slice(text,contract["source_header_start_utf16"],
                    contract["source_header_end_utf16"])==header and
                utf16_slice(driver_text,contract["driver_example_start_utf16"],
                    contract["driver_example_end_utf16"])==example and
                example.startswith("example") and
                (contract["qualified_name"] in example or
                 (contract["qualified_name"] == contract["namespace"]+"."+contract["source_declaration_name"] and
                  contract["source_declaration_name"] in example)),
                "Whole exact source declaration, dependent type and driver span")
            check(header.encode("utf-8"),contract["source_header_identity"],"Exact full type header")
            check(example.encode("utf-8"),contract["imported_example_identity"],"Exact imported example")
            if "imported_example" in typed:
                require(example==typed["imported_example"],"Existing exact complete example")
            elif "complete_imported_example" in typed:
                require(example==typed["complete_imported_example"],"Exact current complete imported example")
            elif "full_example" in typed:
                require(example==typed["full_example"],"Exact reviewed complete example")
            elif "full_imported_example" in typed:
                require(example==typed["full_imported_example"],"Exact current complete imported example")
            else:
                require(example=="example :\n  ("+typed.get("full_type",typed.get("complete_type",typed.get("complete_source_type"))).replace("\n","\n   ")+") :=\n  @"+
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
    require(reached==set(all_rows) and len(reached)==77 and
        graph["module_order"]==[p["module"] for p in graph["providers"]]+[t["module"] for t in targets],
        "Exact necessary import closure, no extra provider or source")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    (OUT/"ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE.json").write_bytes(preentry35_raw)
    (OUT/"ORIGINAL35_CONTROLLER_FAILURE.json").write_bytes(failure35_raw)
    save(OUT/"INPUTS_VERIFIED.json",{
        "status":"EXACT_FIXED59_EIGHTEEN_SOURCE_INPUTS_VERIFIED","selection":m["selection"],
        "source_bundle":m["source_bundle"],"public_types":m["public_types"],
        "prior_descriptor":m["prior_descriptor"],"saved_carrier_catalog":m["saved_carrier_catalog"],
        "current_consumption_context":m["current_consumption_context"],
        "guard24_consumption_snapshot":m["guard24_consumption_snapshot"],
        "guard25_consumption_snapshot":m["guard25_consumption_snapshot"],
        "adopted_guard25_descriptor":m["adopted_guard25_descriptor"],
        "guard26_consumption_snapshot":m["guard26_consumption_snapshot"],
        "adopted_guard26_descriptor":m["adopted_guard26_descriptor"],
        "guard27_consumption_snapshot":m["guard27_consumption_snapshot"],
        "adopted_guard27_descriptor":m["adopted_guard27_descriptor"],
        "guard28_consumption_snapshot":m["guard28_consumption_snapshot"],
        "guard29_consumption_snapshot":m["guard29_consumption_snapshot"],
        "guard30_consumption_snapshot":m["guard30_consumption_snapshot"],
        "adopted_guard30_descriptor":m["adopted_guard30_descriptor"],
        "guard31_consumption_snapshot":m["guard31_consumption_snapshot"],
        "adopted_guard31_descriptor":m["adopted_guard31_descriptor"],
        "guard32_consumption_snapshot":m["guard32_consumption_snapshot"],
        "guard33_consumption_snapshot":m["guard33_consumption_snapshot"],
        "guard34_consumption_snapshot":m["guard34_consumption_snapshot"],
        "guard35_pre_entry_snapshot":m["guard35_pre_entry_snapshot"],
        "guard36_consumption_snapshot":m["guard36_consumption_snapshot"],
        "historical_original36_manifest":m["historical_original36_manifest"],
        "adopted_guard36_descriptor":m["adopted_guard36_descriptor"],
        "adopted_guard34_descriptor":m["adopted_guard34_descriptor"],
        "adopted_guard32_descriptor":m["adopted_guard32_descriptor"],
        "adopted_guard28_descriptor":m["adopted_guard28_descriptor"],
        "saved_affine_descriptor":m["saved_affine_descriptor"],"saved_affine_snapshot":m["saved_affine_snapshot"],
        "current_owner_qualification":m["current_owner_qualification"],
        "current_dependency_bindings":m["current_dependency_bindings"],
        "providers_to_copy":59,"saved_git_providers_to_copy":59,"first_carrier_provider_to_copy":0,
        "native_providers_to_copy":34,"external_providers_to_copy":25,"provider_object_bytes":38932776,
        "new_external_archive_acquisitions_planned":0,"new_sources":18,"new_source_bytes":222415,
        "new_full_public_types":70,"new_ordered_source_audits":57,
        "excluded_previously_entered_or_qualified_source_ids":962,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "external_new_full_public_type_credit":0,"old_archive_downloads":0,
        "old_original_endpoint_requests":0,"historical_registry_or_ledger_writes":0})
    return m
