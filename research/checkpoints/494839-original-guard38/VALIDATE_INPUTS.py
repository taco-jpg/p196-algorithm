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
    require(m["schema"]=="P196_ORIGINAL_GUARD38_NATIVE_MANIFEST_V1" and
        m["task"]==a["task"]==TASK and a["manifest"]==MANIFEST_PIN,
        "Exact current manifest and Root authority")
    shared=["counts","limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","workflow_path","checkpoint_root","activation_path","separate_official_object_checker","automatic_retry_allowed","global_qualification_policy","owner_freeze","guard23_snapshot","guard24_consumption_snapshot","adopted_guard25_descriptor","adopted_guard25_helper","adopted_guard25_retention","guard25_consumption_snapshot","adopted_guard26_descriptor","adopted_guard26_helper","adopted_guard26_retention","guard26_consumption_snapshot","current_owner_qualification","adopted_guard27_helper","adopted_guard27_descriptor","adopted_guard27_retention","guard27_consumption_snapshot","adopted_guard28_helper","adopted_guard28_descriptor","adopted_guard28_retention","guard28_consumption_snapshot","saved_affine_helper","saved_affine_descriptor","saved_affine_retention","saved_affine_snapshot","guard29_consumption_snapshot","adopted_guard30_helper","adopted_guard30_descriptor","adopted_guard30_retention","guard30_consumption_snapshot","adopted_guard31_helper","adopted_guard31_descriptor","adopted_guard31_retention","guard31_consumption_snapshot","adopted_guard32_helper","adopted_guard32_descriptor","adopted_guard32_retention","guard32_consumption_snapshot","guard33_consumption_snapshot","adopted_guard34_helper","adopted_guard34_descriptor","adopted_guard34_retention","guard34_consumption_snapshot","guard35_pre_entry_snapshot","adopted_guard36_helper","adopted_guard36_descriptor","adopted_guard36_retention","guard36_consumption_snapshot","historical_original36_manifest","adopted_guard37_helper","adopted_guard37_descriptor","adopted_guard37_retention","guard37_consumption_snapshot","historical_original37_manifest","selection"]
    require(all(m[k]==a[k] for k in shared),"Literal Root-frozen current inputs")
    require(m["limits"]=={"timeout_seconds":1200,"address_space_bytes":6442450944,"jobs":1} and
        a["dependency_cache_rebuild_authorized"] is False and a["dependency_cache_source_ids"]==[] and
        a["source_invocations_per_identity_in_this_run"]==1 and
        a["prior_qualified_objects_copied"]==a["saved_git_qualified_objects_copied"]==77 and
        a["native_qualified_objects_copied"]==52 and a["root361_qualified_objects_copied"]==25 and
        a["new_external_carrier_objects_copied"]==a["new_external_archive_acquisitions"]==0 and
        all(a[k]==0 for k in ("root361_new_full_public_type_credit","restored_provider_compiler_invocations",
            "prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests",
            "historical_registry_or_ledger_writes")) and
        a["automatic_retry_allowed"] is False and a["separate_official_object_checker"] is False,
        "One fresh ten-source batch; no admitted provider or type replay")
    selection_raw=get_blob(m["selection"]);selection=json.loads(selection_raw)
    require(selection["schema"]=="P196_ORIGINAL_GUARD38_EXACT_SELECTION_V1" and
        selection["status"]=="FIXED_TEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY" and
        {k:v for k,v in selection.items() if k not in ("schema","status")}==
        {k:v for k,v in m.items() if k not in ("schema","selection")},
        "Literal immutable selection and manifest")
    require(m["counts"]=={"restored_qualified_objects":77,"native_qualified_objects":52,"external_original_objects":25,"restored_object_bytes":47937200,"native_object_bytes":38043864,"external_object_bytes":9893336,"saved_git_objects":77,"saved_git_object_bytes":47937200,"saved_git_payload_bytes":38637577,"first_carrier_objects":0,"first_carrier_object_bytes":0,"new_external_archive_acquisitions":0,"external_new_full_public_type_credit":0,"dependency_cache_sources":0,"new_guard_sources":10,"source_processes_max":10,"source_bytes":86723,"total_source_ordered_axioms":17,"new_public_types":20,"imported_type_audits_max":10,"driver_bytes":36123,"bounded_computational_sources":0,"quarantined_objects":0,"quarantined_type_audits":0,"old_source_or_type_replays":0} and
        m["workflow_path"]==WORKFLOW_PATH and m["checkpoint_root"]==CHECKPOINT_ROOT and
        m["activation_path"]==ACTIVATION_PATH and m["automatic_retry_allowed"] is False and
        m["separate_official_object_checker"] is False and
        m["runtime"]["archive"]["sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
        m["runtime"]["executable"]["sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
        "Exact77/ten/20/17 scope and identical official runtime")
    require(m["historical_original37_manifest"]=={"git_blob":"b5c410aef1d329fda8f672f4f4cb211bcf3a91c8","bytes":294348,"sha256":"5a334faab0edff7d8f45552d9db60d70dceb85088d076a516bf0274d3098d451"},
        "Exact executed original37 manifest is the inheritance authority")
    historical37=json.loads(get_blob(m["historical_original37_manifest"]))
    inherited=["limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot","guard24_consumption_snapshot","adopted_guard25_descriptor","adopted_guard25_helper","adopted_guard25_retention","guard25_consumption_snapshot","adopted_guard26_descriptor","adopted_guard26_helper","adopted_guard26_retention","guard26_consumption_snapshot","adopted_guard27_helper","adopted_guard27_descriptor","adopted_guard27_retention","guard27_consumption_snapshot","adopted_guard28_helper","adopted_guard28_descriptor","adopted_guard28_retention","guard28_consumption_snapshot","saved_affine_helper","saved_affine_descriptor","saved_affine_retention","saved_affine_snapshot","guard29_consumption_snapshot","adopted_guard30_helper","adopted_guard30_descriptor","adopted_guard30_retention","guard30_consumption_snapshot","adopted_guard31_helper","adopted_guard31_descriptor","adopted_guard31_retention","guard31_consumption_snapshot","adopted_guard32_helper","adopted_guard32_descriptor","adopted_guard32_retention","guard32_consumption_snapshot","guard33_consumption_snapshot","adopted_guard34_helper","adopted_guard34_descriptor","adopted_guard34_retention","guard34_consumption_snapshot","guard35_pre_entry_snapshot","adopted_guard36_helper","adopted_guard36_descriptor","adopted_guard36_retention","guard36_consumption_snapshot","historical_original36_manifest"]
    require(historical37["schema"]=="P196_ORIGINAL_GUARD37_NATIVE_MANIFEST_V1" and
        all(m[k]==historical37[k] for k in inherited),
        "All prior59 descriptors, helpers, retentions and historical snapshots remain literal")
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
    adopted37_raw=get_blob(m["adopted_guard37_descriptor"]);adopted37=json.loads(adopted37_raw)
    require(adopted37["schema"]=="P196_GUARD38_ADOPTED_GUARD37_OBJECT_DESCRIPTOR_V1" and
        adopted37["status"]=="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS" and
        adopted37["adoption_bound"] is True and
        get_blob(m["adopted_guard37_helper"]).decode("utf-8") in Path(__file__).read_text(encoding="utf-8") and
        all(m[k]==v for k,v in adopted37["parent_saved59"]["manifest_bindings"].items()) and
        adopted37["original_manifest"]==m["historical_original37_manifest"] and
        adopted37["original_targets"]==historical37["build_order"] and
        adopted37["authorities"]==m["guard37_consumption_snapshot"] and
        adopted37["current_consumption_context"]==m["current_consumption_context"] and
        [p["index"] for p in adopted37["providers"]]==list(range(59,77)) and
        [p["original_index"] for p in adopted37["providers"]]==list(range(18)) and
        m["adopted_guard37_retention"]==[{"path":p["retained_path"],"pin":p["object"]}
            for p in adopted37["providers"]] and
        sum(p["object"]["bytes"] for p in adopted37["providers"])==9004424 and
        adopted37["counts"]["new_full_public_type_credit"]==0,
        "Eighteen actual37 admitted objects copied after the literal saved59 scope")
    snapshot=m["guard37_consumption_snapshot"]
    adoption_raw=get_blob(snapshot["adoption"]);adoption=json.loads(adoption_raw)
    custody_raw=get_blob(snapshot["custody"]);custody=json.loads(custody_raw)
    current_raw=get_blob(m["current_consumption_context"]);consumed=json.loads(current_raw)
    prior=json.loads(get_blob(historical37["current_consumption_context"]))
    require(adoption==adopted37["expected_original_adoption"] and
        custody==adopted37["expected_root_custody"] and
        adoption["schema"]=="P196_GUARD37_ROOT_ORIGINAL_PARTITION_ADOPTION_V1" and
        adoption["status"]=="VERIFIED_ORIGINAL_PARTITION_EIGHTEEN_SOURCE_AND_TYPE_ADMISSIONS" and
        adoption["observer_result"]==snapshot["observation"] and adoption["observer_peer"]==snapshot["observer_peer"] and
        adoption["custody"]==snapshot["custody"] and adoption["inventory"]==snapshot["inventory"] and
        adoption["comparisons"]==4294 and adoption["findings"]==[] and
        adoption["original_provider_count"]==59 and adoption["provider_count_after_admission"]==77 and
        adoption["new_original_object_bytes"]==9004424 and
        len(adoption["source_and_type_admissions"])==len(adoption["consumed"])==18 and
        adoption["rejected_sources"]==adoption["uninvoked"]==[] and
        consumed["schema"]=="P196_CURRENT_CONSUMPTION_CONTEXT_AFTER_GUARD37_V1" and
        consumed["status"]=="CURRENT_AFTER_COMPLETE_ORIGINAL37_PARTITION" and
        consumed["prior_context"]==historical37["current_consumption_context"] and
        consumed["prior_count"]==prior["count"]==len(prior["excluded_source_ids"])==962 and
        consumed["count"]==len(consumed["excluded_source_ids"])==len(set(consumed["excluded_source_ids"]))==980 and
        consumed["entered_guard37"]==adoption["consumed"] and consumed["entered_guard37_count"]==18 and
        consumed["guard37_adoption"]==snapshot["adoption"] and
        consumed["guard37_observation"]==snapshot["observation"] and
        consumed["guard37_inventory"]==snapshot["inventory"] and consumed["guard37_uninvoked"]==[] and
        consumed["excluded_source_ids"]==sorted(prior["excluded_source_ids"]+
            [r["source"]["git_blob"] for r in adoption["consumed"]]),
        "Exact complete original37 admission and authenticated sorted980 consumption context")
    require([r["index"] for r in adoption["consumed"]]==list(range(18)) and
        all(r["source"]==t["source"] and r["module"]==t["module"] and r["reentry_allowed"] is False
            for r,t in zip(adoption["consumed"],historical37["build_order"])),
        "Only the eighteen actually entered original37 identities extend prior962")
    preentry35_raw=get_blob(m["guard35_pre_entry_snapshot"]["closure"])
    failure35_raw=get_blob(m["guard35_pre_entry_snapshot"]["controller_failure"])
    preentry35=json.loads(preentry35_raw)
    require(preentry35["schema"]=="P196_ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE_V1" and
        preentry35["status"]=="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY" and
        preentry35["source_result_partition_complete"] is False and
        preentry35["execution_facts"]=={"failed_in_validate_inputs_before_restoration":True,
            "official_sdk_install_started":False,"source_processes":0,"provider_processes":0,
            "imported_type_processes":0,"consumed_source_ids":[],"new_object_admissions":0,
            "new_full_type_admissions":0,"actual_result_observer_invocations":0},
        "Historical35 remains zero-entry evidence, not a source partition or admission")
    targets=m["build_order"];ids=[t["source"]["git_blob"] for t in targets]
    require(len(targets)==len(set(t["module"] for t in targets))==len(set(ids))==10 and
        ids==a["source_ids"]==a["new_guard_source_ids"] and
        not set(ids).intersection(consumed["excluded_source_ids"]) and
        sum(t["source"]["bytes"] for t in targets)==86723 and
        [t["public_type_count"] for t in targets]==[4,2,2,2,1,2,3,2,1,1] and
        [len(t["audits"]) for t in targets]==[2,2,1,2,1,2,3,2,1,1] and
        a["source_owner_conflict_checked"] is True and
        m["owner_freeze"]["root_rechecks_first_native_ownership_before_activation"] is True,
        "Ten exact unconsumed source identities under Root's fresh-entry authority")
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
    expected_providers += [{**{k:p[k] for k in ("module","source","object","imports","kind")},
        "transport_kind":"ADOPTED_GUARD37_RAW_GIT_PROVIDER"} for p in adopted37["providers"]]
    require(graph["schema"]=="P196_ORIGINAL_GUARD38_EXACT_DEPENDENCIES_V1" and
        graph["historical_original37_manifest"]==m["historical_original37_manifest"] and
        graph["historical_original37_graph"]==historical37["current_dependency_bindings"] and
        graph["original37_adoption"]==snapshot["adoption"] and
        graph["current_actual77"]==adopted37["current_actual77"] and
        graph["current_consumption_context"]==m["current_consumption_context"] and
        graph["adopted_guard37_descriptor"]==m["adopted_guard37_descriptor"] and
        graph["providers"]==expected_providers and
        graph["selected"]==[{k:t[k] for k in ("index","module","source","imports")} for t in targets] and
        graph["counts"]=={"providers":77,"native":52,"external":25,"saved_git_providers":77,
            "first_carrier_providers":0,"selected":10,"modules":87,"missing":0,"cycles":0,"unnecessary":0},
        "Exact current87-module required import cone")
    actual77=json.loads(get_blob(graph["current_actual77"]))
    require(actual77["adoption"]==snapshot["adoption"] and actual77["current980"]==m["current_consumption_context"] and
        len(actual77["providers"])==77 and actual77["counts"]["object_bytes"]==47937200 and
        [{k:p[k] for k in ("module","source","object","imports")} for p in actual77["providers"]]==
            [{k:p[k] for k in ("module","source","object","imports")} for p in expected_providers],
        "Every provider source and exact object is in Root's current actual77 pool")
    owner=json.loads(get_blob(m["current_owner_qualification"]))
    require(owner["schema"]=="P196_GUARD38_CURRENT_SOURCE_OWNER_QUALIFICATION_V1" and
        owner["status"]=="CURRENT_77_QUALIFIED_PLUS_10_UNCOMPILED" and
        owner["adoption"]==snapshot["adoption"] and owner["current_pool"]==graph["current_actual77"] and
        owner["current_context"]==m["current_consumption_context"] and
        owner["historical_documents_unchanged"] is True and owner["new_compiler_or_type_credit"]==0 and
        owner["counts"]=={"prior_qualified":77,"selected_uncompiled":10,"whole_modules":87,
            "additional_providers":0,"missing_carriers":0} and len(owner["current_owners"])==87 and
        [{k:p[k] for k in ("module","source","object","imports","kind","transport_kind")}
            for p in owner["current_owners"][:77]]==expected_providers and
        all(p["status"]=="QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY" and p["new_full_type_credit"]==0 and
            p["current_pool_locator"]=={"document":graph["current_actual77"],"path":["providers",j]}
            for j,p in enumerate(owner["current_owners"][:77])) and
        all(p["module"]==t["module"] and p["source"]==t["source"] and p["imports"]==t["imports"] and
            p["object"] is None and p["status"]=="SELECTED_SOURCE_ONLY_UNCOMPILED" and
            p["new_native_credit"]==0 and p["author_api"]==t["author_api"] and
            p["independent_peer"]==t["independent_peer"]
            for p,t in zip(owner["current_owners"][77:],targets)),
        "Additive current-owner qualification preserves every historical API")
    seen=set(OFFICIAL_SDK_MODULES)
    for p in graph["providers"]:
        require(p["module"] not in seen and all(n in seen for n in p["imports"]),
            "Topological exact prior import")
        seen.add(p["module"])
    bundle=json.loads(get_blob(m["source_bundle"]));types=json.loads(get_blob(m["public_types"]))
    require(bundle["schema"]=="P196_ORIGINAL_GUARD38_COMPLETE_SOURCE_BUNDLE_V1" and
        len(bundle["rows"])==10 and bundle["source_bytes"]==86723 and bundle["driver_bytes"]==36123 and
        types["schema"]=="P196_ORIGINAL_GUARD38_20_COMPLETE_PUBLIC_TYPES_V1" and
        types["status"]=="TEN_FRESH_IDENTITIES_20_COMPLETE_TYPES" and
        types["counts"]=={"sources":10,"source_bytes":86723,"driver_bytes":36123,"public_types":20,"ordered_audits":17} and
        len(types["modules"])==10 and len(types["rows"])==20 and
        m["public_type_audits_by_module"]=={t["module"]:t["public_type_audit"] for t in targets},
        "Whole ten sources and20 exact public-type bindings")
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
    require(reached==set(all_rows) and len(reached)==87 and
        graph["module_order"]==[p["module"] for p in graph["providers"]]+[t["module"] for t in targets],
        "Exact necessary import closure, no extra provider or source")
    (OUT/"MANIFEST.json").write_bytes(raw);(OUT/"SELECTION.json").write_bytes(selection_raw)
    (OUT/"ROOT_ORIGINAL35_PRE_ENTRY_CLOSURE.json").write_bytes(preentry35_raw)
    (OUT/"ORIGINAL35_CONTROLLER_FAILURE.json").write_bytes(failure35_raw)
    (OUT/"ROOT_ORIGINAL37_ADOPTION.json").write_bytes(adoption_raw)
    (OUT/"ROOT_ORIGINAL37_CUSTODY.json").write_bytes(custody_raw)
    (OUT/"ROOT_CURRENT980.json").write_bytes(current_raw)
    fields=[k for k in inherited if k.endswith("_descriptor") or k.endswith("_snapshot")]
    verified={k:m[k] for k in fields}
    verified.update({"status":"EXACT_FIXED77_TEN_SOURCE_INPUTS_VERIFIED","selection":m["selection"],
        "source_bundle":m["source_bundle"],"public_types":m["public_types"],
        "prior_descriptor":m["prior_descriptor"],"saved_carrier_catalog":m["saved_carrier_catalog"],
        "current_consumption_context":m["current_consumption_context"],
        "current_owner_qualification":m["current_owner_qualification"],
        "current_dependency_bindings":m["current_dependency_bindings"],
        "historical_original36_manifest":m["historical_original36_manifest"],
        "historical_original37_manifest":m["historical_original37_manifest"],
        "guard37_consumption_snapshot":m["guard37_consumption_snapshot"],
        "adopted_guard37_descriptor":m["adopted_guard37_descriptor"],
        "providers_to_copy":77,"saved_git_providers_to_copy":77,"first_carrier_provider_to_copy":0,
        "native_providers_to_copy":52,"external_providers_to_copy":25,"provider_object_bytes":47937200,
        "new_external_archive_acquisitions_planned":0,"new_sources":10,"new_source_bytes":86723,
        "new_full_public_types":20,"new_ordered_source_audits":17,
        "excluded_previously_entered_or_qualified_source_ids":980,
        "restored_provider_compiler_invocations":0,"prior_passed_type_audit_reexecutions":0,
        "external_new_full_public_type_credit":0,"old_archive_downloads":0,
        "old_original_endpoint_requests":0,"historical_registry_or_ledger_writes":0})
    save(OUT/"INPUTS_VERIFIED.json",verified)
    return m

