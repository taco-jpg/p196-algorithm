def continuation64_guard(m,archived63,dispositions63,registry1073,consumed756):
    require(m["schema"]=="P196_NATIVE64_FROZEN_PREENTRY_CONTINUATION_MANIFEST_V1" and
            m["status"]=="FROZEN_SOURCE_ONLY_AWAITING_ROOT_ACTIVATION" and
            m["repository"]==REPO and m["branch"]==CURRENT_NATIVE_BRANCH and
            all(m[key]==archived63[key] for key in (
                "runtime","partial_artifact","providers","provider_count","provider_raw_bytes",
                "stdlib_provider","limits","native_owner","execution_order","source_revision_qualification",
                "activation_owner","retained_foundation","legacy_checkout_archive")),
            "Native64 retains exact providers, runtime, limits and source-entry behavior")
    require(m["subjects"][:71]==archived63["subjects"] and len(archived63["subjects"])==71 and
            m["subjects"][71:]==NATIVE64_DIRECT_R14_SUBJECTS,
            "The original71 dictionaries stay literal and the reviewed direct-R14 pair is a separate suffix")
    require(m["preparation"]=={
        "schema":"NATIVE64_ORIGINAL63_ZERO_CONSUMPTION_AND_DIRECT_R14",
        "selection":NATIVE64_SELECTION_PIN,"continuation":NATIVE64_CONTINUATION_PIN,
        "original63_record":NATIVE63_PREENTRY_RECORD_PIN,"original63_index":NATIVE63_PREENTRY_INDEX_PIN,
        "original63_manifest":NATIVE63_ORIGINAL_MANIFEST_PIN,"original63_controller":NATIVE63_ORIGINAL_CONTROLLER_PIN,
        "original63_selection":NATIVE63_SELECTION_PIN,"original63_continuation":NATIVE63_CONTINUATION_PIN,
        "canonical61_record":NATIVE61_RECORD_PIN,"canonical61_adoption":NATIVE62_ADOPTION_PIN,
        "current_execution_authority":NATIVE64_AUTHORITY_PIN,"archive_input_transport":NATIVE64_ARCHIVE_TRANSPORT_PIN,
        "input_custody":NATIVE64_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "original63_evidence_commit":NATIVE63_EVIDENCE_COMMIT,
        "original63_recovery_publication_commit":NATIVE63_RECOVERY_PUBLICATION_COMMIT,
        "source_approval":NATIVE64_SOURCE_SELECTION_REVIEW_PIN},
        "Original63 failure, physical custody, recovery publication and new source authority retain distinct roles")
    selection=json.loads(get_blob(NATIVE64_SELECTION_PIN))
    plan=json.loads(get_blob(NATIVE64_CONTINUATION_PIN))
    inventory=json.loads(get_blob(NATIVE64_INVENTORY_PIN))
    require(selection["schema"]=="P196_NATIVE64_EXACT_SOURCE_SELECTION_V1" and
            selection["status"]=="FROZEN_UNINVOKED_PENDING_FINAL_CONTROL_FREEZE" and
            selection["repository"]==REPO and selection["subjects"]==m["subjects"]==inventory["subjects"] and
            selection["original63_selection"]==NATIVE63_SELECTION_PIN and
            selection["original63_manifest"]==NATIVE63_ORIGINAL_MANIFEST_PIN and
            selection["original63_preentry_record"]==NATIVE63_PREENTRY_RECORD_PIN and
            selection["original63_publication"]==NATIVE63_PREENTRY_INDEX_PIN and
            selection["original63_evidence_commit"]==NATIVE63_EVIDENCE_COMMIT and
            selection["canonical_record"]==NATIVE61_RECORD_PIN and
            selection["accepted_provider_registry"]==NATIVE64_REGISTRY_PIN and
            selection["cumulative_consumption"]==NATIVE64_CUMULATIVE_PIN and
            selection["candidate_inventory"]==NATIVE64_INVENTORY_PIN and
            selection["historical71_source_approval"]==NATIVE62_FROZEN_COHORT_FACTS["root_source_approval"] and
            selection["direct_r14_source_peer"]==NATIVE64_DIRECT_R14_PEER_PIN and
            selection["source_dispositions"]==dispositions63 and
            selection["partitions"]=={"unchanged_original63":list(range(71)),"direct_r14_append":[71,72]} and
            selection["counts"]==NATIVE64_FROZEN_COHORT_FACTS and
            selection["old71_source_changes"]==selection["old71_audit_changes"]==selection["old71_import_changes"]==0 and
            selection["activation_owner"]=="Root only" and selection["execution_performed"] is False and
            selection["root_final_control_freeze_required"] is True,
            "Exact source selection binds all71 zero-entry rows and only two new reviewed subjects")
    ids=[x["source"]["git_blob"] for x in m["subjects"]]
    require(ids==NATIVE64_TARGETS and ids[:71]==NATIVE63_TARGETS and
            len(ids)==len(set(ids))==NATIVE64_FROZEN_TARGET_COUNT==73 and
            sum(len(x["audits"]) for x in m["subjects"])==559 and
            sum(x["source"]["bytes"] for x in m["subjects"])==1155557 and
            registry1073==m["providers"] and len(registry1073)==NATIVE64_PROVIDER_COUNT==1073 and
            len(consumed756)==NATIVE64_CONSUMED_COUNT==756 and
            not set(ids)&set(consumed756) and
            not set(ids)&{row["source"]["git_blob"] for row in registry1073},
            "No accepted or consumed source enters the exact73-source loop")
    known={row["module"] for row in registry1073}|set(OFFICIAL_SDK_MODULES)
    for index,current in enumerate(m["subjects"]):
        current_raw=get_blob(current["source"])
        require(imports_of(current_raw)==current["imports"] and
                current["module"] not in known and set(current["imports"])<=known and
                current["relative_source"]==current["module"].replace(".","/")+".lean",
                "All73 exact whole-source imports are topological against accepted providers and preceding subjects")
        if index>=71:
            require(current["index"]==index and current["status"]=="POST_ORIGINAL63_DIRECT_R14_UNINVOKED" and
                    current["partition"]=="direct_r14_append" and current["original63_index"] is None and
                    current["packet"]=="DirectR14" and
                    current["source_review_authority"]=={
                        "source":current["source"],"author_index":NATIVE64_DIRECT_R14_AUTHOR_INDEX_PIN,
                        "author_api":NATIVE64_DIRECT_R14_AUTHOR_API_PIN,
                        "independent_peer":NATIVE64_DIRECT_R14_PEER_PIN},
                    "Each appended subject binds the exact current closed peer without optional historical fields")
        known.add(current["module"])
    require(plan["schema"]=="P196_NATIVE64_ZERO_CONSUMPTION_CONTINUATION_V1" and
            plan["status"]=="FROZEN_SOURCE_ONLY_PENDING_ROOT_ACTIVATION" and
            plan["selection"]==NATIVE64_SELECTION_PIN and plan["inventory"]==NATIVE64_INVENTORY_PIN and
            plan["original63_record"]==NATIVE63_PREENTRY_RECORD_PIN and
            plan["original63_index"]==NATIVE63_PREENTRY_INDEX_PIN and
            plan["original63_controller"]==NATIVE63_ORIGINAL_CONTROLLER_PIN and
            plan["original63_manifest"]==NATIVE63_ORIGINAL_MANIFEST_PIN and
            plan["original63_ancestry"]==NATIVE63_ORIGINAL_ANCESTRY_PIN and
            plan["original63_continuation"]==NATIVE63_CONTINUATION_PIN and
            plan["canonical_record"]==NATIVE61_RECORD_PIN and
            plan["canonical_adoption"]==NATIVE62_ADOPTION_PIN and
            plan["registry"]==NATIVE64_REGISTRY_PIN and plan["consumption"]==NATIVE64_CUMULATIVE_PIN and
            plan["source_approval"]==NATIVE64_SOURCE_SELECTION_REVIEW_PIN and
            plan["terminal63_helper"]==NATIVE64_PREENTRY_HELPER_PIN and
            plan["terminal63_helper_peer"]==NATIVE64_PREENTRY_HELPER_PEER_PIN and
            plan["optional_overlay_helper"]==NATIVE64_OPTIONAL_OVERLAY_HELPER_PIN and
            plan["optional_overlay_peer"]==NATIVE64_OPTIONAL_OVERLAY_PEER_PIN and
            plan["corrected_call_manifest"]==NATIVE62_ORIGINAL_MANIFEST_PIN and
            plan["direct_r14_peer"]==NATIVE64_DIRECT_R14_PEER_PIN and
            plan["counts"]==NATIVE64_FROZEN_COHORT_FACTS and
            plan["ancestry_bounds"]=={"prefix":768,"suffix":128,"total":896} and
            plan["historical_functions_changed"]==0 and plan["source_invocations"]==0 and
            plan["accepted_provider_invocations"]==0 and plan["automatic_retry_allowed"] is False,
            "The successor-only optional-key correction preserves strict authority equality and historical controls")
    save(OUT/"NATIVE64_SOURCE_SELECTION.json",selection)
    save(OUT/"NATIVE64_CONTINUATION.json",plan)
    return {"selected":73,"audits":559,"source_bytes":1155557,"original63_uninvoked":71,
        "direct_r14_uninvoked":2,"original63_consumed":0,"accepted":1073,"consumed":756}

