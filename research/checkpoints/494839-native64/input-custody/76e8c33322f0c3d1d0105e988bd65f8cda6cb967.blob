def continuation62_optional_overlay64_guard(m,archived61,record61,rows61,registry1073,consumed756):
    require(m["schema"]=="P196_NATIVE62_FROZEN_TERMINAL_CONTINUATION_MANIFEST_V1" and
            m["status"]=="FROZEN_SOURCE_ONLY_AWAITING_ROOT_ACTIVATION" and
            m["repository"]==REPO and m["branch"]==CURRENT_NATIVE_BRANCH and
            all(m[key]==archived61[key] for key in ("native_owner","execution_order","activation_owner")),
            "Separate current62 scope preserves exact execution semantics and Root ownership")
    require(m["preparation"]=={
        "schema":"NATIVE62_ORIGINAL61_MEASURED_CONTINUATION",
        "selection":NATIVE62_SELECTION_PIN,"continuation":NATIVE62_CONTINUATION_PIN,
        "original61_record":NATIVE61_RECORD_PIN,"original61_manifest":NATIVE61_ORIGINAL_MANIFEST_PIN,
        "original61_controller":NATIVE61_ORIGINAL_CONTROLLER_PIN,
        "current_execution_authority":NATIVE62_AUTHORITY_PIN,
        "archive_input_transport":NATIVE62_ARCHIVE_TRANSPORT_PIN,
        "candidate_inventory":NATIVE62_CANDIDATE_INVENTORY_PIN,
        "current_source_dispositions":NATIVE62_SOURCE_STATUS_OVERLAY_PIN,
        "historical_input_custody":NATIVE50_HISTORICAL_INPUT_CUSTODY,
        "historical_control_inventory":NATIVE50_HISTORICAL_CUSTODY_PIN,
        "native50_input_custody":NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native51_input_custody":NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native52_input_custody":NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native53_input_custody":NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native54_input_custody":NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native55_input_custody":NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native56_input_custody":NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native57_input_custody":NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native58_input_custody":NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native60_input_custody":NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native61_input_custody":NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
        "native59_input_custody":NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY},
        "Exact independently frozen62 continuation bindings")
    facts=NATIVE62_FROZEN_COHORT_FACTS
    require(isinstance(facts,dict) and
            type(facts["subject_count"]) is int and
            facts["subject_count"]==NATIVE62_FROZEN_TARGET_COUNT==56+facts["new_math_count"] and
            facts["new_math_count"]>0 and
            type(facts["audit_count"]) is int and facts["audit_count"]>0 and
            type(facts["source_bytes"]) is int and facts["source_bytes"]>0,
            "Root must freeze the complete measured continuation and reviewed new-math closure before source entry")
    selection_raw=get_blob(NATIVE62_SELECTION_PIN);selection=json.loads(selection_raw)
    plan_raw=get_blob(NATIVE62_CONTINUATION_PIN);plan=json.loads(plan_raw)
    inventory_raw=get_blob(NATIVE62_CANDIDATE_INVENTORY_PIN);inventory=json.loads(inventory_raw)
    old_plan=json.loads(get_blob(NATIVE61_CONTINUATION_PIN))
    index61=json.loads(get_blob(NATIVE61_FILE_INDEX_PIN))
    files61={entry["path"]:{key:entry[key] for key in ("git_blob","bytes","sha256")} for entry in index61["files"]}
    require(m["providers"]==registry1073 and m["provider_count"]==NATIVE62_PROVIDER_COUNT==1073 and
            len(registry1073)==1073 and len(consumed756)==NATIVE62_CONSUMED_COUNT==756 and
            m["provider_raw_bytes"]==sum(row["object"]["bytes"] for row in registry1073)==738961256 and
            record61["counts"]["proposed_accepted_after"]==1073 and
            record61["counts"]["proposed_consumed_after"]==756 and
            record61["adoption_authorized"] is True and record61["root_adoption_required"] is False,
            "All1073 exact project providers remain restore-only; global756 preserves all prior732 and24 Original61 entries")
    for key in ("runtime","partial_artifact","stdlib_provider","limits","retained_foundation",
                "legacy_checkout_archive","source_revision_qualification"):
        require(m[key]==archived61[key],"Historical restoration, archive transport and proof budgets are unchanged")
    require(selection["schema"]=="P196_NATIVE62_EXACT_SOURCE_SELECTION_V1" and
            selection["status"]=="FROZEN_UNINVOKED_PENDING_FINAL_CONTROL_FREEZE" and
            selection["repository"]==REPO and selection["subjects"]==m["subjects"] and
            selection["accepted_provider_count"]==1073 and
            selection["accepted_provider_registry"]==NATIVE62_REGISTRY_PIN and
            selection["prior_native61_record"]==NATIVE61_RECORD_PIN and
            selection["original61_selection"]==NATIVE61_SELECTION_PIN and
            selection["cumulative_consumption"]==NATIVE62_CUMULATIVE_PIN and
            selection["candidate_inventory"]==NATIVE62_CANDIDATE_INVENTORY_PIN and
            selection["current_disposition_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN and
            selection["root_final_control_freeze_required"] is True and
            selection["activation_owner"]=="Root only" and selection["execution_performed"] is False,
            "Current62 binds actual measured61 outcomes and the exact Root-frozen source selection")
    require(inventory["schema"]=="P196_NATIVE62_CANDIDATE_INVENTORY_V1" and
            inventory["status"]=="SOURCE_ONLY_COMPLETE_NOT_ACTIVATED_ROOT_FREEZE_REQUIRED" and
            inventory["canonical"]=={
                "record":NATIVE61_RECORD_PIN,"adoption":NATIVE62_ADOPTION_PIN,
                "registry":NATIVE62_REGISTRY_PIN,"consumption":NATIVE62_CUMULATIVE_PIN} and
            inventory["previous_original"]=={
                "number":61,"run":NATIVE61_ORIGINAL_RUN,"job":NATIVE61_ORIGINAL_JOB,
                "record":NATIVE61_RECORD_PIN,"adoption":NATIVE62_ADOPTION_PIN,
                "inventory":NATIVE61_CANDIDATE_INVENTORY_PIN,
                "manifest":NATIVE61_ORIGINAL_MANIFEST_PIN,"selection":NATIVE61_SELECTION_PIN} and
            inventory["counts"]==selection["counts"]==facts["inventory_counts"] and
            facts["inventory_counts"]["subjects"]==facts["subject_count"] and
            facts["inventory_counts"]["ordered_audits"]==facts["audit_count"] and
            facts["inventory_counts"]["source_bytes"]==facts["source_bytes"] and
            facts["inventory_counts"]["measured_original61_repairs"]==4 and
            facts["inventory_counts"]["unchanged_original61_explicit_uninvoked"]==52 and
            facts["inventory_counts"]["new_mathematical_modules"]==facts["new_math_count"] and
            facts["inventory_counts"]["missing_imports"]==facts["inventory_counts"]["cycles"]==0 and
            inventory["measured_revisions"]==NATIVE62_MEASURED_REPAIRS_PIN and
            inventory["current_disposition_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN and
            inventory["source_bundle"]==selection["source_bundle"]==facts["source_bundle"] and
            inventory["base56"]==facts["base56"] and
            inventory["math13_supplement"]==facts["math13_supplement"] and
            inventory["phase5_to17_authority"]==facts["phase5_to17_authority"] and
            inventory["phase5_to17_closed_peer"]==facts["phase5_to17_closed_peer"] and
            inventory["selection_authorized"] is False and inventory["execution_authorized"] is False and
            inventory["automatic_reentry_allowed"] is False,
            "Exact candidate bytes preserve all original61 dispositions and the complete reviewed source union")
    admission=json.loads(get_blob(NATIVE62_SOURCE_SELECTION_REVIEW_PIN))
    require(admission["schema"]=="P196_NATIVE62_SOURCE_INTAKE_ADMISSION_V1" and
            admission["status"]=="STATIC_SOURCE_INTAKE_VERIFIED_PENDING_ROOT_CONTROL_FREEZE" and
            admission["inventory"]==NATIVE62_CANDIDATE_INVENTORY_PIN and
            admission["sources"]==inventory["source_bundle"] and
            admission["registry"]==NATIVE62_REGISTRY_PIN and
            admission["global_consumption"]==NATIVE62_CUMULATIVE_PIN and
            admission["original61_record"]==NATIVE61_RECORD_PIN and
            admission["subjects"]==[{
                "index":row["index"],"module":row["module"],"source":row["source"],
                "partition":row["partition"],"peer":row["source_review_authority"].get("independent_peer")}
                for row in inventory["subjects"]] and
            admission["counts"]==facts["admission_counts"] and
            all(admission["counts"][key]==value for key,value in facts["inventory_counts"].items()
                if key not in ("missing_imports","cycles")) and
            admission["source_only"] is True and admission["findings"]==[] and
            len(admission["checks"])==facts["intake_check_count"] and facts["intake_check_count"]>0 and all(row["ok"] is True for row in admission["checks"]) and
            admission["current_disposition_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN and
            admission["review_authorities"]==facts["independent_peer_pins"] and
            admission["source_invocations"]==admission["compiler_invocations"]==admission["ref_mutations"]==0 and
            selection["source_selection_authority"]==NATIVE62_SOURCE_SELECTION_REVIEW_PIN,
            "Exact author intake checks and independent source peers are bound; Root's current freeze owns entry")
    source_approval=json.loads(get_blob(facts["root_source_approval"]))
    require(source_approval["schema"]=="P196_NATIVE62_ROOT_EXACT_SOURCE_APPROVAL_V1" and
            source_approval["status"]=="APPROVED_EXACT_SOURCE_SET_PENDING_FINAL_CONTROL_FREEZE" and
            source_approval["owner"]=="Root494839" and source_approval["selection"]==NATIVE62_SELECTION_PIN and
            source_approval["source_bundle"]==facts["source_bundle"] and
            source_approval["source_selection_authorized"] is True and
            source_approval["controller_generation_authorized"] is True and
            source_approval["execution_authorized"] is False and
            source_approval["activation_authorized_by_this_record"] is False and
            source_approval["independent_comparisons"]==1550 and source_approval["findings"]==[] and
            source_approval["source_or_provider_invocations"]==0 and
            plan["root_source_scope_review"]==facts["root_source_approval"],
            "The exact Root source approval is separate from final controller freeze and activation")
    ids=[row["source"]["git_blob"] for row in m["subjects"]]
    require(ids==NATIVE62_TARGETS and len(ids)==NATIVE62_FROZEN_TARGET_COUNT==facts["subject_count"] and
            len(set(ids))==facts["subject_count"] and m["subjects"]==inventory["subjects"] and
            not set(ids)&set(consumed756) and
            not set(ids)&{row["source"]["git_blob"] for row in registry1073} and
            sum(len(row["audits"]) for row in m["subjects"])==facts["audit_count"] and
            sum(row["source"]["bytes"] for row in m["subjects"])==facts["source_bytes"],
            "All current sources are fresh to every accepted and globally consumed identity")
    pass_indices=[0,1,4,5,6,8,9,24,25,26,31,33,35,36,44,46,49,53,73,74]
    repair_indices=[2,7,37,51]
    unentered_indices=[i for i in range(76) if i not in pass_indices+repair_indices]
    require(len(rows61)==len(archived61["subjects"])==76 and
            all(rows61[i]["classification"]=="CONSUMED_COMPLETE_PASS" and
                rows61[i]["raw_status"]=="PASS" for i in pass_indices) and
            all(rows61[i]["classification"]=="CONSUMED_COMPLETE_REJECTED" and
                rows61[i]["raw_status"]=="REJECTED" for i in repair_indices) and
            all(rows61[i]["classification"]=="EXPLICIT_UNINVOKED" and
                rows61[i]["raw_status"]=="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" for i in unentered_indices) and
            len(unentered_indices)==52,
            "Exact Original61 partition: twenty adopted, four consumed rejected, fifty-two explicitly unentered")
    revision_raw=get_blob(NATIVE62_MEASURED_REPAIRS_PIN);revision=json.loads(revision_raw)
    require(revision["schema"]=="P196_NATIVE62_FOUR_EXACT_SOURCE_REVISIONS_V1" and
            revision["status"]=="SOURCE_ONLY_UNINVOKED" and
            revision["original_record"]==NATIVE61_RECORD_PIN and
            revision["registry"]==NATIVE62_REGISTRY_PIN and
            revision["cumulative_consumption"]==NATIVE62_CUMULATIVE_PIN and
            revision["source_invocations"]==revision["compiler_invocations"]==revision["ref_mutations"]==0 and
            isinstance(revision["subjects"],list) and len(revision["subjects"])==4,
            "Exactly four measured proof-only repairs preserve all original public source contracts")
    require(isinstance(facts["revision_positions"],dict) and
            isinstance(facts["revision_region_counts"],dict) and
            all(str(int(key))==key for key in facts["revision_positions"]) and
            all(str(int(key))==key for key in facts["revision_region_counts"]),
            "Canonical original-index keys in the exact repair maps")
    revision_positions={int(key):value for key,value in facts["revision_positions"].items()}
    revision_region_counts={int(key):value for key,value in facts["revision_region_counts"].items()}
    require(revision_positions=={2:0,7:2,37:23,51:34} and
            revision_region_counts=={2:1,7:5,37:3,51:1},
            "All four changed identities retain their exact original-order positions and ten proof regions")
    core_fields={"module","relative_source","source","imports","audits"}
    peer_authority=json.loads(get_blob(revision["independent_peer_authority"]))
    require(revision["independent_peer_authority"]==inventory["revision_peer_authority"] and
            peer_authority["schema"]=="P196_NATIVE62_FOUR_REVISION_PEER_AUTHORITY_V1" and
            peer_authority["status"]=="ALL_FOUR_SOURCE_REVISIONS_PEER_CLOSED_NATIVE_PENDING" and
            peer_authority["original_record"]==NATIVE61_RECORD_PIN and
            peer_authority["original_consumption"]==NATIVE62_CUMULATIVE_PIN and
            peer_authority["counts"]=={
                "source_subjects":4,"headers_preserved":64,"audits_preserved":39,"findings":0,"regions":10} and
            peer_authority["source_only"] is True and
            peer_authority["current_disposition_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN and
            [group["owner"] for group in peer_authority["peers"]]==["frontier","root"] and
            [group["original_indices"] for group in peer_authority["peers"]]==[[2,7],[37,51]],
            "Both exact independent repair peer groups bind all four current proof-only successors")
    authorities=facts["source_review_authorities"]
    revision_peers={};revision_owners={};revision_overlays={}
    for group in peer_authority["peers"]:
        authority=authorities["repairs"][group["owner"]]
        require(group["peer"]==authority["independent_peer"] and
                group["inverse"]==authority["author_inverse"] and
                authority["current_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN,
                "The independent peer and exact whole inverse bind each measured source successor")
        get_blob(group["peer"]);get_blob(authority["current_overlay"])
        for original_index in group["original_indices"]:
            require(original_index not in revision_peers,"Each rejected original has one exact current independent peer")
            revision_peers[original_index]=group["peer"]
            revision_owners[original_index]=group["owner"]
            revision_overlays[original_index]=authority["current_overlay"]
    require(set(revision_peers)==set(repair_indices) and
            revision_peers[2]["git_blob"]=="942959304b95001250525ab2b989bcb6f7828c07" and
            revision_peers[37]["git_blob"]=="2a5d7a35f800bc048ccf377da951754c58cada6e",
            "Both closed independent peers bind the exact measured Original61 repairs")
    groups=authorities["new_groups"]
    require(list(groups)==facts["new_source_group_order"] and
            [group["independent_peer"]["git_blob"] for group in groups.values()]==facts["new_source_peer_ids"] and
            plan["source_peer_pins"]==[group["independent_peer"] for group in groups.values()] and
            all(group["canonical_disposition_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN
                for group in groups.values()),
            "Every new mathematical or diagnostic source retains its exact closed independent source peer")
    for pin in plan["source_peer_pins"]:get_blob(pin)
    require(plan["source_metadata_pins"]==facts["source_metadata_pins"] and
            NATIVE62_SOURCE_STATUS_OVERLAY_PIN in plan["source_metadata_pins"] and
            all(authority["current_overlay"] in plan["source_metadata_pins"]
                for authority in authorities["repairs"].values()),
            "Current supplier bindings remain additive; every historical source packet stays exact")
    for pin in plan["source_metadata_pins"]:get_blob(pin)
    overlay=json.loads(get_blob(NATIVE62_SOURCE_STATUS_OVERLAY_PIN))
    require(overlay["schema"]=="P196_NATIVE62_CURRENT_SOURCE_DISPOSITION_OVERLAY_V1" and
            overlay["status"]=="SOURCE_ONLY_CURRENT1073_GLOBAL756_ROOT_FREEZE_REQUIRED" and
            overlay["canonical"]=={
                "record":NATIVE61_RECORD_PIN,"adoption":NATIVE62_ADOPTION_PIN,
                "registry":NATIVE62_REGISTRY_PIN,"consumption":NATIVE62_CUMULATIVE_PIN} and
            overlay["original61_source_dispositions"]==rows61 and overlay["execution_count"]==0,
            "Current source-disposition qualification preserves all seventy-six original records")
    for spec,original_index in zip(revision["subjects"],repair_indices):
        current_index=revision_positions[original_index]
        before=archived61["subjects"][original_index];after=m["subjects"][current_index]
        authority=authorities["repairs"][revision_owners[original_index]]
        require(spec["original_index"]==original_index and spec["current_index"]==current_index and
                spec["module"]==before["module"]==after["module"] and
                spec["original_source"]==before["source"] and spec["successor_source"]==after["source"] and
                spec["original_evidence"]==rows61[original_index]["files"]["RECEIPT.json"] and
                spec["original_status"]=="CONSUMED_REJECTED_ORIGINAL61" and
                spec["successor_status"]=="SOURCE_ONLY_UNINVOKED" and
                spec["author"]==revision_owners[original_index] and
                spec["author_inverse"]==authority["author_inverse"] and
                spec["independent_peer"]==revision_peers[original_index] and
                spec["current_binding_overlay"]==revision_overlays[original_index] and
                spec["whole_inverse_verified"] is True and
                spec["public_headers_imports_options_audits_unchanged"] is True and
                len(spec["operations"])==revision_region_counts[original_index],
                "Every proof successor binds its exact rejected original, consumed receipt and closed current peer")
        require(after["original_source"]==before["source"] and
                after["original61_index"]==original_index and
                after["original61_disposition"]==rows61[original_index] and
                after["status"]=="MEASURED_ORIGINAL61_REPAIR_UNINVOKED" and
                after["partition"]=="measured_repair" and
                after["author"]==revision_owners[original_index] and
                all(after[key]==before[key] for key in ("module","relative_source","imports","audits")) and
                after["source_review_authority"]=={
                    "source":after["source"],"author":revision_owners[original_index],
                    "author_inverse":authority["author_inverse"],"author_api":authority["author_api"],
                    "independent_peer":revision_peers[original_index],
                    "current_overlay":revision_overlays[original_index]} and
                after["current_status_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN,
                "Only the four reviewed successor sources change; every original public caller/import/audit remains exact")
        old_raw=get_blob(before["source"]);new_raw=get_blob(after["source"])
        old_text=old_raw.decode("utf-8");new_text=new_raw.decode("utf-8")
        get_blob(spec["author_inverse"])
        forward=old_text
        for operation in spec["operations"]:
            offset=operation["offset_chars"];old=operation["old"];replacement=operation["replacement"]
            require(type(offset) is int and 0<=offset<=len(forward) and
                    isinstance(old,str) and isinstance(replacement,str) and bool(old) and old!=replacement and
                    forward[offset:offset+len(old)]==old and
                    len(forward[:offset].encode("utf-8"))==operation["offset_bytes"],
                    "Each proof-only region applies at exact sequential character and UTF8 byte offsets")
            forward=forward[:offset]+replacement+forward[offset+len(old):]
        restored=new_text
        for operation in reversed(spec["operations"]):
            offset=operation["offset_chars"];replacement=operation["replacement"]
            require(restored[offset:offset+len(replacement)]==replacement,"Exact proof-only inverse region")
            restored=restored[:offset]+operation["old"]+restored[offset+len(replacement):]
        require(forward==new_text and restored==old_text,"Whole source forward and inverse identities")
        old_contract=source_contract(old_raw);new_contract=source_contract(new_raw)
        require(old_contract==new_contract==spec["original_contract"]==spec["successor_contract"],
                "Every original declaration/import/option/ordered audit is preserved without a contract exception")
    unchanged_positions=[]
    for original_index in unentered_indices:
        prior=archived61["subjects"][original_index]
        matches=[j for j,row in enumerate(m["subjects"]) if row["source"]==prior["source"]]
        require(len(matches)==1,"Every unchanged blocked original has one current first-entry target")
        current_index=matches[0];current=m["subjects"][current_index];unchanged_positions.append(current_index)
        require(current["status"]=="ORIGINAL61_EXPLICIT_UNINVOKED_ELIGIBLE" and
                current["partition"]=="unchanged_uninvoked" and
                current["original61_index"]==original_index and
                current["original61_disposition"]==rows61[original_index] and
                current["historical_source_metadata"]==prior and
                all(current[key]==prior[key] for key in core_fields) and
                current["current_status_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN,
                "All52 blocked sources preserve complete source/path/import/audit and original blocked evidence")
    new_positions=facts["new_math_positions"]
    require(new_positions==list(range(56,facts["subject_count"])) and
            [row["original61_index"] for row in m["subjects"][:56]]==
                [i for i in range(76) if i not in pass_indices] and
            len(set(revision_positions.values())|set(unchanged_positions)|set(new_positions))==facts["subject_count"] and
            len(revision_positions)+len(unchanged_positions)+len(new_positions)==facts["subject_count"] and
            [i for i,row in enumerate(m["subjects"]) if row["partition"]=="measured_repair"]==sorted(revision_positions.values()) and
            [i for i,row in enumerate(m["subjects"]) if row["partition"]=="unchanged_uninvoked"]==sorted(unchanged_positions) and
            [i for i,row in enumerate(m["subjects"]) if row["partition"]=="new_math"]==new_positions,
            "Every current source retains exactly one disposition category and the Original61 relative order")
    for current_index in new_positions:
        current=m["subjects"][current_index]
        require(current["packet"] in groups,"Each current mathematical source names an exact frozen authority group")
        group=groups[current["packet"]]
        expected_authority={
            "source":current["source"],"author_index":group["author_index"],
            "author_api":group["author_api"],"independent_peer":group["independent_peer"]}
        if "current_overlay" in group:
            expected_authority["current_overlay"]=group["current_overlay"]
        require(current["status"]=="POST_ORIGINAL61_NEW_MATH_UNINVOKED" and
                current["partition"]=="new_math" and current["original61_index"] is None and
                current["source_review_authority"]==expected_authority and
                group["canonical_disposition_overlay"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN,
                "Every new source binds its closed independent peer and separate current supplier qualification")
    known={row["module"] for row in registry1073}|{"Lean","Std"}
    for current in m["subjects"]:
        current_raw=get_blob(current["source"])
        require(imports_of(current_raw)==current["imports"] and
                current["module"] not in known and
                set(current["imports"])<=known and
                current["relative_source"]==current["module"].replace(".","/")+".lean",
                "Exact whole-source imports are topologically closed against restore-only1073 and preceding targets")
        known.add(current["module"])
    require(plan["schema"]=="P196_NATIVE62_MEASURED_CONTINUATION_V1" and
            plan["status"]=="ROOT_FROZEN_UNACTIVATED" and
            plan["selection"]==NATIVE62_SELECTION_PIN and
            plan["original61_record"]==NATIVE61_RECORD_PIN and
            plan["original61_manifest"]==NATIVE61_ORIGINAL_MANIFEST_PIN and
            plan["original61_selection"]==NATIVE61_SELECTION_PIN and
            plan["original61_continuation"]==NATIVE61_CONTINUATION_PIN and
            plan["accepted_registry"]==NATIVE62_REGISTRY_PIN and
            plan["cumulative_consumption"]==NATIVE62_CUMULATIVE_PIN and
            plan["adoption61"]==NATIVE62_ADOPTION_PIN and
            plan["native61_terminal_consumption"]==NATIVE62_CUMULATIVE_PIN and
            plan["original61_original_batch"]==record61["batch"] and
            plan["original61_controller_invocations"]==1 and
            plan["original61_source_invocations"]==24 and
            plan["accepted_provider_invocations"]==0 and
            plan["unchanged_consumed_reentry_authorized"] is False,
            "Complete measured61 evidence authorizes only this separate exact62 continuation")
    items=plan["original61_targets"]
    require(isinstance(items,list) and len(items)==76,"Every original61 target retains an explicit disposition")
    for i,(prior,item) in enumerate(zip(archived61["subjects"],items)):
        require(item["native"]==61 and item["index"]==i and
                item["module"]==prior["module"] and item["original_source"]==prior["source"] and
                item["original_classification"]==rows61[i]["classification"] and
                item["original_status"]==rows61[i]["raw_status"] and
                item["source_invocations"]==(0 if i in unentered_indices else 1) and
                item["evidence"]==NATIVE61_RECORD_PIN and
                isinstance(item["reason"],str) and item["reason"].strip(),
                "All original61 statuses, source identities and invocation counts remain unchanged")
        if i in pass_indices:
            require(item["disposition"]=="ADOPTED_PROVIDER" and item["current_source"] is None and
                    item["revision_pin"] is None,"All twenty successful originals are restore-only")
        elif i in repair_indices:
            require(item["disposition"]=="MEASURED_REPAIR" and
                    item["current_source"]==m["subjects"][revision_positions[i]]["source"] and
                    item["revision_pin"]==NATIVE62_MEASURED_REPAIRS_PIN,
                    "Rejected source bytes stay consumed; only separately reviewed changed proof bytes can enter")
        else:
            require(item["disposition"]=="UNCHANGED_UNENTERED" and
                    item["current_source"]==prior["source"] and item["revision_pin"] is None and
                    item["original_uninvoked"]==files61["originals/source_"+str(i)+"/UNINVOKED.json"],
                    "Explicitly blocked originals preserve unchanged first-entry eligibility")
    require(plan["inherited_native61_continuation"]==NATIVE61_CONTINUATION_PIN and
            plan["inherited_original44_held_count"]==old_plan["inherited_original44_held_count"]==170 and
            plan["exclusive_routing"]==old_plan["exclusive_routing"] and
            plan["post61_targets"]==[ids[i] for i in new_positions] and
            plan["target_git_blobs"]==ids and
            plan["candidate_inventory"]==NATIVE62_CANDIDATE_INVENTORY_PIN and
            plan["measured_repairs"]==NATIVE62_MEASURED_REPAIRS_PIN and
            plan["current_source_dispositions"]==NATIVE62_SOURCE_STATUS_OVERLAY_PIN and
            plan["audit_count"]==facts["audit_count"] and plan["source_bytes"]==facts["source_bytes"] and
            plan["disposition_counts"]=={
                "ADOPTED_PROVIDER":20,"MEASURED_REPAIR":4,"UNCHANGED_UNENTERED":52,
                "POST61_NEW_MATH":facts["new_math_count"],"HELD":0} and
            plan["historical_input_custody"]==NATIVE50_HISTORICAL_INPUT_CUSTODY and
            plan["historical_control_inventory"]==NATIVE50_HISTORICAL_CUSTODY_PIN and
            plan["native50_input_custody"]==NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native51_input_custody"]==NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native52_input_custody"]==NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native53_input_custody"]==NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native54_input_custody"]==NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native55_input_custody"]==NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native56_input_custody"]==NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native57_input_custody"]==NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native58_input_custody"]==NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native60_input_custody"]==NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native61_input_custody"]==NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["native59_input_custody"]==NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            plan["source_review_authorities"]==authorities and plan["source_peers_closed"] is True and
            plan["separate_std_consumed_ids"]==old_plan["separate_std_consumed_ids"]==NATIVE59_STD_CONSUMED_IDS and
            plan["separate_std_provider_additions"]==0 and
            plan["separate_stock_consumed_ids"]==NATIVE60_STOCK_CONSUMED_IDS and
            plan["separate_stock_provider_additions"]==0 and
            plan["native61_consumed_count"]==756 and plan["global_consumed_count"]==756,
            "All inherited mathematical holds, exact prior controls and exclusive69 routing remain unchanged")
    (OUT/"NATIVE62_FROZEN_SUBJECTS.json").write_bytes(selection_raw)
    (OUT/"NATIVE62_CONTINUATION.json").write_bytes(plan_raw)
    (OUT/"NATIVE62_CANDIDATE_INVENTORY.json").write_bytes(inventory_raw)
    (OUT/"NATIVE62_SOURCE_REVISIONS_INVERSE.json").write_bytes(revision_raw)
    return plan["disposition_counts"]

