def current_main_execution_authority64(activation,root,observation):
    require(isinstance(NATIVE64_AUTHORITY_PIN,dict) and
            isinstance(NATIVE64_WORKFLOW_PIN,dict) and
            isinstance(NATIVE64_ARCHIVE_TRANSPORT_PIN,dict),
            "Current63 authority, reviewed workflow and archive transport are not frozen")
    authority_raw=get_blob(NATIVE64_AUTHORITY_PIN);authority=json.loads(authority_raw)
    require(authority["schema"]=="P196_NATIVE64_CURRENT_MAIN_AUTHORITY_V1" and
            authority["status"]=="ROOT_COORDINATED_FROZEN_CURRENT_MAIN_AUTHORITY" and
            authority["root_authorized_current_execution"] is True and
            authority["repository"]==REPO and
            authority["current_branch"]==CURRENT_NATIVE_BRANCH=="main" and
            authority["historical_branch"]==BRANCH and
            authority["source_branch_restoration"] is False and
            authority["archived_live_tree_restoration"] is False,
            "Explicit coordinated62 authority preserves main and the historical branch")
    require(authority["current_workflow"]==CURRENT_NATIVE_WORKFLOW==WORKFLOW and
            authority["current_workflow_id"]==CURRENT_NATIVE_WORKFLOW_ID==472486473 and
            authority["current_workflow_source"]==NATIVE64_WORKFLOW_PIN and
            authority["original44_workflow_source"]==CURRENT_NATIVE_WORKFLOW_PIN and
            authority["historical_workflow_source"]==HISTORICAL_NATIVE_WORKFLOW_PIN and
            authority["original44_authority"]==CURRENT_NATIVE_AUTHORITY_PIN and
            authority["expected_run_number"]==64 and authority["historical_run_count"]==63 and
            authority["current_activation_path"]=="research/checkpoints/494839-native311/ACTIVATE.json",
            "Separate current63 authority retains both historical workflow bindings")
    require(authority["original44_record"]==NATIVE44_PREENTRY_RECORD_PIN and
            authority["original44_controller"]==NATIVE44_ORIGINAL_CONTROLLER_PIN and
            authority["original44_manifest"]==NATIVE44_ORIGINAL_MANIFEST_PIN and
            authority["original44_head"]==NATIVE44_ORIGINAL_HEAD and
            authority["original44_evidence_commit"]==NATIVE44_EVIDENCE_COMMIT and
            authority["archiving_commit"]==NATIVE44_ARCHIVING_COMMIT and
            authority["archive_input_transport"]==NATIVE64_ARCHIVE_TRANSPORT_PIN and
            authority["unchanged_consumed_source_reentry_authorized"] is False and
            authority["original44_controller_invocations"]==0 and
            isinstance(authority["archiving_coordination"],dict),
            "Archived44 zero-entry evidence and separately coordinated input route")
    require(authority["original45_record"]==NATIVE45_PREENTRY_RECORD_PIN and
            authority["original45_controller"]==NATIVE45_ORIGINAL_CONTROLLER_PIN and
            authority["original45_manifest"]==NATIVE45_ORIGINAL_MANIFEST_PIN and
            authority["original45_authority"]==NATIVE45_AUTHORITY_PIN and
            authority["original45_workflow_source"]==NATIVE45_WORKFLOW_PIN and
            authority["original45_archive_transport"]==NATIVE45_ARCHIVE_TRANSPORT_PIN and
            authority["original45_head"]==NATIVE45_ORIGINAL_HEAD and
            authority["original45_evidence_commit"]==NATIVE45_EVIDENCE_COMMIT and
            authority["original45_controller_invocations"]==0,
            "Current63 authority binds the complete immutable skipped-controller45 provenance")
    require(authority["original46_record"]==NATIVE46_PREENTRY_RECORD_PIN and
            authority["original46_controller"]==NATIVE46_ORIGINAL_CONTROLLER_PIN and
            authority["original46_manifest"]==NATIVE46_ORIGINAL_MANIFEST_PIN and
            authority["original46_authority"]==NATIVE46_AUTHORITY_PIN and
            authority["original46_workflow_source"]==NATIVE46_WORKFLOW_PIN and
            authority["original46_archive_transport"]==NATIVE46_ARCHIVE_TRANSPORT_PIN and
            authority["original46_head"]==NATIVE46_ORIGINAL_HEAD and
            authority["original46_evidence_commit"]==NATIVE46_EVIDENCE_COMMIT and
            authority["original46_controller_invocations"]==0,
            "Current63 authority binds the exact failed-transport46 provenance")
    require(authority["original47_record"]==NATIVE47_PREENTRY_RECORD_PIN and
            authority["original47_index"]==NATIVE47_PREENTRY_INDEX_PIN and
            authority["original47_controller"]==NATIVE47_ORIGINAL_CONTROLLER_PIN and
            authority["original47_manifest"]==NATIVE47_ORIGINAL_MANIFEST_PIN and
            authority["original47_authority"]==NATIVE47_AUTHORITY_PIN and
            authority["original47_workflow_source"]==NATIVE47_WORKFLOW_PIN and
            authority["original47_archive_transport"]==NATIVE47_ARCHIVE_TRANSPORT_PIN and
            authority["original47_head"]==NATIVE47_ORIGINAL_HEAD and
            authority["original47_evidence_commit"]==NATIVE47_EVIDENCE_COMMIT and
            authority["original47_controller_invocations"]==1 and
            authority["original47_source_invocations"]==0 and
            authority["historical_input_custody"]==NATIVE50_HISTORICAL_INPUT_CUSTODY and
            authority["historical_control_inventory"]==NATIVE50_HISTORICAL_CUSTODY_PIN,
            "Current63 authority binds controller-preentry47 and exact historical-input availability")
    require(authority["original48_record"]==NATIVE48_RECORD_PIN and
            authority["original48_controller"]==NATIVE48_ORIGINAL_CONTROLLER_PIN and
            authority["original48_manifest"]==NATIVE48_ORIGINAL_MANIFEST_PIN and
            authority["original48_authority"]==NATIVE48_AUTHORITY_PIN and
            authority["original48_workflow_source"]==NATIVE48_WORKFLOW_PIN and
            authority["original48_archive_transport"]==NATIVE48_ARCHIVE_TRANSPORT_PIN and
            authority["original48_head"]==NATIVE48_ORIGINAL_HEAD and
            authority["original48_evidence_commit"]==NATIVE48_EVIDENCE_COMMIT and
            authority["original48_controller_invocations"]==1 and
            authority["original48_source_invocations"]==2 and
            json.loads(get_blob(NATIVE49_AUTHORITY_PIN))["accepted_provider_count"]==916 and
            json.loads(get_blob(NATIVE49_AUTHORITY_PIN))["cumulative_consumed_count"]==514,
            "Current63 authority binds complete measured48 outcomes and unchanged consumed-source exclusion")
    record49=json.loads(get_blob(NATIVE49_PREENTRY_RECORD_PIN))
    require(authority["original49_record"]==NATIVE49_PREENTRY_RECORD_PIN and
            authority["original49_index"]==NATIVE49_PREENTRY_INDEX_PIN and
            authority["original49_controller"]==NATIVE49_ORIGINAL_CONTROLLER_PIN and
            authority["original49_manifest"]==NATIVE49_ORIGINAL_MANIFEST_PIN and
            authority["original49_authority"]==NATIVE49_AUTHORITY_PIN and
            authority["original49_workflow_source"]==NATIVE49_WORKFLOW_PIN and
            authority["original49_archive_transport"]==NATIVE49_ARCHIVE_TRANSPORT_PIN and
            authority["original49_head"]==NATIVE49_ORIGINAL_HEAD and
            authority["original49_evidence_commit"]==NATIVE49_EVIDENCE_COMMIT and
            authority["original49_controller_invocations"]==1 and
            authority["original49_source_invocations"]==record49["source_invocations"]==0,
            "Current63 retains the exact historical zero-source49 evidence")
    record50=json.loads(get_blob(NATIVE50_RECORD_PIN))
    require(authority["original50_record"]==NATIVE50_RECORD_PIN and
            authority["original50_index"]==record50["file_index"] and
            authority["original50_controller"]==NATIVE50_ORIGINAL_CONTROLLER_PIN and
            authority["original50_manifest"]==NATIVE50_ORIGINAL_MANIFEST_PIN and
            authority["original50_activation"]==NATIVE50_ORIGINAL_ACTIVATION_PIN and
            authority["original50_authority"]==NATIVE50_AUTHORITY_PIN and
            authority["original50_workflow_source"]==NATIVE50_WORKFLOW_PIN and
            authority["original50_archive_transport"]==NATIVE50_ARCHIVE_TRANSPORT_PIN and
            authority["original50_head"]==NATIVE50_ORIGINAL_HEAD and
            authority["original50_evidence_commit"]==NATIVE50_EVIDENCE_COMMIT and
            authority["original50_controller_invocations"]==1 and
            authority["original50_source_invocations"]==record50["counts"]["consumed_count"]==2 and
            authority["original50_original_batch"]==record50["original_batch"] and
            authority["original50_adoption"]==record50["adoption"]==NATIVE51_ADOPTION_PIN and
            authority["native50_input_custody"]==NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current63 retains the exact historical50 adoption and immediate50 custody")
    record51=json.loads(get_blob(NATIVE51_RECORD_PIN))
    require(authority["original51_record"]==NATIVE51_RECORD_PIN and
            authority["original51_index"]==record51["file_index"] and
            authority["original51_controller"]==NATIVE51_ORIGINAL_CONTROLLER_PIN and
            authority["original51_manifest"]==NATIVE51_ORIGINAL_MANIFEST_PIN and
            authority["original51_activation"]==NATIVE51_ORIGINAL_ACTIVATION_PIN and
            authority["original51_authority"]==NATIVE51_AUTHORITY_PIN and
            authority["original51_workflow_source"]==NATIVE51_WORKFLOW_PIN and
            authority["original51_archive_transport"]==NATIVE51_ARCHIVE_TRANSPORT_PIN and
            authority["original51_head"]==NATIVE51_ORIGINAL_HEAD and
            authority["original51_evidence_commit"]==NATIVE51_EVIDENCE_COMMIT and
            authority["original51_controller_invocations"]==1 and
            authority["original51_source_invocations"]==record51["counts"]["consumed_count"]==8 and
            authority["original51_original_batch"]==record51["original_batch"] and
            authority["original51_adoption"]==record51["adoption"]==NATIVE52_ADOPTION_PIN and
            authority["native51_input_custody"]==NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current52 binds measured51 adoption, complete consumption and physical predecessor custody")
    record52=json.loads(get_blob(NATIVE52_RECORD_PIN))
    require(authority["original52_record"]==NATIVE52_RECORD_PIN and
            authority["original52_index"]==record52["file_index"] and
            authority["original52_controller"]==NATIVE52_ORIGINAL_CONTROLLER_PIN and
            authority["original52_manifest"]==NATIVE52_ORIGINAL_MANIFEST_PIN and
            authority["original52_activation"]==NATIVE52_ORIGINAL_ACTIVATION_PIN and
            authority["original52_authority"]==NATIVE52_AUTHORITY_PIN and
            authority["original52_workflow_source"]==NATIVE52_WORKFLOW_PIN and
            authority["original52_archive_transport"]==NATIVE52_ARCHIVE_TRANSPORT_PIN and
            authority["original52_head"]==NATIVE52_ORIGINAL_HEAD and
            authority["original52_evidence_commit"]==NATIVE52_EVIDENCE_COMMIT and
            authority["original52_controller_invocations"]==1 and
            authority["original52_source_invocations"]==record52["counts"]["consumed_count"]==11 and
            authority["original52_original_batch"]==record52["original_batch"] and
            authority["original52_adoption"]==record52["adoption"]==NATIVE53_ADOPTION_PIN and
            authority["native52_input_custody"]==NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current53 binds measured52 adoption, complete consumption and physical predecessor custody")
    record53=json.loads(get_blob(NATIVE53_RECORD_PIN))
    require(authority["original53_record"]==NATIVE53_RECORD_PIN and
            authority["original53_index"]==record53["file_index"] and
            authority["original53_controller"]==NATIVE53_ORIGINAL_CONTROLLER_PIN and
            authority["original53_manifest"]==NATIVE53_ORIGINAL_MANIFEST_PIN and
            authority["original53_activation"]==NATIVE53_ORIGINAL_ACTIVATION_PIN and
            authority["original53_authority"]==NATIVE53_AUTHORITY_PIN and
            authority["original53_workflow_source"]==NATIVE53_WORKFLOW_PIN and
            authority["original53_archive_transport"]==NATIVE53_ARCHIVE_TRANSPORT_PIN and
            authority["original53_head"]==NATIVE53_ORIGINAL_HEAD and
            authority["original53_evidence_commit"]==NATIVE53_EVIDENCE_COMMIT and
            authority["original53_controller_invocations"]==1 and
            authority["original53_source_invocations"]==record53["counts"]["consumed_count"]==7 and
            authority["original53_original_batch"]==record53["original_batch"] and
            authority["original53_adoption"]==record53["adoption"]==NATIVE54_ADOPTION_PIN and
            authority["native53_input_custody"]==NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current63 binds measured53 adoption, complete consumption and physical predecessor custody")
    record54=json.loads(get_blob(NATIVE54_RECORD_PIN))
    require(authority["original54_record"]==NATIVE54_RECORD_PIN and
            authority["original54_index"]==record54["file_index"] and
            authority["original54_controller"]==NATIVE54_ORIGINAL_CONTROLLER_PIN and
            authority["original54_manifest"]==NATIVE54_ORIGINAL_MANIFEST_PIN and
            authority["original54_activation"]==NATIVE54_ORIGINAL_ACTIVATION_PIN and
            authority["original54_authority"]==NATIVE54_AUTHORITY_PIN and
            authority["original54_workflow_source"]==NATIVE54_WORKFLOW_PIN and
            authority["original54_archive_transport"]==NATIVE54_ARCHIVE_TRANSPORT_PIN and
            authority["original54_head"]==NATIVE54_ORIGINAL_HEAD and
            authority["original54_evidence_commit"]==NATIVE54_EVIDENCE_COMMIT and
            authority["original54_controller_invocations"]==1 and
            authority["original54_source_invocations"]==record54["counts"]["consumed_count"]==14 and
            authority["original54_original_batch"]==record54["original_batch"] and
            authority["original54_adoption"]==record54["adoption"]==NATIVE55_ADOPTION_PIN and
            authority["native54_input_custody"]==NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current63 binds measured54 adoption, complete consumption and physical predecessor custody")
    record55=json.loads(get_blob(NATIVE55_RECORD_PIN))
    require(authority["original55_record"]==NATIVE55_RECORD_PIN and
            authority["original55_index"]==record55["file_index"] and
            authority["original55_controller"]==NATIVE55_ORIGINAL_CONTROLLER_PIN and
            authority["original55_manifest"]==NATIVE55_ORIGINAL_MANIFEST_PIN and
            authority["original55_activation"]==NATIVE55_ORIGINAL_ACTIVATION_PIN and
            authority["original55_authority"]==NATIVE55_AUTHORITY_PIN and
            authority["original55_workflow_source"]==NATIVE55_WORKFLOW_PIN and
            authority["original55_archive_transport"]==NATIVE55_ARCHIVE_TRANSPORT_PIN and
            authority["original55_head"]==NATIVE55_ORIGINAL_HEAD and
            authority["original55_evidence_commit"]==NATIVE55_EVIDENCE_COMMIT and
            authority["original55_controller_invocations"]==1 and
            authority["original55_source_invocations"]==record55["counts"]["consumed_count"]==26 and
            authority["original55_original_batch"]==record55["original_batch"] and
            authority["original55_adoption"]==record55["adoption"]==NATIVE56_ADOPTION_PIN and
            authority["native55_input_custody"]==NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current56 binds measured55 adoption, complete consumption and physical predecessor custody")
    record56=json.loads(get_blob(NATIVE56_RECORD_PIN))
    require(authority["original56_record"]==NATIVE56_RECORD_PIN and
            authority["original56_index"]==record56["file_index"] and
            authority["original56_controller"]==NATIVE56_ORIGINAL_CONTROLLER_PIN and
            authority["original56_manifest"]==NATIVE56_ORIGINAL_MANIFEST_PIN and
            authority["original56_activation"]==NATIVE56_ORIGINAL_ACTIVATION_PIN and
            authority["original56_authority"]==NATIVE56_AUTHORITY_PIN and
            authority["original56_workflow_source"]==NATIVE56_WORKFLOW_PIN and
            authority["original56_archive_transport"]==NATIVE56_ARCHIVE_TRANSPORT_PIN and
            authority["original56_head"]==NATIVE56_ORIGINAL_HEAD and
            authority["original56_evidence_commit"]==NATIVE56_EVIDENCE_COMMIT and
            authority["original56_controller_invocations"]==1 and
            authority["original56_source_invocations"]==record56["counts"]["consumed_count"]==39 and
            authority["original56_original_batch"]==record56["original_batch"] and
            authority["original56_adoption"]==record56["adoption"]==NATIVE57_ADOPTION_PIN and
            authority["native56_input_custody"]==NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current57 binds measured56 adoption, complete consumption and physical predecessor custody")
    record57=json.loads(get_blob(NATIVE57_RECORD_PIN))
    require(authority["original57_record"]==NATIVE57_RECORD_PIN and
            authority["original57_index"]==record57["file_index"] and
            authority["original57_controller"]==NATIVE57_ORIGINAL_CONTROLLER_PIN and
            authority["original57_manifest"]==NATIVE57_ORIGINAL_MANIFEST_PIN and
            authority["original57_activation"]==NATIVE57_ORIGINAL_ACTIVATION_PIN and
            authority["original57_authority"]==NATIVE57_AUTHORITY_PIN and
            authority["original57_workflow_source"]==NATIVE57_WORKFLOW_PIN and
            authority["original57_archive_transport"]==NATIVE57_ARCHIVE_TRANSPORT_PIN and
            authority["original57_head"]==NATIVE57_ORIGINAL_HEAD and
            authority["original57_evidence_commit"]==NATIVE57_EVIDENCE_COMMIT and
            authority["original57_controller_invocations"]==1 and
            authority["original57_source_invocations"]==record57["counts"]["consumed"]==34 and
            authority["original57_original_batch"]==record57["original_batch"] and
            authority["original57_adoption"]==record57["adoption"]==NATIVE58_ADOPTION_PIN and
            authority["native57_input_custody"]==NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current63 binds measured57 adoption, complete consumption and physical predecessor custody")
    record58=json.loads(get_blob(NATIVE58_RECORD_PIN))
    require(authority["original58_record"]==NATIVE58_RECORD_PIN and
            authority["original58_index"]==record58["inputs"]["file_index"]==NATIVE58_FILE_INDEX_PIN and
            authority["original58_controller"]==NATIVE58_ORIGINAL_CONTROLLER_PIN and
            authority["original58_manifest"]==NATIVE58_ORIGINAL_MANIFEST_PIN and
            authority["original58_activation"]==NATIVE58_ORIGINAL_ACTIVATION_PIN and
            authority["original58_authority"]==NATIVE58_AUTHORITY_PIN and
            authority["original58_workflow_source"]==NATIVE58_WORKFLOW_PIN and
            authority["original58_archive_transport"]==NATIVE58_ARCHIVE_TRANSPORT_PIN and
            authority["original58_head"]==NATIVE58_ORIGINAL_HEAD and
            authority["original58_evidence_commit"]==NATIVE58_EVIDENCE_COMMIT and
            authority["original58_controller_invocations"]==1 and
            authority["original58_source_invocations"]==record58["counts"]["consumed"]==26 and
            authority["original58_original_batch"]==record58["batch"] and
            authority["original58_adoption"]==NATIVE59_ADOPTION_PIN and
            authority["native58_input_custody"]==NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current63 preserves measured58 adoption and its exact historical input custody")
    require(authority["native58_terminal_consumption"]==NATIVE58_TERMINAL_CUMULATIVE_PIN and
            authority["separate_std_consumption"]=={
                "std1":NATIVE59_STD1_RECORD_PIN,"std2":NATIVE59_STD2_RECORD_PIN,
                "source_ids":NATIVE59_STD_CONSUMED_IDS,"snapshot":NATIVE59_STD_SNAPSHOT_PIN,
                "project_providers_added":0},
            "Native58 retains681 terminal identities; two separate Std originals extend only the global barrier")
    record59=json.loads(get_blob(NATIVE59_RECORD_PIN))
    require(authority["original59_record"]==NATIVE59_RECORD_PIN and
            authority["original59_index"]==record59["file_index"]==NATIVE59_FILE_INDEX_PIN and
            authority["original59_controller"]==NATIVE59_ORIGINAL_CONTROLLER_PIN and
            authority["original59_manifest"]==NATIVE59_ORIGINAL_MANIFEST_PIN and
            authority["original59_activation"]==NATIVE59_ORIGINAL_ACTIVATION_PIN and
            authority["original59_authority"]==NATIVE59_AUTHORITY_PIN and
            authority["original59_workflow_source"]==NATIVE59_WORKFLOW_PIN and
            authority["original59_archive_transport"]==NATIVE59_ARCHIVE_TRANSPORT_PIN and
            authority["original59_head"]==NATIVE59_ORIGINAL_HEAD and
            authority["original59_evidence_commit"]==NATIVE59_EVIDENCE_COMMIT and
            authority["original59_controller_invocations"]==1 and
            authority["original59_source_invocations"]==record59["counts"]["consumed"]==25 and
            authority["original59_original_batch"]==record59["batch"] and
            authority["original59_adoption"]==NATIVE60_ADOPTION_PIN and
            authority["accepted_provider_count"]==NATIVE64_PROVIDER_COUNT==1073 and
            authority["cumulative_consumed_count"]==NATIVE64_CONSUMED_COUNT==756 and
            authority["accepted_registry"]==NATIVE64_REGISTRY_PIN and
            authority["cumulative_consumption"]==NATIVE64_CUMULATIVE_PIN and
            authority["native59_input_custody"]==NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current63 retains measured59 adoption and binds current1073/global756 without provider replay")
    require(authority["native59_terminal_consumption"]==NATIVE59_TERMINAL_CUMULATIVE_PIN and
            authority["separate_stock_consumption"]=={
                "stock3":NATIVE60_STOCK3_RECORD_PIN,"stock4":NATIVE60_STOCK4_RECORD_PIN,
                "source_ids":NATIVE60_STOCK_CONSUMED_IDS,"snapshot":NATIVE60_STOCK_SNAPSHOT_PIN,
                "project_providers_added":0},
            "Native59 retains708 terminal identities; separate Stock3/Stock4 extend only the global barrier")
    record60=json.loads(get_blob(NATIVE60_RECORD_PIN))
    require(authority["original60_record"]==NATIVE60_RECORD_PIN and
            authority["original60_index"]==record60["file_index"]==NATIVE60_FILE_INDEX_PIN and
            authority["original60_controller"]==NATIVE60_ORIGINAL_CONTROLLER_PIN and
            authority["original60_manifest"]==NATIVE60_ORIGINAL_MANIFEST_PIN and
            authority["original60_activation"]==NATIVE60_ORIGINAL_ACTIVATION_PIN and
            authority["original60_authority"]==NATIVE60_AUTHORITY_PIN and
            authority["original60_workflow_source"]==NATIVE60_WORKFLOW_PIN and
            authority["original60_archive_transport"]==NATIVE60_ARCHIVE_TRANSPORT_PIN and
            authority["original60_head"]==NATIVE60_ORIGINAL_HEAD and
            authority["original60_evidence_commit"]==NATIVE60_EVIDENCE_COMMIT and
            authority["original60_controller_invocations"]==1 and
            authority["original60_source_invocations"]==record60["counts"]["consumed"]==22 and
            authority["original60_original_batch"]==record60["batch"] and
            authority["original60_adoption"]==NATIVE61_ADOPTION_PIN and
            authority["native60_input_custody"]==NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current61 retains all72 Original60 dispositions and15 exact object adoptions")
    record61=json.loads(get_blob(NATIVE61_RECORD_PIN))
    require(authority["original61_record"]==NATIVE61_RECORD_PIN and
            authority["original61_index"]==record61["file_index"]==NATIVE61_FILE_INDEX_PIN and
            authority["original61_controller"]==NATIVE61_ORIGINAL_CONTROLLER_PIN and
            authority["original61_manifest"]==NATIVE61_ORIGINAL_MANIFEST_PIN and
            authority["original61_activation"]==NATIVE61_ORIGINAL_ACTIVATION_PIN and
            authority["original61_authority"]==NATIVE61_AUTHORITY_PIN and
            authority["original61_workflow_source"]==NATIVE61_WORKFLOW_PIN and
            authority["original61_archive_transport"]==NATIVE61_ARCHIVE_TRANSPORT_PIN and
            authority["original61_head"]==NATIVE61_ORIGINAL_HEAD and
            authority["original61_evidence_commit"]==NATIVE61_EVIDENCE_COMMIT and
            authority["original61_controller_invocations"]==1 and
            authority["original61_source_invocations"]==record61["counts"]["consumed"]==24 and
            authority["original61_original_batch"]==record61["batch"] and
            authority["original61_adoption"]==NATIVE62_ADOPTION_PIN and
            authority["native61_input_custody"]==NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current63 retains all76 Original61 dispositions and20 exact object adoptions")
    require(authority["original62_record"]==NATIVE62_PREENTRY_RECORD_PIN and
            authority["original62_index"]==NATIVE62_PREENTRY_INDEX_PIN and
            authority["original62_controller"]==NATIVE62_ORIGINAL_CONTROLLER_PIN and
            authority["original62_manifest"]==NATIVE62_ORIGINAL_MANIFEST_PIN and
            authority["original62_activation"]==NATIVE62_ORIGINAL_ACTIVATION_PIN and
            authority["original62_authority"]==NATIVE62_AUTHORITY_PIN and
            authority["original62_workflow_source"]==NATIVE62_WORKFLOW_PIN and
            authority["original62_archive_transport"]==NATIVE62_ARCHIVE_TRANSPORT_PIN and
            authority["original62_head"]==NATIVE62_ORIGINAL_HEAD and
            authority["original62_evidence_commit"]==NATIVE62_EVIDENCE_COMMIT and
            authority["original62_controller_invocations"]==1 and
            authority["original62_source_invocations"]==0 and
            authority["original62_original_batch"] is None and
            authority["native62_input_custody"]==NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            authority["native61_canonical_adoption_commit"]==NATIVE61_CANONICAL_ADOPTION_COMMIT and
            authority["preentry_role_correction"]==NATIVE63_PREENTRY_ROLE_CORRECTION_PIN,
            "Original62 is an exact zero-consumption predecessor, not a source or provider replay")
    require(authority["original63_record"]==NATIVE63_PREENTRY_RECORD_PIN and
            authority["original63_index"]==NATIVE63_PREENTRY_INDEX_PIN and
            authority["original63_controller"]==NATIVE63_ORIGINAL_CONTROLLER_PIN and
            authority["original63_manifest"]==NATIVE63_ORIGINAL_MANIFEST_PIN and
            authority["original63_activation"]==NATIVE63_ORIGINAL_ACTIVATION_PIN and
            authority["original63_authority"]==NATIVE63_AUTHORITY_PIN and
            authority["original63_workflow_source"]==NATIVE63_WORKFLOW_PIN and
            authority["original63_archive_transport"]==NATIVE63_ARCHIVE_TRANSPORT_PIN and
            authority["original63_head"]==NATIVE63_ORIGINAL_HEAD and
            authority["original63_evidence_commit"]==NATIVE63_EVIDENCE_COMMIT and
            authority["original63_recovery_publication_commit"]==NATIVE63_RECOVERY_PUBLICATION_COMMIT and
            authority["original63_controller_invocations"]==1 and
            authority["original63_source_invocations"]==0 and authority["original63_original_batch"] is None and
            authority["native63_input_custody"]==NATIVE64_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            authority["optional_overlay_helper"]==NATIVE64_OPTIONAL_OVERLAY_HELPER_PIN and
            authority["optional_overlay_helper_peer"]==NATIVE64_OPTIONAL_OVERLAY_PEER_PIN and
            authority["terminal63_helper"]==NATIVE64_PREENTRY_HELPER_PIN and
            authority["terminal63_helper_peer"]==NATIVE64_PREENTRY_HELPER_PEER_PIN and
            authority["source_selection"]==NATIVE64_SELECTION_PIN and
            authority["source_selection_review"]==NATIVE64_SOURCE_SELECTION_REVIEW_PIN and
            authority["selected_count"]==73 and authority["ordered_audit_count"]==559,
            "Current64 binds the exact zero-entry63 failure, reviewed successor helpers and approved73 cohort")
    coordination_raw=get_blob(authority["archiving_coordination"])
    coordination=json.loads(coordination_raw)
    require(coordination["schema"]=="P196_ROOT_ARCHIVE_INPUT_COORDINATION_V1" and
            coordination["status"]=="ROOT_COORDINATED_ROUTE_AUTHORIZED" and
            coordination["repository"]==REPO and
            coordination["archiving_commit"]==NATIVE44_ARCHIVING_COMMIT and
            coordination["archive_snapshot"]==NATIVE44_ORIGINAL_STAGE and
            coordination["live_tree_restoration"] is False and
            coordination["source_branch_restoration"] is False and
            coordination["native_owner"]=="/root" and
            isinstance(coordination["coordination_evidence"],list) and
            len(coordination["coordination_evidence"])>0,
            "A new explicit coordination record is required; archive status is not authorization")
    for pin in coordination["coordination_evidence"]: get_blob(pin)
    require(activation["current_execution_authority"]==NATIVE64_AUTHORITY_PIN and
            observation["current_execution_authority"]==NATIVE64_AUTHORITY_PIN and
            observation["current_branch"]==CURRENT_NATIVE_BRANCH and
            observation["historical_branch"]==BRANCH,
            "Current activation and snapshot bind the same explicit62 authority")
    require(os.environ.get("GITHUB_REF")=="refs/heads/"+CURRENT_NATIVE_BRANCH and
            os.environ.get("GITHUB_REF_NAME")==CURRENT_NATIVE_BRANCH and
            os.environ.get("GITHUB_WORKFLOW")=="P196 494839 reviewed native originals" and
            os.environ.get("GITHUB_WORKFLOW_REF")==
                REPO+"/.github/workflows/"+CURRENT_NATIVE_WORKFLOW+"@refs/heads/"+CURRENT_NATIVE_BRANCH and
            os.environ.get("GITHUB_WORKFLOW_SHA")==os.environ["GITHUB_SHA"],
            "Actual same-workflow current-main push identity")
    transport_raw=get_blob(NATIVE64_ARCHIVE_TRANSPORT_PIN);transport=json.loads(transport_raw)
    require(transport["schema"]=="P196_NATIVE64_PINNED_ARCHIVE_OBJECT_TRANSPORT_V1" and
            transport["status"]=="ROOT_FROZEN_COORDINATED_PREENTRY_TRANSPORT" and
            transport["repository"]==REPO and
            transport["archive_commit"]==NATIVE44_ORIGINAL_STAGE and
            transport["archive_tree"]==NATIVE44_ARCHIVED_STAGE_TREE and
            transport["archive_tag"]==NATIVE44_ARCHIVE_TAG and
            transport["archive_tag_receipt"]==NATIVE44_ARCHIVE_TAG_RECEIPT and
            transport["script_path"]=="research/checkpoints/494839-native64/prepare_archive_objects.py" and
            transport["controller_lazy_fetch"] is False and
            transport["worktree_replacement"] is False and transport["ref_updates"] is False and
            transport["compiler_invocations"]==0 and transport["provider_invocations"]==0,
            "One separately reviewed archive-object transfer, never an archived checkout")
    old_transport=json.loads(get_blob(NATIVE63_ARCHIVE_TRANSPORT_PIN))
    require(transport["original63_transport"]==NATIVE63_ARCHIVE_TRANSPORT_PIN and
            transport["original63_script"]==old_transport["script"] and
            transport["limits_unchanged"]==old_transport["limits_unchanged"],
            "Current63 transport preserves exact frozen61 archive transfer logic")
    expected_script=get_blob(old_transport["script"]).decode("utf-8")
    changes=[["os.environ.get(\"GITHUB_RUN_NUMBER\") == \"63\"","os.environ.get(\"GITHUB_RUN_NUMBER\") == \"64\""],["research/checkpoints/494839-native63/prepare_archive_objects.py","research/checkpoints/494839-native64/prepare_archive_objects.py"],["ROOT_ACTIVATE_NATIVE63_TERMINAL_CONTINUATION","ROOT_ACTIVATE_NATIVE64_TERMINAL_CONTINUATION"],["activation[\"previous_original_run\"] == 52884448418","activation[\"previous_original_run\"] == 52891594902"],["activation[\"previous_original_job\"] == 163720923100","activation[\"previous_original_job\"] == 163744663204"],["Only the separately coordinated63 activation may hydrate archive objects","Only the separately coordinated64 activation may hydrate archive objects"],["P196_NATIVE63_CURRENT_MAIN_AUTHORITY_V1","P196_NATIVE64_CURRENT_MAIN_AUTHORITY_V1"],["P196_NATIVE63_PINNED_ARCHIVE_OBJECT_TRANSPORT_V1","P196_NATIVE64_PINNED_ARCHIVE_OBJECT_TRANSPORT_V1"],["P196_NATIVE63_ARCHIVE_OBJECT_TRANSPORT_RECEIPT_V1","P196_NATIVE64_ARCHIVE_OBJECT_TRANSPORT_RECEIPT_V1"],["p196-native63-archive-transport.json","p196-native64-archive-transport.json"],["P196_NATIVE63_ARCHIVE_OBJECT_TRANSPORT_FAILURE_V1","P196_NATIVE64_ARCHIVE_OBJECT_TRANSPORT_FAILURE_V1"]]
    for before,after in changes:
        require(expected_script.count(before)==1,"Unique exact61 transport successor site")
        expected_script=expected_script.replace(before,after,1)
    require(get_blob(transport["script"]).decode("utf-8")==expected_script and
            activation["previous_original_run"]==NATIVE63_ORIGINAL_RUN and
            activation["previous_original_job"]==NATIVE63_ORIGINAL_JOB,
            "Transport and checker bind the same actual61 immediate predecessor")
    tag=json.loads(get_blob(NATIVE44_ARCHIVE_TAG_RECEIPT))
    activation_tag=json.loads(get_blob(NATIVE44_ACTIVATION_TAG_RECEIPT))
    require(tag["ref"]=="refs/tags/"+NATIVE44_ARCHIVE_TAG and
            tag["object"]["type"]=="commit" and tag["object"]["sha"]==NATIVE44_ORIGINAL_STAGE and
            activation_tag["object"]["type"]=="commit" and
            activation_tag["object"]["sha"]==NATIVE44_ORIGINAL_HEAD,
            "Exact frozen archive-ref observations")
    old_workflow=get_blob(CURRENT_NATIVE_WORKFLOW_PIN)
    marker=b"      - name: Restore exact providers and verify selected new sources\n"
    insertion="      - name: Hydrate pinned CP434 Git objects without checkout\n        env:\n          GITHUB_TOKEN: ${{ github.token }}\n        run: python3 research/checkpoints/494839-native64/prepare_archive_objects.py\n".encode()
    require(old_workflow.count(marker)==1 and
            transport["workflow_insertion"]==insertion.decode() and
            get_blob(NATIVE64_WORKFLOW_PIN)==old_workflow.replace(marker,insertion+marker,1),
            "Only the pinned preentry transfer step changes; permissions and65min job remain exact")
    check((root/".github"/"workflows"/CURRENT_NATIVE_WORKFLOW).read_bytes(),
          NATIVE64_WORKFLOW_PIN,"Current63 workflow source")
    check((root/transport["script_path"]).read_bytes(),transport["script"],
          "Exact separately reviewed archive hydration script")
    archive_header=local_commit_header45(NATIVE44_ORIGINAL_STAGE,root)
    require(archive_header[0]=="tree "+NATIVE44_ARCHIVED_STAGE_TREE,
            "Exact archived stage commit and tree are locally available")
    require(git("diff","--name-only")=="" and git("diff","--cached","--name-only")=="",
            "Preentry hydration does not replace tracked current-main files")
    receipt_path=Path(os.environ["RUNNER_TEMP"])/"p196-native64-archive-transport.json"
    receipt_raw=receipt_path.read_bytes();receipt=json.loads(receipt_raw)
    require(receipt["schema"]=="P196_NATIVE64_ARCHIVE_OBJECT_TRANSPORT_RECEIPT_V1" and
            receipt["status"]=="EXACT_ARCHIVE_OBJECTS_AVAILABLE_WITHOUT_CHECKOUT" and
            receipt["repository"]==REPO and
            receipt["archive_commit"]==NATIVE44_ORIGINAL_STAGE and
            receipt["archive_tree"]==NATIVE44_ARCHIVED_STAGE_TREE and
            receipt["head_before"]==receipt["head_after"]==os.environ["GITHUB_SHA"] and
            receipt["worktree_unchanged"] is True and receipt["refs_unchanged"] is True and
            receipt["controller_invocations"]==0 and receipt["compiler_invocations"]==0 and
            receipt["provider_invocations"]==0,
            "Original preentry transfer receipt preserves the exact active checkout")
    (OUT/"CURRENT_NATIVE64_EXECUTION_AUTHORITY.json").write_bytes(authority_raw)
    (OUT/"ARCHIVE_INPUT_COORDINATION.json").write_bytes(coordination_raw)
    (OUT/"ARCHIVE_INPUT_TRANSPORT.json").write_bytes(transport_raw)
    (OUT/"ARCHIVE_INPUT_TRANSPORT_RECEIPT.json").write_bytes(receipt_raw)
    return authority

