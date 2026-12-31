def offline_history_observation64(raw,activation,root):
    observation_raw=get_blob(activation["offline_history_pin"])
    observation=json.loads(observation_raw)
    old_raw=get_blob(NATIVE63_ORIGINAL_OBSERVATION_PIN);old=json.loads(old_raw)
    require(observation["schema"]=="P196_ROOT_OFFLINE_HISTORY_OBSERVATION_V1" and
            observation["status"]=="ROOT_AUTHENTICATED_IMMUTABLE_SNAPSHOT_NOT_LIVE" and
            observation["root_authorized_control_observation"] is True and
            observation["repository"]==REPO and
            observation["branch"]==CURRENT_NATIVE_BRANCH and
            observation["workflow"]==CURRENT_NATIVE_WORKFLOW and
            observation["historical_branch"]==BRANCH and observation["historical_workflow"]==WORKFLOW,
            "Explicit current63 snapshot and unchanged historical lane")
    require(observation["manifest_sha256"]==sha(raw) and
            observation["target_git_blobs"]==NATIVE64_TARGETS and
            observation["workflow_source"]==NATIVE64_WORKFLOW_PIN and
            observation["historical_workflow_source"]==HISTORICAL_NATIVE_WORKFLOW_PIN and
            observation["archived_native44_observation"]==NATIVE44_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native44_authority"]==CURRENT_NATIVE_AUTHORITY_PIN,
            "Exact separately frozen63 bytes and archived44 observation")
    check(Path(__file__).read_bytes(),observation["controller"],"Exact frozen63 controller")
    require(observation["live_history_claimed"] is False and
            observation["history_api_retry_performed"] is False and
            type(observation["api_retry_performed"]) is bool and
            type(observation["ancestry_metadata_retry_performed"]) is bool and
            observation["api_retry_performed"]==
                (observation["history_api_retry_performed"] or observation["ancestry_metadata_retry_performed"]) and
            observation["historical_run_ids"]==old["historical_run_ids"]+[NATIVE63_ORIGINAL_RUN] and
            len(observation["historical_run_ids"])==63 and
            len(set(observation["historical_run_ids"]))==63 and
            old["expected_next_run_number"]==63 and observation["expected_next_run_number"]==64 and
            int(os.environ["GITHUB_RUN_NUMBER"])==64 and
            int(os.environ["GITHUB_RUN_ID"]) not in observation["historical_run_ids"],
            "Immutable63-run history and a fresh once-only64 invocation")
    require(observation["history_collection_attempted"] is False and
            observation["history_collection_attempt_count"]==0 and
            observation["history_collection_succeeded"] is False and
            observation["history_collection_retry_count"]==0 and
            observation["history_collection_failure"] is None and
            observation["history_commit_confirmation"]==NATIVE64_HISTORY_COMMIT_CONFIRMATION_PIN,
            "No new workflow collection request or retry; historical54 failure remains in the archived observation")
    confirmation=json.loads(get_blob(observation["history_commit_confirmation"]))
    require(confirmation["schema"]=="P196_NATIVE64_COMMIT_FILTERED_ORIGINAL63_TERMINAL_CONFIRMATION_V1" and
            confirmation["repository"]==REPO and confirmation["commit"]==NATIVE63_ORIGINAL_HEAD and
            confirmation["event"]=="push" and confirmation["tool"]=="github.fetch_commit_workflow_runs",
            "One separately authenticated commit-filtered confirmation has its exact request scope")
    confirmed=[item for item in confirmation["response"]["workflow_runs"] if item["id"]==NATIVE63_ORIGINAL_RUN]
    require(len(confirmed)==1 and confirmed[0]["workflow_id"]==CURRENT_NATIVE_WORKFLOW_ID and
            confirmed[0]["run_number"]==63 and confirmed[0]["status"]=="completed" and
            confirmed[0]["conclusion"]=="failure",
            "The allowed commit-filtered response confirms the immediate terminal original, not live collection completeness")
    history=json.loads(get_blob(observation["authenticated_history_snapshot"]))
    require(history["total_count"]==63 and len(history["workflow_runs"])==63 and
            {run["id"] for run in history["workflow_runs"]}==set(observation["historical_run_ids"]) and
            all(run["workflow_id"]==CURRENT_NATIVE_WORKFLOW_ID and run["run_attempt"]==1 and
                run["status"]=="completed" for run in history["workflow_runs"]),
            "Exact authenticated terminal history snapshot; no live-equivalence claim")
    record49=json.loads(get_blob(NATIVE49_PREENTRY_RECORD_PIN))
    record50=json.loads(get_blob(NATIVE50_RECORD_PIN))
    record51=json.loads(get_blob(NATIVE51_RECORD_PIN))
    record52=json.loads(get_blob(NATIVE52_RECORD_PIN))
    record53=json.loads(get_blob(NATIVE53_RECORD_PIN))
    record54=json.loads(get_blob(NATIVE54_RECORD_PIN))
    record55=json.loads(get_blob(NATIVE55_RECORD_PIN))
    record56=json.loads(get_blob(NATIVE56_RECORD_PIN))
    record57=json.loads(get_blob(NATIVE57_RECORD_PIN))
    record58=json.loads(get_blob(NATIVE58_RECORD_PIN))
    record59=json.loads(get_blob(NATIVE59_RECORD_PIN))
    old_history=json.loads(get_blob(old["authenticated_history_snapshot"]))
    original63_run=json.loads(get_blob(NATIVE63_ORIGINAL_RUN_METADATA_PIN))
    require(history["workflow_runs"]==old_history["workflow_runs"]+[original63_run],
            "All62 prior authenticated run rows are retained exactly; only original63 is appended")
    latest=[run for run in history["workflow_runs"] if run["id"]==NATIVE63_ORIGINAL_RUN]
    require(len(latest)==1 and latest[0]["run_number"]==63 and
            latest[0]["head_sha"]==NATIVE63_ORIGINAL_HEAD and
            latest[0]["conclusion"]=="failure" and latest[0]["head_branch"]=="main",
            "Immediate predecessor is the exact completed preentry63 original")
    require(observation["concurrency_group"]=="p196-494839-native311-originals" and
            observation["cancel_in_progress"] is False and
            activation["previous_original_run"]==NATIVE63_ORIGINAL_RUN and
            activation["previous_original_job"]==NATIVE63_ORIGINAL_JOB,
            "Preserved serialized native lane and immediate original predecessor")
    record43=json.loads(get_blob(NATIVE43_RECORD_PIN))
    record48=json.loads(get_blob(NATIVE48_RECORD_PIN))
    require(observation["native44_preentry_record"]==NATIVE44_PREENTRY_RECORD_PIN and
            observation["native44_evidence_commit"]==NATIVE44_EVIDENCE_COMMIT and
            observation["native43_record"]==NATIVE43_RECORD_PIN and
            observation["accepted_registry"]==NATIVE64_REGISTRY_PIN and
            observation["cumulative_consumption"]==NATIVE64_CUMULATIVE_PIN and
            observation["selection_pin"]==NATIVE64_SELECTION_PIN and
            observation["continuation_pin"]==NATIVE64_CONTINUATION_PIN and
            observation["archive_input_transport"]==NATIVE64_ARCHIVE_TRANSPORT_PIN,
            "Current63 binds the adopted1073-provider/global756-consumed baseline")
    require(observation["archived_native45_observation"]==NATIVE45_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native45_authority"]==NATIVE45_AUTHORITY_PIN and
            observation["native45_preentry_record"]==NATIVE45_PREENTRY_RECORD_PIN and
            observation["native45_evidence_commit"]==NATIVE45_EVIDENCE_COMMIT and
            observation["native45_source_invocations"]==0,
            "Current56 snapshot appends exact original45 zero-entry evidence without rewriting44")
    require(observation["archived_native46_observation"]==NATIVE46_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native46_authority"]==NATIVE46_AUTHORITY_PIN and
            observation["native46_preentry_record"]==NATIVE46_PREENTRY_RECORD_PIN and
            observation["native46_evidence_commit"]==NATIVE46_EVIDENCE_COMMIT and
            observation["native46_source_invocations"]==0,
            "Current56 snapshot appends original46 transport failure with no controller or source outcome")
    require(observation["archived_native47_observation"]==NATIVE47_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native47_authority"]==NATIVE47_AUTHORITY_PIN and
            observation["native47_preentry_record"]==NATIVE47_PREENTRY_RECORD_PIN and
            observation["native47_preentry_index"]==NATIVE47_PREENTRY_INDEX_PIN and
            observation["native47_evidence_commit"]==NATIVE47_EVIDENCE_COMMIT and
            observation["native47_controller_invocations"]==1 and
            observation["native47_source_invocations"]==0 and
            observation["historical_input_custody"]==NATIVE50_HISTORICAL_INPUT_CUSTODY and
            observation["historical_control_inventory"]==NATIVE50_HISTORICAL_CUSTODY_PIN,
            "Current56 snapshot preserves invoked47 controller failure and unchanged source/provider status")
    require(observation["archived_native48_observation"]==NATIVE48_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native48_authority"]==NATIVE48_AUTHORITY_PIN and
            observation["native48_record"]==NATIVE48_RECORD_PIN and
            observation["native48_evidence_commit"]==NATIVE48_EVIDENCE_COMMIT and
            observation["native48_controller_invocations"]==1 and
            observation["native48_source_invocations"]==2 and
            observation["native48_original_batch"]==record48["original_batch"] and
            observation["native48_adoption"]==record48["adoption"],
            "Current56 preserves exact complete48 receipts and adopts only the successful original PURE object")
    require(observation["archived_native49_observation"]==NATIVE49_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native49_authority"]==NATIVE49_AUTHORITY_PIN and
            observation["native49_preentry_record"]==NATIVE49_PREENTRY_RECORD_PIN and
            observation["native49_preentry_index"]==NATIVE49_PREENTRY_INDEX_PIN and
            observation["native49_evidence_commit"]==NATIVE49_EVIDENCE_COMMIT and
            observation["native49_controller_invocations"]==1 and
            observation["native49_source_invocations"]==record49["source_invocations"]==0 and
            observation["native49_original_batch"]==record49["original_batch"] is None,
            "Current56 preserves exact49 controller-preentry failure without source outcomes or adoption")
    require(observation["archived_native50_observation"]==NATIVE50_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native50_authority"]==NATIVE50_AUTHORITY_PIN and
            observation["native50_record"]==NATIVE50_RECORD_PIN and
            observation["native50_file_index"]==record50["file_index"] and
            observation["native50_evidence_commit"]==NATIVE50_EVIDENCE_COMMIT and
            observation["native50_controller_invocations"]==1 and
            observation["native50_source_invocations"]==2 and
            observation["native50_original_batch"]==record50["original_batch"] and
            observation["native50_adoption"]==record50["adoption"]==NATIVE51_ADOPTION_PIN and
            observation["native50_input_custody"]==NATIVE51_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current56 retains complete50 raw outcomes; successful Actual is restore-only")
    require(observation["archived_native51_observation"]==NATIVE51_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native51_authority"]==NATIVE51_AUTHORITY_PIN and
            observation["native51_record"]==NATIVE51_RECORD_PIN and
            observation["native51_file_index"]==record51["file_index"] and
            observation["native51_evidence_commit"]==NATIVE51_EVIDENCE_COMMIT and
            observation["native51_controller_invocations"]==1 and
            observation["native51_source_invocations"]==8 and
            observation["native51_original_batch"]==record51["original_batch"] and
            observation["native51_adoption"]==record51["adoption"]==NATIVE52_ADOPTION_PIN and
            observation["native51_input_custody"]==NATIVE52_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current52 retains complete51 receipts and restores all six accepted objects without replay")
    require(observation["archived_native52_observation"]==NATIVE52_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native52_authority"]==NATIVE52_AUTHORITY_PIN and
            observation["native52_record"]==NATIVE52_RECORD_PIN and
            observation["native52_file_index"]==record52["file_index"] and
            observation["native52_evidence_commit"]==NATIVE52_EVIDENCE_COMMIT and
            observation["native52_controller_invocations"]==1 and
            observation["native52_source_invocations"]==11 and
            observation["native52_original_batch"]==record52["original_batch"] and
            observation["native52_adoption"]==record52["adoption"]==NATIVE53_ADOPTION_PIN and
            observation["native52_input_custody"]==NATIVE53_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current53 retains complete52 receipts and restores all eight accepted objects without replay")
    require(observation["archived_native53_observation"]==NATIVE53_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native53_authority"]==NATIVE53_AUTHORITY_PIN and
            observation["native53_record"]==NATIVE53_RECORD_PIN and
            observation["native53_file_index"]==record53["file_index"] and
            observation["native53_evidence_commit"]==NATIVE53_EVIDENCE_COMMIT and
            observation["native53_controller_invocations"]==1 and
            observation["native53_source_invocations"]==7 and
            observation["native53_original_batch"]==record53["original_batch"] and
            observation["native53_adoption"]==record53["adoption"]==NATIVE54_ADOPTION_PIN and
            observation["native53_input_custody"]==NATIVE54_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current56 retains complete53 receipts and restores all three accepted objects without replay")
    require(observation["archived_native54_observation"]==NATIVE54_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native54_authority"]==NATIVE54_AUTHORITY_PIN and
            observation["native54_record"]==NATIVE54_RECORD_PIN and
            observation["native54_file_index"]==record54["file_index"] and
            observation["native54_evidence_commit"]==NATIVE54_EVIDENCE_COMMIT and
            observation["native54_controller_invocations"]==1 and
            observation["native54_source_invocations"]==14 and
            observation["native54_original_batch"]==record54["original_batch"] and
            observation["native54_adoption"]==record54["adoption"]==NATIVE55_ADOPTION_PIN and
            observation["native54_input_custody"]==NATIVE55_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current56 retains all66 original54 dispositions and restores seven adopted objects without replay")
    require(observation["archived_native55_observation"]==NATIVE55_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native55_authority"]==NATIVE55_AUTHORITY_PIN and
            observation["native55_record"]==NATIVE55_RECORD_PIN and
            observation["native55_file_index"]==record55["file_index"] and
            observation["native55_evidence_commit"]==NATIVE55_EVIDENCE_COMMIT and
            observation["native55_controller_invocations"]==1 and
            observation["native55_source_invocations"]==26 and
            observation["native55_original_batch"]==record55["original_batch"] and
            observation["native55_adoption"]==record55["adoption"]==NATIVE56_ADOPTION_PIN and
            observation["native55_input_custody"]==NATIVE56_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current56 retains all72 original55 dispositions and restores eighteen adopted objects without replay")
    require(observation["archived_native56_observation"]==NATIVE56_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native56_authority"]==NATIVE56_AUTHORITY_PIN and
            observation["native56_record"]==NATIVE56_RECORD_PIN and
            observation["native56_file_index"]==record56["file_index"] and
            observation["native56_evidence_commit"]==NATIVE56_EVIDENCE_COMMIT and
            observation["native56_controller_invocations"]==1 and
            observation["native56_source_invocations"]==39 and
            observation["native56_original_batch"]==record56["original_batch"] and
            observation["native56_adoption"]==record56["adoption"]==NATIVE57_ADOPTION_PIN and
            observation["native56_input_custody"]==NATIVE57_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current57 retains all66 original56 dispositions and restores twenty-eight adopted objects without replay")
    require(observation["archived_native57_observation"]==NATIVE57_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native57_authority"]==NATIVE57_AUTHORITY_PIN and
            observation["native57_record"]==NATIVE57_RECORD_PIN and
            observation["native57_file_index"]==record57["file_index"] and
            observation["native57_evidence_commit"]==NATIVE57_EVIDENCE_COMMIT and
            observation["native57_controller_invocations"]==1 and
            observation["native57_source_invocations"]==34 and
            observation["native57_original_batch"]==record57["original_batch"] and
            observation["native57_adoption"]==record57["adoption"]==NATIVE58_ADOPTION_PIN and
            observation["native57_input_custody"]==NATIVE58_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current59 retains all82 original57 dispositions and restores nineteen adopted objects without replay")
    require(observation["archived_native58_observation"]==NATIVE58_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native58_authority"]==NATIVE58_AUTHORITY_PIN and
            observation["native58_record"]==NATIVE58_RECORD_PIN and
            observation["native58_file_index"]==record58["inputs"]["file_index"]==NATIVE58_FILE_INDEX_PIN and
            observation["native58_evidence_commit"]==NATIVE58_EVIDENCE_COMMIT and
            observation["native58_controller_invocations"]==1 and
            observation["native58_source_invocations"]==26 and
            observation["native58_original_batch"]==record58["batch"] and
            observation["native58_adoption"]==NATIVE59_ADOPTION_PIN and
            observation["native58_terminal_consumption"]==NATIVE58_TERMINAL_CUMULATIVE_PIN and
            observation["native58_input_custody"]==NATIVE59_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current59 retains all73 original58 dispositions and restores sixteen original objects without replay")
    require(observation["separate_std_consumption"]=={
                "std1":NATIVE59_STD1_RECORD_PIN,"std2":NATIVE59_STD2_RECORD_PIN,
                "source_ids":NATIVE59_STD_CONSUMED_IDS,"snapshot":NATIVE59_STD_SNAPSHOT_PIN,
                "project_providers_added":0},
            "The separate Std evidence affects only the global consumed-source barrier")
    require(observation["archived_native59_observation"]==NATIVE59_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native59_authority"]==NATIVE59_AUTHORITY_PIN and
            observation["native59_record"]==NATIVE59_RECORD_PIN and
            observation["native59_file_index"]==record59["file_index"]==NATIVE59_FILE_INDEX_PIN and
            observation["native59_evidence_commit"]==NATIVE59_EVIDENCE_COMMIT and
            observation["native59_controller_invocations"]==1 and
            observation["native59_source_invocations"]==25 and
            observation["native59_original_batch"]==record59["batch"] and
            observation["native59_adoption"]==NATIVE60_ADOPTION_PIN and
            observation["native59_terminal_consumption"]==NATIVE59_TERMINAL_CUMULATIVE_PIN and
            observation["native59_input_custody"]==NATIVE60_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current61 retains all74 Original59 dispositions and restores sixteen original objects without replay")
    require(observation["separate_stock_consumption"]=={
                "stock3":NATIVE60_STOCK3_RECORD_PIN,"stock4":NATIVE60_STOCK4_RECORD_PIN,
                "source_ids":NATIVE60_STOCK_CONSUMED_IDS,"snapshot":NATIVE60_STOCK_SNAPSHOT_PIN,
                "project_providers_added":0},
            "Separate Stock3/Stock4 evidence affects only the global consumed-source barrier")
    record60=json.loads(get_blob(NATIVE60_RECORD_PIN))
    require(observation["archived_native60_observation"]==NATIVE60_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native60_authority"]==NATIVE60_AUTHORITY_PIN and
            observation["native60_record"]==NATIVE60_RECORD_PIN and
            observation["native60_file_index"]==record60["file_index"]==NATIVE60_FILE_INDEX_PIN and
            observation["native60_evidence_commit"]==NATIVE60_EVIDENCE_COMMIT and
            observation["native60_controller_invocations"]==1 and
            observation["native60_source_invocations"]==22 and
            observation["native60_original_batch"]==record60["batch"] and
            observation["native60_adoption"]==NATIVE61_ADOPTION_PIN and
            observation["native60_input_custody"]==NATIVE61_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current61 retains all72 Original60 dispositions and restores fifteen original objects without replay")
    record61=json.loads(get_blob(NATIVE61_RECORD_PIN))
    require(observation["archived_native61_observation"]==NATIVE61_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native61_authority"]==NATIVE61_AUTHORITY_PIN and
            observation["native61_record"]==NATIVE61_RECORD_PIN and
            observation["native61_file_index"]==record61["file_index"]==NATIVE61_FILE_INDEX_PIN and
            observation["native61_evidence_commit"]==NATIVE61_EVIDENCE_COMMIT and
            observation["native61_controller_invocations"]==1 and
            observation["native61_source_invocations"]==24 and
            observation["native61_original_batch"]==record61["batch"] and
            observation["native61_adoption"]==NATIVE62_ADOPTION_PIN and
            observation["native61_input_custody"]==NATIVE62_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,
            "Current63 retains all76 Original61 dispositions and restores twenty original objects without replay")
    require(observation["archived_native62_observation"]==NATIVE62_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native62_authority"]==NATIVE62_AUTHORITY_PIN and
            observation["native62_preentry_record"]==NATIVE62_PREENTRY_RECORD_PIN and
            observation["native62_preentry_index"]==NATIVE62_PREENTRY_INDEX_PIN and
            observation["native62_evidence_commit"]==NATIVE62_EVIDENCE_COMMIT and
            observation["native62_controller_invocations"]==1 and
            observation["native62_source_invocations"]==0 and
            observation["native62_original_batch"] is None and
            observation["native62_input_custody"]==NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            observation["native61_canonical_adoption_commit"]==NATIVE61_CANONICAL_ADOPTION_COMMIT and
            observation["preentry_role_correction"]==NATIVE63_PREENTRY_ROLE_CORRECTION_PIN,
            "Current63 retains the exact zero-consumption62 controller failure and both distinct61 custody roles")
    require(observation["archived_native63_observation"]==NATIVE63_ORIGINAL_OBSERVATION_PIN and
            observation["archived_native63_authority"]==NATIVE63_AUTHORITY_PIN and
            observation["native63_preentry_record"]==NATIVE63_PREENTRY_RECORD_PIN and
            observation["native63_preentry_index"]==NATIVE63_PREENTRY_INDEX_PIN and
            observation["native63_evidence_commit"]==NATIVE63_EVIDENCE_COMMIT and
            observation["native63_recovery_publication_commit"]==NATIVE63_RECOVERY_PUBLICATION_COMMIT and
            observation["native63_controller_invocations"]==1 and
            observation["native63_source_invocations"]==0 and observation["native63_original_batch"] is None and
            observation["native63_input_custody"]==NATIVE64_ADDITIONAL_HISTORICAL_INPUT_CUSTODY and
            observation["optional_overlay_helper"]==NATIVE64_OPTIONAL_OVERLAY_HELPER_PIN and
            observation["optional_overlay_helper_peer"]==NATIVE64_OPTIONAL_OVERLAY_PEER_PIN and
            observation["source_selection_review"]==NATIVE64_SOURCE_SELECTION_REVIEW_PIN,
            "Current64 retains complete original63 zero-consumption custody and the exact corrected admission")
    current_main_execution_authority64(activation,root,observation)
    (OUT/"OFFLINE_HISTORY_OBSERVATION.json").write_bytes(observation_raw)
    (OUT/"ARCHIVED_NATIVE63_OFFLINE_OBSERVATION.json").write_bytes(old_raw)
    return observation

