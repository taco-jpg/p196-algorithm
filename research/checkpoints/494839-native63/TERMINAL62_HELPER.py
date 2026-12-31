def original62_preentry_evidence_guard(archived62,registry1073,consumed756):
    record_raw=get_blob(NATIVE62_PREENTRY_RECORD_PIN);record=json.loads(record_raw)
    index_raw=get_blob(NATIVE62_PREENTRY_INDEX_PIN);index=json.loads(index_raw)
    require(record["schema"]=="P196_NATIVE62_PREENTRY_COMPLETE_ZERO_CONSUMPTION_V1" and
            record["status"]=="ORIGINAL62_TERMINAL_FAILURE_BEFORE_SOURCE_ENTRY" and
            record["repository"]==REPO and record["workflow_id"]==CURRENT_NATIVE_WORKFLOW_ID==472486473 and
            record["run_id"]==NATIVE62_ORIGINAL_RUN==52884448418 and
            record["job_id"]==NATIVE62_ORIGINAL_JOB==163720923100 and
            record["run_number"]==62 and record["run_attempt"]==1 and record["event"]=="push" and
            record["head"]==NATIVE62_ORIGINAL_HEAD and record["prepared_stage"]==NATIVE62_ORIGINAL_STAGE,
            "Exact original62 terminal controller identity")
    require(record["activation"]==NATIVE62_ORIGINAL_ACTIVATION_PIN and
            record["executed_controller"]==NATIVE62_ORIGINAL_CONTROLLER_PIN and
            record["executed_manifest"]==NATIVE62_ORIGINAL_MANIFEST_PIN and
            record["executed_observation"]==NATIVE62_ORIGINAL_OBSERVATION_PIN and
            record["executed_ancestry"]==NATIVE62_ORIGINAL_ANCESTRY_PIN and
            record["selection"]==NATIVE62_SELECTION_PIN and record["continuation"]==NATIVE62_CONTINUATION_PIN and
            record["execution_authority"]==NATIVE62_AUTHORITY_PIN and
            record["evidence_index"]==NATIVE62_PREENTRY_INDEX_PIN and
            record["controller_failure"]==NATIVE62_ORIGINAL_FAILURE_PIN and
            record["terminal_metadata"]==NATIVE62_ORIGINAL_RUN_METADATA_PIN and
            record["terminal_jobs"]==NATIVE62_ORIGINAL_JOBS_METADATA_PIN,
            "Every preentry record input is the exact executed original62 artifact")
    require(record["original_controller_invocations"]==1 and
            record["original_source_invocations"]==record["accepted_provider_invocations"]==0 and
            record["consumed_sources"]==[] and record["automatic_retry_allowed"] is False and
            record["selected_source_count"]==71 and record["ordered_audit_count"]==542 and
            record["canonical_before"]=={"accepted":1073,"consumed":756,
                "record":NATIVE61_RECORD_PIN["git_blob"],"adoption":NATIVE62_ADOPTION_PIN["git_blob"]} and
            record["canonical_after"]=={"accepted":1073,"consumed":756},
            "Original62 cannot change source, provider or canonical accounting")
    expected=[{"index":i,"module":target["module"],"source":target["source"],
        "status":"EXPLICIT_UNINVOKED_PREENTRY","original_invocations":0}
        for i,target in enumerate(archived62["subjects"])]
    require(record["source_dispositions"]==expected and len(expected)==71 and
            [target["source"]["git_blob"] for target in archived62["subjects"]]==NATIVE62_TARGETS and
            sum(len(target["audits"]) for target in archived62["subjects"])==542 and
            archived62["providers"]==registry1073 and len(registry1073)==1073 and
            len(consumed756)==756 and len(set(consumed756))==756 and
            not set(NATIVE62_TARGETS)&set(consumed756) and
            not set(NATIVE62_TARGETS)&{row["source"]["git_blob"] for row in registry1073},
            "All71 exact subjects remain uninvoked, unaccepted and unconsumed")
    require(index["schema"]=="P196_NATIVE62_COMPLETE_ORIGINAL_EVIDENCE_INDEX_V1" and
            index["status"]=="ALL_SEVEN_ORIGINAL_FILES_LOSSLESSLY_RECOVERED_AND_PUBLISHED" and
            index["repository"]==REPO and index["run_id"]==NATIVE62_ORIGINAL_RUN and
            index["job_id"]==NATIVE62_ORIGINAL_JOB and index["run_attempt"]==1 and
            index["head"]==NATIVE62_ORIGINAL_HEAD and
            index["terminal_run"]==NATIVE62_ORIGINAL_RUN_METADATA_PIN and
            index["terminal_jobs"]==NATIVE62_ORIGINAL_JOBS_METADATA_PIN and
            index["artifact_metadata"]==NATIVE62_ORIGINAL_ARTIFACTS_METADATA_PIN and
            index["full_original_log"]==NATIVE62_ORIGINAL_LOG_PIN and
            index["original_log_acquisitions"]==1 and index["original_log_retries"]==0 and
            index["source_reexecution"]==0 and
            index["artifact"]=={"id":NATIVE62_ORIGINAL_ARTIFACT_ID,"bytes":NATIVE62_ORIGINAL_ARTIFACT_BYTES,
                "sha256":NATIVE62_ORIGINAL_ARTIFACT_SHA256,"archive_download_attempts":0},
            "Exact seven-file immutable recovery provenance")
    files=index["files"]
    require(len(files)==7 and len({row["path"] for row in files})==7 and
            {row["path"]:row["pin"] for row in files}==NATIVE62_ORIGINAL_INPUTS and
            set(NATIVE62_ORIGINAL_INPUTS)=={
                "ARCHIVED_NATIVE61_OFFLINE_OBSERVATION.json","ARCHIVE_INPUT_COORDINATION.json",
                "ARCHIVE_INPUT_TRANSPORT.json","ARCHIVE_INPUT_TRANSPORT_RECEIPT.json",
                "CONTROLLER_FAILURE.json","CURRENT_NATIVE62_EXECUTION_AUTHORITY.json",
                "OFFLINE_HISTORY_OBSERVATION.json"} and
            NATIVE62_ORIGINAL_INPUTS["CONTROLLER_FAILURE.json"]==NATIVE62_ORIGINAL_FAILURE_PIN and
            NATIVE62_ORIGINAL_INPUTS["CURRENT_NATIVE62_EXECUTION_AUTHORITY.json"]==NATIVE62_AUTHORITY_PIN and
            NATIVE62_ORIGINAL_INPUTS["OFFLINE_HISTORY_OBSERVATION.json"]==NATIVE62_ORIGINAL_OBSERVATION_PIN and
            NATIVE62_ORIGINAL_INPUTS["ARCHIVED_NATIVE61_OFFLINE_OBSERVATION.json"]==NATIVE61_ORIGINAL_OBSERVATION_PIN and
            NATIVE62_ORIGINAL_INPUTS["ARCHIVE_INPUT_TRANSPORT.json"]==NATIVE62_ARCHIVE_TRANSPORT_PIN,
            "Complete uploaded member set contains no source receipt, consumption marker or object")
    original_files={name:get_blob(pin) for name,pin in NATIVE62_ORIGINAL_INPUTS.items()}
    failure=json.loads(original_files["CONTROLLER_FAILURE.json"])
    frames=[{"file":"controller.py","function":"<module>","line":34728},
        {"file":"controller.py","function":"main62","line":34687},
        {"file":"controller.py","function":"guard62","line":33972},
        {"file":"controller.py","function":"verify_current_main_evidence_ancestry62","line":33616},
        {"file":"controller.py","function":"require","line":260}]
    message="Exact complete Original61 terminal evidence and immutable predecessor ancestry"
    require(failure=={"automatic_retry_allowed":False,"consumed_sources":[],"error_type":"RuntimeError",
                "frames":frames,"message":message} and
            record["preentry_provenance"]=={"frames":frames,
                "guard_precedes_runtime_install_provider_restore_and_invoke":True,
                "batch_receipt_present":False,"source_receipts_present":False,
                "complete_uploaded_file_count":7} and
            record["measured_failure"]=={"function":"verify_current_main_evidence_ancestry62",
                "line":33616,"message":message,
                "actual_chain_field":{"key":"native61_evidence_commit","value":NATIVE61_CANONICAL_ADOPTION_COMMIT},
                "required_physical_evidence_commit":NATIVE61_EVIDENCE_COMMIT,
                "other_record_and_predecessor_conjuncts_match":True},
            "The exact measured guard throw precedes the unchanged source entrypoint")
    controller=get_blob(NATIVE62_ORIGINAL_CONTROLLER_PIN).decode("utf-8")
    main_start=controller.index("def main62(");main_end=controller.index("\nif __name__",main_start)
    main=controller[main_start:main_end]
    require(main.index("guard62(raw,json.loads")<main.index("lean=install_runtime(m)")<
            main.index("imports=restore(m)")<main.index("result=invoke(") and
            controller.splitlines()[33615].strip().startswith('require(chain["native61_record"]==NATIVE61_RECORD_PIN'),
            "Immutable executed source orders the failed guard before SDK install, provider restore and invoke")
    require(json.loads(get_blob(NATIVE62_ORIGINAL_MANIFEST_PIN))==archived62,
            "The preentry cohort is the complete executed manifest")
    run=json.loads(get_blob(NATIVE62_ORIGINAL_RUN_METADATA_PIN))
    jobs=json.loads(get_blob(NATIVE62_ORIGINAL_JOBS_METADATA_PIN))
    artifacts=json.loads(get_blob(NATIVE62_ORIGINAL_ARTIFACTS_METADATA_PIN))
    require(run["id"]==NATIVE62_ORIGINAL_RUN and run["workflow_id"]==CURRENT_NATIVE_WORKFLOW_ID and
            run["run_number"]==62 and run["run_attempt"]==1 and run["event"]=="push" and
            run["status"]=="completed" and run["conclusion"]=="failure" and
            run["head_sha"]==NATIVE62_ORIGINAL_HEAD and run["head_branch"]=="main" and
            len(jobs["jobs"])==1 and jobs["jobs"][0]["id"]==NATIVE62_ORIGINAL_JOB and
            jobs["jobs"][0]["run_id"]==NATIVE62_ORIGINAL_RUN and
            jobs["jobs"][0]["status"]=="completed" and jobs["jobs"][0]["conclusion"]=="failure",
            "Exact terminal run and normalized job metadata")
    steps=jobs["jobs"][0]["steps"]
    require([(x["number"],x["name"],x["status"],x["conclusion"]) for x in steps]==[
        (1,"Set up job","completed","success"),
        (2,"Run actions/checkout@v4","completed","success"),
        (3,"Hydrate pinned CP434 Git objects without checkout","completed","success"),
        (4,"Restore exact providers and verify selected new sources","completed","failure"),
        (5,"Preserve original receipts, full logs, exact sources, and candidate objects","completed","success"),
        (10,"Post Run actions/checkout@v4","completed","success"),
        (11,"Complete job","completed","success")],
        "Hydration and preservation succeeded; only the guarded controller step failed")
    require(len(artifacts["artifacts"])==1,"The exact original62 uploaded artifact")
    artifact=artifacts["artifacts"][0]
    require(artifact["id"]==NATIVE62_ORIGINAL_ARTIFACT_ID and
            artifact["name"]=="p196-494839-native311-52884448418-1" and
            artifact["size_in_bytes"]==NATIVE62_ORIGINAL_ARTIFACT_BYTES and
            artifact["digest"]=="sha256:"+NATIVE62_ORIGINAL_ARTIFACT_SHA256 and
            artifact["workflow_run"]["id"]==NATIVE62_ORIGINAL_RUN and
            artifact["workflow_run"]["head_sha"]==NATIVE62_ORIGINAL_HEAD,
            "Original artifact identity is preserved without acquisition or decompression")
    activation=json.loads(get_blob(NATIVE62_ORIGINAL_ACTIVATION_PIN))
    observation=json.loads(original_files["OFFLINE_HISTORY_OBSERVATION.json"])
    authority=json.loads(original_files["CURRENT_NATIVE62_EXECUTION_AUTHORITY.json"])
    chain=json.loads(get_blob(NATIVE62_ORIGINAL_ANCESTRY_PIN))
    canonical_record=json.loads(get_blob(NATIVE61_RECORD_PIN))
    canonical_adoption=json.loads(get_blob(NATIVE62_ADOPTION_PIN))
    require(activation["schema"]=="P196_ROOT_NATIVE62_ACTIVATION_V1" and
            activation["status"]=="ROOT_ACTIVATE_NATIVE62_TERMINAL_CONTINUATION" and
            activation["root_authorized_original"] is True and
            activation["expected_plan_parent"]==NATIVE62_ORIGINAL_STAGE and
            activation["manifest_sha256"]==NATIVE62_ORIGINAL_MANIFEST_PIN["sha256"] and
            activation["target_git_blobs"]==NATIVE62_TARGETS and
            activation["offline_history_pin"]==NATIVE62_ORIGINAL_OBSERVATION_PIN and
            activation["selection_pin"]==NATIVE62_SELECTION_PIN and
            activation["continuation_pin"]==NATIVE62_CONTINUATION_PIN and
            activation["current_execution_authority"]==NATIVE62_AUTHORITY_PIN and
            activation["archive_input_transport"]==NATIVE62_ARCHIVE_TRANSPORT_PIN and
            activation["previous_original_run"]==NATIVE61_ORIGINAL_RUN and
            activation["previous_original_job"]==NATIVE61_ORIGINAL_JOB and
            observation["evidence_ancestry_pin"]==NATIVE62_ORIGINAL_ANCESTRY_PIN and
            observation["native61_evidence_commit"]==authority["original61_evidence_commit"]==
                canonical_record["physical_evidence_commit"]==canonical_adoption["physical_evidence_commit"]==
                NATIVE61_EVIDENCE_COMMIT=="307c5cbef01d4efb87a55c9acfbe9dadad518b53" and
            chain["native61_evidence_commit"]==NATIVE61_CANONICAL_ADOPTION_COMMIT and
            chain["native61_record"]==NATIVE61_RECORD_PIN and
            chain["prior_native61_ancestry"]==NATIVE61_ORIGINAL_ANCESTRY_PIN,
            "Failed62 ancestry remains literal; raw evidence and separate canonical adoption have distinct roles")
    get_blob(NATIVE62_ORIGINAL_LOG_PIN)
    (OUT/"PREVIOUS_NATIVE62_PREENTRY_RECORD.json").write_bytes(record_raw)
    (OUT/"PREVIOUS_NATIVE62_COMPLETE_EVIDENCE_INDEX.json").write_bytes(index_raw)
    save(OUT/"PREVIOUS_NATIVE62_ZERO_CONSUMPTION_VERIFIED.json",{
        "record":NATIVE62_PREENTRY_RECORD_PIN,"index":NATIVE62_PREENTRY_INDEX_PIN,
        "controller":NATIVE62_ORIGINAL_CONTROLLER_PIN,"manifest":NATIVE62_ORIGINAL_MANIFEST_PIN,
        "original_controller_invocations":1,"original_source_invocations":0,
        "accepted_provider_invocations":0,"consumed_sources":[],"dispositions":expected,
        "canonical_accepted_count":1073,"canonical_consumed_count":756,
        "physical_evidence_commit":NATIVE62_EVIDENCE_COMMIT})
    return expected

