def original63_preentry_evidence_guard(archived63,registry1073,consumed756):
    record_raw=get_blob(NATIVE63_PREENTRY_RECORD_PIN);record=json.loads(record_raw)
    publication_raw=get_blob(NATIVE63_PREENTRY_INDEX_PIN);publication=json.loads(publication_raw)
    summary_raw=get_blob(NATIVE63_RECOVERY_SUMMARY_PIN);summary=json.loads(summary_raw)
    failure_raw=get_blob(NATIVE63_ORIGINAL_FAILURE_PIN);failure=json.loads(failure_raw)
    run=json.loads(get_blob(NATIVE63_ORIGINAL_RUN_METADATA_PIN))
    normalized_jobs=json.loads(get_blob(NATIVE63_ORIGINAL_JOBS_METADATA_PIN))
    raw_jobs=json.loads(get_blob(NATIVE63_ORIGINAL_RAW_JOBS_METADATA_PIN))
    artifact=json.loads(get_blob(NATIVE63_ORIGINAL_ARTIFACT_METADATA_PIN))
    activation=json.loads(get_blob(NATIVE63_ORIGINAL_ACTIVATION_PIN))
    original_selection=json.loads(get_blob(NATIVE63_SELECTION_PIN))
    controller=get_blob(NATIVE63_ORIGINAL_CONTROLLER_PIN).decode("utf-8")
    require(record["schema"]=="P196_ROOT_NATIVE63_PREENTRY_RECORD_V1" and
            record["status"]=="ROOT_RECONCILED_COMPLETE_ORIGINAL_ZERO_CONSUMPTION" and
            record["repository"]==REPO and
            record["original_run"]==NATIVE63_ORIGINAL_RUN and record["original_job"]==NATIVE63_ORIGINAL_JOB and
            record["run_number"]==63 and record["run_attempt"]==1 and
            record["prepared_commit"]==NATIVE63_ORIGINAL_STAGE and
            record["activation_commit"]==NATIVE63_ORIGINAL_HEAD and
            record["expected_parent"]==NATIVE63_ORIGINAL_CHECKPOINT_PARENT and
            record["controller"]==NATIVE63_ORIGINAL_CONTROLLER_PIN and
            record["manifest"]==NATIVE63_ORIGINAL_MANIFEST_PIN and
            record["activation"]==NATIVE63_ORIGINAL_ACTIVATION_PIN and
            record["selection"]==NATIVE63_SELECTION_PIN and
            record["original_run_metadata"]==NATIVE63_ORIGINAL_RUN_METADATA_PIN and
            record["original_jobs_metadata"]==NATIVE63_ORIGINAL_JOBS_METADATA_PIN and
            record["file_index"]==NATIVE63_PREENTRY_INDEX_PIN,
            "The original63 record binds its exact failed controller, complete source selection and original inputs")
    require(archived63["schema"]=="P196_NATIVE63_FROZEN_PREENTRY_CONTINUATION_MANIFEST_V1" and
            archived63["inspected_head"]==NATIVE63_ORIGINAL_CHECKPOINT_PARENT and
            archived63["subjects"]==original_selection["subjects"] and
            archived63["providers"]==registry1073 and
            len(registry1073)==NATIVE63_PROVIDER_COUNT==1073 and
            len(consumed756)==NATIVE63_CONSUMED_COUNT==756 and len(set(consumed756))==756 and
            record["accepted_registry_before"]==record["accepted_registry_after"]==NATIVE63_REGISTRY_PIN["git_blob"] and
            record["cumulative_consumption_before"]==record["cumulative_consumption_after"]==NATIVE63_CUMULATIVE_PIN["git_blob"],
            "The pre-entry failure changed neither the1073 accepted objects nor the756 consumed identities")
    ids=[row["source"]["git_blob"] for row in archived63["subjects"]]
    require(ids==NATIVE63_TARGETS and len(ids)==len(set(ids))==71 and
            sum(len(row["audits"]) for row in archived63["subjects"])==542 and
            sum(row["source"]["bytes"] for row in archived63["subjects"])==1131729 and
            not set(ids)&set(consumed756),
            "Every original63 source is the same exact71 historical target and remains unconsumed")
    require(activation["schema"]=="P196_ROOT_NATIVE63_ACTIVATION_V1" and
            activation["status"]=="ROOT_ACTIVATE_NATIVE63_TERMINAL_CONTINUATION" and
            activation["target_git_blobs"]==ids and
            activation["manifest_sha256"]==NATIVE63_ORIGINAL_MANIFEST_PIN["sha256"] and
            activation["root_authorized_original"] is True and
            activation["expected_plan_parent"]==NATIVE63_ORIGINAL_STAGE and
            activation["selection_pin"]==NATIVE63_SELECTION_PIN and
            activation["continuation_pin"]==NATIVE63_CONTINUATION_PIN and
            activation["offline_history_pin"]==NATIVE63_ORIGINAL_OBSERVATION_PIN and
            activation["current_execution_authority"]==NATIVE63_AUTHORITY_PIN and
            activation["archive_input_transport"]==NATIVE63_ARCHIVE_TRANSPORT_PIN,
            "The preserved original63 activation and prepared-parent roles are exact")
    require(run["id"]==NATIVE63_ORIGINAL_RUN and run["head_sha"]==NATIVE63_ORIGINAL_HEAD and
            run["head_branch"]=="main" and run["event"]=="push" and
            run["workflow_id"]==472486473 and run["run_number"]==63 and run["run_attempt"]==1 and
            run["status"]=="completed" and run["conclusion"]=="failure" and
            run["repository"]["full_name"]==REPO,
            "Immutable original63 run metadata is terminal failure on the exact original head")
    require(set(normalized_jobs)=={"jobs"} and raw_jobs["total_count"]==1 and
            len(normalized_jobs["jobs"])==len(raw_jobs["jobs"])==1,
            "Both preserved normalized and full raw job arrays contain the sole original job")
    job=raw_jobs["jobs"][0]
    require(job["id"]==NATIVE63_ORIGINAL_JOB and job["run_id"]==NATIVE63_ORIGINAL_RUN and
            job["head_sha"]==NATIVE63_ORIGINAL_HEAD and job["run_attempt"]==1 and
            job["status"]=="completed" and job["conclusion"]=="failure" and job["name"]=="originals",
            "Exact original63 job, attempt and terminal conclusion")
    projection={key:job[key] for key in ("id","name","status","conclusion","run_id")}
    projection["logs_url"]=None
    projection["steps"]=[{key:step[key] for key in ("name","status","conclusion","number")} for step in job["steps"]]
    require(normalized_jobs=={"jobs":[projection]} and
            [step["number"] for step in job["steps"]]==[1,2,3,4,5,10,11] and
            all(step["status"]=="completed" for step in job["steps"]) and
            [step["conclusion"] for step in job["steps"]]==["success","success","success","failure","success","success","success"] and
            job["steps"][3]["name"]=="Restore exact providers and verify selected new sources" and
            job["steps"][4]["name"]=="Preserve original receipts, full logs, exact sources, and candidate objects",
            "The authenticated complete job records retain successful preservation after the pre-entry control failure")
    archive={"git_blob":record["original_artifact"]["git_blob"],
             "bytes":NATIVE63_ORIGINAL_ARTIFACT_BYTES,"sha256":NATIVE63_ORIGINAL_ARTIFACT_SHA256}
    require(record["original_artifact"]=={"id":NATIVE63_ORIGINAL_ARTIFACT_ID,**archive} and
            artifact["id"]==NATIVE63_ORIGINAL_ARTIFACT_ID and
            artifact["size_in_bytes"]==NATIVE63_ORIGINAL_ARTIFACT_BYTES and
            artifact["digest"]=="sha256:"+NATIVE63_ORIGINAL_ARTIFACT_SHA256 and
            artifact["workflow_run"]["id"]==NATIVE63_ORIGINAL_RUN and
            artifact["workflow_run"]["head_sha"]==NATIVE63_ORIGINAL_HEAD and
            artifact["name"]=="p196-494839-native311-"+str(NATIVE63_ORIGINAL_RUN)+"-1" and
            publication["archive"]==summary["archive"]==archive,
            "The complete recovered archive is the exact original artifact; no binary is executed here")
    require(publication["schema"]=="P196_NATIVE63_ORIGINAL_MEMBER_MANIFEST_V1" and
            publication["original_run"]==summary["original_run"]==NATIVE63_ORIGINAL_RUN and
            publication["original_job"]==summary["original_job"]==NATIVE63_ORIGINAL_JOB and
            publication["original_head"]==summary["original_head"]==NATIVE63_ORIGINAL_HEAD and
            publication["artifact_id"]==summary["artifact_id"]==NATIVE63_ORIGINAL_ARTIFACT_ID and
            publication["metadata"]==NATIVE63_ORIGINAL_RECOVERY_METADATA and
            publication["members"]==NATIVE63_ORIGINAL_MEMBERS and
            publication["summary"]==NATIVE63_RECOVERY_SUMMARY_PIN and
            publication["canonical_adoption"] is False,
            "All262 original member paths and byte identities remain literal in the complete recovered manifest")
    names=[row["name"] for row in publication["members"]]
    require(len(names)==len(set(names))==record["original_member_count"]==summary["original_member_count"]==262 and
            all(not name.startswith("/") and ".." not in name.split("/") for name in names) and
            "BATCH_RECEIPT.json" not in names and
            not any(re.match(r"source_[0-9]+/",name) for name in names) and
            summary["original_consumption_files"]==[] and summary["batch_present"] is False and
            summary["original_result_statuses"] is None and summary["original_uninvoked_count"] is None,
            "Complete custody has no current source folder, consumption marker or batch; no source outcomes are synthesized")
    member_by_name={row["name"]:row for row in publication["members"]}
    require(record["failure"]==member_by_name["CONTROLLER_FAILURE.json"] and
            {key:record["failure"][key] for key in ("git_blob","bytes","sha256")}==NATIVE63_ORIGINAL_FAILURE_PIN and
            failure==summary["original_controller_failure"] and
            failure=={"automatic_retry_allowed":False,"consumed_sources":[],"error_type":"KeyError",
                "frames":[{"file":"controller.py","function":"<module>","line":36967},
                    {"file":"controller.py","function":"main63","line":36926},
                    {"file":"controller.py","function":"guard63","line":36724},
                    {"file":"controller.py","function":"continuation62_guard","line":32760}],
                "message":"Controller stopped; preserve evidence and source-consumption state."},
            "The exact optional-key failure occurred before source entry, with its original complete stack")
    main_begin=controller.index("def main63():\n")
    main_end=controller.index("\nif __name__",main_begin)
    main_text=controller[main_begin:main_end]
    require(main_text.index("guard63(")<main_text.index("install_runtime(")<main_text.index("restore(")<main_text.index("invoke(") and
            '"current_overlay":groups[current["packet"]]["current_overlay"]' in controller.splitlines()[32759],
            "The immutable failed call path precedes runtime installation, provider restore and source invocation")
    require(record["measured_failure"]["error_type"]=="KeyError" and
            record["measured_failure"]["function"]=="continuation62_guard" and
            record["measured_failure"]["line"]==32760 and
            record["measured_failure"]["field"]=="current_overlay" and
            record["measured_failure"]["first_missing_group"]=="R13" and
            record["measured_failure"]["same_missing_optional_field_groups"]==["R13","R14"] and
            record["no_entry_evidence"]=={
                "complete_artifact":True,"source_consumed_markers":0,"source_directories":0,
                "control_call":"main63 -> guard63 -> continuation62_guard",
                "guard_call_precedes":["install_runtime","restore","invoke"],
                "outcome":"No selected source or accepted provider was invoked. Absence of a batch is retained explicitly; no PASS or REJECTED source result is synthesized."},
            "The measured optional metadata mismatch is retained without weakening the source-consumption boundary")
    expected=[{"index":i,"module":row["module"],"source":row["source"],
               "classification":"UNINVOKED_PREENTRY_STOP","original_invocations":0}
              for i,row in enumerate(archived63["subjects"])]
    require(record["dispositions"]==expected and
            record["original_batch"] is None and record["original_controller_invocations"]==1 and
            record["source_invocations"]==record["accepted_provider_invocations"]==0 and
            record["source_consumption_files"]==record["source_olean_objects"]==[] and
            record["all_selected_sources_uninvoked"] is True and
            record["counts"]=={"selected":71,"uninvoked":71,"consumed":0,"new_accepted":0,
                "accepted_before":1073,"accepted_after":1073,"consumed_before":756,"consumed_after":756} and
            record["source_admission"] is False and record["canonical_adoption"] is False,
            "All71 exact original targets remain uninvoked; accepted1073 and consumed756 are unchanged")
    require(summary["schema"]=="P196_NATIVE63_ORIGINAL_EVIDENCE_RECOVERY_V1" and
            summary["recovery_run"]==record["recovery"]["run"]==NATIVE63_RECOVERY_RUN and
            summary["recovery_head"]==record["recovery"]["head"]==NATIVE63_RECOVERY_HEAD and
            record["recovery"]["job"]==NATIVE63_RECOVERY_JOB and
            record["recovery"]["commit"]==NATIVE63_RECOVERY_PUBLICATION_COMMIT and
            record["recovery"]["summary"]==NATIVE63_RECOVERY_SUMMARY_PIN and
            summary["recovery_compiler_calls"]==summary["recovery_provider_calls"]==0 and
            summary["original_run_rerun"] is False and summary["canonical_adoption"] is False and
            record["recovery"]["source_invocations"]==record["recovery"]["provider_invocations"]==
                record["recovery"]["original_reruns"]==0 and
            NATIVE63_EVIDENCE_COMMIT=="d51ce94dbd4831fbee0302af5e5de3529d799c97" and
            NATIVE63_RECOVERY_PUBLICATION_COMMIT=="75f75c8d6987598da2f62cef0848a147659d4c6b",
            "CP518 physical custody and the earlier copy-publication commit retain distinct exact roles")
    (OUT/"PREVIOUS_NATIVE63_RECORD.json").write_bytes(record_raw)
    (OUT/"PREVIOUS_NATIVE63_PUBLICATION.json").write_bytes(publication_raw)
    (OUT/"PREVIOUS_NATIVE63_RECOVERY_SUMMARY.json").write_bytes(summary_raw)
    (OUT/"PREVIOUS_NATIVE63_FAILURE.json").write_bytes(failure_raw)
    return expected

