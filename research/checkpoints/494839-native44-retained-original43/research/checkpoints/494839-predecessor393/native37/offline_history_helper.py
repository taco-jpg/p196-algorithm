def offline_history_observation(raw, activation, root):
    observation_raw=get_blob(activation["offline_history_pin"])
    observation=json.loads(observation_raw)
    require(observation["schema"]=="P196_ROOT_OFFLINE_HISTORY_OBSERVATION_V1" and
            observation["status"]=="ROOT_AUTHENTICATED_IMMUTABLE_SNAPSHOT_NOT_LIVE" and
            observation["root_authorized_control_observation"] is True,
            "Explicit offline control authority")
    require(observation["repository"]==REPO and observation["branch"]==BRANCH and
            observation["workflow"]==WORKFLOW,"Offline observation lane")
    require(observation["manifest_sha256"]==sha(raw) and
            observation["target_git_blobs"]==TARGETS,"Observed exact selection")
    check(Path(__file__).read_bytes(),observation["controller"],
          "Observed exact successor controller")
    require(observation["workflow_source"]=={"git_blob":"43e4ca494fd5633f25ac987198f709c9295eaa31","bytes":1106,"sha256":"3ce7376a23d8c468c1936c97cf9f4b9110ee4b47bbc3f602dcfca4446c319056"},
            "Unchanged serialized workflow source")
    check((root/".github"/"workflows"/WORKFLOW).read_bytes(),
          observation["workflow_source"],"Observed exact workflow")
    require(observation["live_history_claimed"] is False and
            observation["api_retry_performed"] is False,
            "Snapshot is not a live API response")
    require(os.environ.get("GITHUB_WORKFLOW_REF")==REPO+"/.github/workflows/"+WORKFLOW+"@refs/heads/"+BRANCH,
            "Executing workflow identity for observed run number")
    require(os.environ.get("GITHUB_WORKFLOW_SHA")==os.environ["GITHUB_SHA"],
            "Executing workflow revision is the current push")
    history=observation["historical_run_ids"]
    expected={52448870767,52449393743,52450382738,52451662678,52453517585,52454353619,52455611212,52456871301,52457346703,52458786426,52462276985,52466842427,52469849803,52471788093,52473992723,52475480902,52477368336,52479801166,52484520640,52488167979,52489589763,52491845197,52494890566,52498090387,52499500782,52501595173,52503979098,52509862283,52513015862,52518922243,52531279701,52539383127,52545275889,52550708305,52565551826,52572850179}
    require(len(history)==36 and set(history)==expected,
            "Archived native34 history plus observed originals35/36")
    previous35=observation["native35_observation"]
    previous36=observation["native36_observation"]
    require(previous35["id"]==52565551826 and previous35["run_number"]==35 and
            previous36["id"]==52572850179 and previous36["run_number"]==36 and
            previous35["workflow_id"]==previous36["workflow_id"]==472486473,
            "Actual observed recent workflow identities")
    require(observation["expected_next_run_number"]==previous36["run_number"]+1 and
            int(os.environ["GITHUB_RUN_NUMBER"])==observation["expected_next_run_number"],
            "No intervening workflow run since observation")
    require(int(os.environ["GITHUB_RUN_ID"]) not in expected,
            "Fresh current run identity")
    require(observation["concurrency_group"]=="p196-494839-native311-originals" and
            observation["cancel_in_progress"] is False,
            "Reviewed serialized workflow")
    for previous in (previous35,previous36):
        require(previous["status"]=="completed" and previous["conclusion"]=="failure" and
                previous["run_attempt"]==1,"Observed original terminal outcome")
    require(previous35["head_sha"]=="1ca0de427deb88ba4c7652e1ddb84565b11c224c",
            "Observed native35 source identity")
    require(activation.get("previous_original_run")==52572850179,
            "Native36 is the immediate original predecessor")
    index_raw=get_blob({"git_blob":"88ec9b78077e8e7fdaef892246d471fbb360e286","bytes":1617,"sha256":"b23a9f1c0b1a8f665bae61700e261531402592c652168f0d9cbe8456c63aeea0"})
    index=json.loads(index_raw)
    files={x["path"]:x for x in index["files"]}
    required={"originals/CONTROLLER_FAILURE.json",
              "originals/transport/event_000001.json",
              "ORIGINAL_JOB_LOG.txt","ARTIFACT_METADATA.json"}
    require(index["file_count"]==len(index["files"])==len(files)==4 and
            set(files)==required,"Exact native36 zero-entry evidence")
    require(index["run_id"]==52572850179 and index["job_id"]==162669193796 and
            index["activation"]==previous36["head_sha"]==
            "04a653db5e367a56cd4e89054ed139ed04a6ed24","Native36 evidence identity")
    require(index["selected_source_count"]==87 and
            index["consumed_sources"]==[] and index["provider_invocations"]==0 and
            index["source_invocations"]==0 and index["ordered_axiom_audits"]==0,
            "Native36 no runtime/provider/source acceptance")
    require(index["quota_reset_unix"]==1798568195 and
            index["automatic_retry_allowed"] is False,"Original native36 quota record")
    failure_raw=get_blob(files["originals/CONTROLLER_FAILURE.json"])
    failure=json.loads(failure_raw)
    require(failure["error_type"]=="HTTPError" and
            failure["automatic_retry_allowed"] is False and
            failure["consumed_sources"]==[],"Original native36 zero consumption")
    require({"file":"controller.py","function":"guard","line":247} in failure["frames"] and
            not any(x["function"] in ("restore","install_runtime","invoke")
                    for x in failure["frames"]),"Native36 stopped at first history read")
    original_controller=get_blob({"git_blob":"dab77f69ae832503845df4575efd5d8d2625b2ea","bytes":143635,"sha256":"837bf98d7e5303ca6adb1f8b352767a4c53df2c86f50dd5a92f012f0951ff47e"})
    require(original_controller.decode("utf-8").splitlines()[246].strip().startswith(
            "runs=api("),"Exact original native36 failure site")
    event_raw=get_blob(files["originals/transport/event_000001.json"])
    event=json.loads(event_raw)
    require(event["kind"]=="HTTP_ERROR" and event["http_status"]==403 and
            event["rate_limit_resource"]=="core" and event["rate_limit_remaining"]=="0" and
            event["rate_limit_reset"]=="1798568195" and event["automatic_retry"] is False and
            event["host"]=="api.github.com" and
            event["path"]=="/repos/"+REPO+"/actions/workflows/"+WORKFLOW+"/runs",
            "Original native36 transport outcome")
    original_manifest=json.loads(get_blob({"git_blob":"5971a5873d0adbf95be1724e0c9555284b62ad9a","bytes":1788785,"sha256":"f0044d9dd25f6d0eb9a39f2640ee886775980e2dff759fe3e8118a5682270cec"}))
    require(len(original_manifest["subjects"])==87 and
            json.loads(raw)["subjects"][:87]==original_manifest["subjects"],
            "All87 never-invoked native36 subjects retained")
    (OUT/"OFFLINE_HISTORY_OBSERVATION.json").write_bytes(observation_raw)
    (OUT/"PREVIOUS_NATIVE36_CONTROLLER_FAILURE.json").write_bytes(failure_raw)
    (OUT/"PREVIOUS_NATIVE36_TRANSPORT_EVENT.json").write_bytes(event_raw)
    return previous35
