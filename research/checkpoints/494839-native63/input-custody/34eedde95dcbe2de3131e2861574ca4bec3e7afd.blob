def original61_terminal_evidence_guard(m,record,previous,registry1053,consumed732):
    import io
    pin_of=lambda row:{key:row[key] for key in ("git_blob","bytes","sha256")}
    require(record["schema"]=="P196_NATIVE61_COMPLETE_ORIGINAL_PROPOSAL_V1" and
            record["status"]=="COMPLETE_ORIGINAL61_ROOT_ADOPTED" and
            record["original_run"]==NATIVE61_ORIGINAL_RUN and
            record["original_job"]==NATIVE61_ORIGINAL_JOB and
            record["original_head"]==NATIVE61_ORIGINAL_HEAD and record["attempt"]==1 and
            record["adoption_authorized"] is True and record["root_adoption_required"] is False,
            "Exact canonical Original61 evidence and Root adoption authority")
    require(record["manifest"]==NATIVE61_ORIGINAL_MANIFEST_PIN and
            record["selection"]==NATIVE61_SELECTION_PIN and
            record["baseline_accepted_registry"]==NATIVE61_REGISTRY_PIN and
            record["baseline_consumption"]==NATIVE61_CUMULATIVE_PIN and
            record["canonical_previous_record"]==NATIVE60_RECORD_PIN and
            record["provider_source_invocations"]==0 and record["source_invocations"]==24 and
            record["physical_evidence_commit"]==NATIVE61_EVIDENCE_COMMIT and
            record["evidence_root"]==NATIVE61_EVIDENCE_ROOT and
            record["verification"]==NATIVE61_RECONCILIATION_PIN and
            record["complete_result"]==NATIVE61_COMPLETE_RESULT_PIN and
            record["source_evidence"]==NATIVE61_SOURCE_EVIDENCE_PIN and
            record["accepted_registry_after"]==NATIVE62_REGISTRY_PIN and
            record["consumption_after"]==NATIVE62_CUMULATIVE_PIN and record["p196"]=="OPEN",
            "Original61 binds exact frozen controls, complete original evidence and canonical1073/756")
    canonical_counts=record["counts"]
    require(canonical_counts=={
        "selected":76,"pass":20,"rejected":4,"timeout":0,"uninvoked":52,
        "consumed":24,"unknown":0,"clean_audits":152,"accepted_before":1053,
        "proposed_accepted_after":1073,"consumed_before":732,
        "proposed_consumed_after":756,"new_object_bytes":40823008} and
        all(type(value) is int for value in canonical_counts.values()),
        "Historical proposal-named count fields retain their exact Root-adopted values")
    counts={
        "selected_count":76,"consumed_count":24,"consumed_complete_count":24,
        "consumed_unknown_count":0,"unentered_count":52,"blocked_count":52,
        "unreached_count":0,"pass_count":20,"rejected_count":4,"timeout_count":0,
        "ordered_clean_audit_count":152,"adopted_pass_count":20,
        "new_object_bytes":40823008,"accepted_after":1073,
        "provider_raw_bytes":738961256,"cumulative_consumed_count":756}
    require(counts["provider_raw_bytes"]==
                sum(row["object"]["bytes"] for row in registry1053)+counts["new_object_bytes"] and
            counts["accepted_after"]==len(registry1053)+counts["adopted_pass_count"] and
            len(registry1053)==1053 and len(consumed732)==732,
            "Original61 exact prior accepted cone and complete historical732 consumption")
    controller_raw=get_blob(NATIVE61_ORIGINAL_CONTROLLER_PIN)
    manifest_raw=get_blob(NATIVE61_ORIGINAL_MANIFEST_PIN)
    require(json.loads(manifest_raw)==previous and previous["providers"]==registry1053 and
            previous["provider_count"]==len(registry1053)==1053 and
            previous["provider_raw_bytes"]==sum(row["object"]["bytes"] for row in registry1053) and
            [x["source"]["git_blob"] for x in previous["subjects"]]==NATIVE61_TARGETS and
            len(previous["subjects"])==76,
            "Historical61 validation uses its exact archived76-source manifest")
    index_raw=get_blob(NATIVE61_FILE_INDEX_PIN);index=json.loads(index_raw)
    require(record["file_index"]==NATIVE61_FILE_INDEX_PIN and
            index["schema"]=="p196.evidence-file-sha-index.v1" and
            index["root"]==NATIVE61_EVIDENCE_ROOT==record["evidence_root"] and
            index["artifact_zip_downloaded"] is True and isinstance(index["files"],list),
            "Canonical Original61 complete ZIP file index")
    files={x["path"]:x for x in index["files"]}
    require(index["file_count"]==len(index["files"])==len(files)==1476 and
            all(isinstance(path,str) and path and not path.startswith("/") and
                "\\" not in path and not any(ord(c)<32 for c in path) and
                all(part and part not in (".","..") and ":" not in part and
                    part.lower()!=".git" for part in path.split("/"))
                for path in files),
            "Unique safe complete original file paths")
    original_paths={path for path in files if path.startswith("originals/")}
    require(len(original_paths)==index["original_file_count"]==1468 and
            sum(files[path]["bytes"] for path in original_paths)==
                index["original_uncompressed_bytes"]==144492720,
            "Every Original61 file and expanded byte is accounted")
    paths={"manifest":"originals/RESTORE_MANIFEST.json","batch":"originals/BATCH_RECEIPT.json",
           "restore":"originals/RESTORE_RECEIPT.json","authorization":"originals/AUTHORIZATION.json",
           "previous_ledger":"originals/CUMULATIVE_CONSUMPTION.json",
           "source_prefix":"originals/source_"}
    require(all(path in files for path in
            (paths["manifest"],paths["batch"],paths["restore"],paths["authorization"],
             paths["previous_ledger"],"originals/RUNTIME.json","originals/OFFICIAL_SDK_IMPORTS.json",
             "originals/OFFLINE_HISTORY_OBSERVATION.json")),
            "Original61 manifest, batch, runtime, SDK, restore, ledger and authorization are present")
    require(pin_of(files[paths["manifest"]])==NATIVE61_ORIGINAL_MANIFEST_PIN and
            pin_of(files[paths["batch"]])==record["batch"]==NATIVE61_ORIGINAL_BATCH_PIN and
            pin_of(files[paths["restore"]])==NATIVE61_ORIGINAL_INPUTS["restore"] and
            pin_of(files["originals/OFFICIAL_SDK_IMPORTS.json"])==NATIVE61_ORIGINAL_INPUTS["sdk"] and
            pin_of(files[paths["previous_ledger"]])==NATIVE61_CUMULATIVE_PIN and
            pin_of(files[paths["authorization"]])==NATIVE61_ORIGINAL_AUTHORIZATION_PIN and
            pin_of(files["originals/OFFLINE_HISTORY_OBSERVATION.json"])==NATIVE61_ORIGINAL_OBSERVATION_PIN,
            "Exact indexed Original61 control identities; Git-only canonical references are joined to full pins")
    get_blob(files["originals/RUNTIME.json"]);get_blob(NATIVE61_ORIGINAL_INPUTS["sdk"])
    metadata_paths=["metadata/native_job.json","metadata/native_job_normalized.json",
                    "metadata/native_run.json","metadata/original_artifact.json",
                    "metadata/recovery_activation.json"]
    require(all(path in files for path in metadata_paths),"All five authenticated recovery metadata files")
    for path in metadata_paths:
        require(pin_of(files[path])==NATIVE61_ORIGINAL_INPUTS[path],
                "Exact authenticated Original61 recovery metadata identity")
        get_blob(files[path])
    require(record["terminal"]=={
                "run":pin_of(files["metadata/native_run.json"]),
                "job":pin_of(files["metadata/native_job.json"]),
                "run_conclusion":"failure","job_conclusion":"failure"},
            "Canonical terminal summary binds both exact raw terminal metadata files")
    recovery_activation=json.loads(get_blob(files["metadata/recovery_activation.json"]))
    original_recovery_activation=json.loads(get_blob(NATIVE61_ROOT_RECOVERY_ACTIVATION_PIN))
    require(recovery_activation==original_recovery_activation,
            "Complete parsed recovery activation equals the separately pinned Root serialization")
    get_blob(NATIVE61_RECOVERY_PEER_PIN)
    run=json.loads(get_blob(files["metadata/native_run.json"]))
    required_run={"id":NATIVE61_ORIGINAL_RUN,"run_number":61,"run_attempt":1,
        "head_sha":NATIVE61_ORIGINAL_HEAD,"head_branch":CURRENT_NATIVE_BRANCH,"event":"push",
        "workflow_id":472486473,"status":"completed","conclusion":"failure",
        "path":".github/workflows/"+WORKFLOW}
    require(all(run.get(k)==v for k,v in required_run.items()),"Exact terminal Original61 run")
    job=json.loads(get_blob(files["metadata/native_job.json"]))
    require(job["id"]==NATIVE61_ORIGINAL_JOB and job["run_id"]==NATIVE61_ORIGINAL_RUN and
            job["name"]=="originals" and job["status"]=="completed" and job["conclusion"]=="failure" and
            job["head_sha"]==NATIVE61_ORIGINAL_HEAD and job["run_attempt"]==1,
            "Exact raw terminal Original61 job")
    normalized_job=json.loads(get_blob(files["metadata/native_job_normalized.json"]))
    require(normalized_job=={key:job[key] for key in
            ("id","name","status","conclusion","run_id","steps")},
            "Normalized job retains the exact raw original fields")
    artifact=json.loads(get_blob(files["metadata/original_artifact.json"]))
    zip_pin=record["artifact"]["whole_zip"]
    require(artifact["id"]==record["artifact"]["id"]==NATIVE61_ORIGINAL_ARTIFACT_ID and
            artifact["name"]=="p196-494839-native311-"+str(NATIVE61_ORIGINAL_RUN)+"-1" and
            artifact["size_in_bytes"]==record["artifact"]["bytes"]==zip_pin["bytes"]==NATIVE61_ORIGINAL_ARTIFACT_BYTES and
            artifact["digest"]=="sha256:"+record["artifact"]["sha256"] and
            record["artifact"]["sha256"]==zip_pin["sha256"] and
            zip_pin["sha256"]==NATIVE61_ORIGINAL_ARTIFACT_SHA256 and
            artifact["workflow_run"]["id"]==NATIVE61_ORIGINAL_RUN and
            artifact["workflow_run"]["head_sha"]==NATIVE61_ORIGINAL_HEAD,
            "Original61 artifact identity, size, digest and run")
    publication=json.loads(get_blob(NATIVE61_IMMUTABLE_PUBLICATION_PIN))
    require(record["immutable_publication"]==NATIVE61_IMMUTABLE_PUBLICATION_PIN and
            publication["schema"]=="P196_NATIVE61_IMMUTABLE_EVIDENCE_PUBLICATION_V1" and
            publication["status"]=="EXACT_BYTES_PUBLISHED_NO_SOURCE_ADOPTION" and
            publication["native_run"]==NATIVE61_ORIGINAL_RUN and
            publication["native_job"]==NATIVE61_ORIGINAL_JOB and
            publication["native_head"]==NATIVE61_ORIGINAL_HEAD and
            publication["artifact_id"]==NATIVE61_ORIGINAL_ARTIFACT_ID and
            publication["complete_file_index"]==NATIVE61_FILE_INDEX_PIN and
            publication["whole_original_zip"]==zip_pin and
            publication["all_original_bytes_preserved_in_published_zip"] is True and
            publication["compiler_or_provider_invocations"]==publication["git_ref_updates"]==
                publication["issue_or_comment_writes"]==0 and
            publication["automatic_retry"] is False and publication["original_batch_synthesized"] is False,
            "Evidence-only immutable publication is not a source replay or adoption")
    published={row["path"]:row for row in publication["published_files"]}
    zip_only={row["path"]:row for row in publication["zip_only_files"]}
    require(len(published)==len(publication["published_files"])==publication["published_file_count"]==473 and
            len(zip_only)==len(publication["zip_only_files"])==publication["zip_only_file_count"]==1004 and
            not set(published)&set(zip_only) and
            set(published)|set(zip_only)==set(files)|{"FILE_INDEX.json"} and
            all(row["published_git_blob"]==row["git_blob"] for row in published.values()),
            "Every original/index file has exact immutable or complete-ZIP custody")
    for path,row in {**zip_only,**published}.items():
        require(pin_of(row)==(NATIVE61_FILE_INDEX_PIN if path=="FILE_INDEX.json" else pin_of(files[path])),
                "Publication and complete index identities agree")
    archive_path="original_artifact.zip"
    require(archive_path in files and pin_of(files[archive_path])==zip_pin,
            "Original ZIP bytes bind the artifact digest")
    if publication["all_original_bytes_preserved_in_published_zip"]:
        archive=get_blob(files[archive_path]);seen=set();members=set();total=0
        with zipfile.ZipFile(io.BytesIO(archive),"r") as zipped:
            entries=zipped.infolist()
            require(0<len(entries)<=10000,"Bounded original61 ZIP entry count")
            for entry in entries:
                name=entry.filename
                require(name and "\\" not in name and not name.startswith("/") and
                        not any(ord(c)<32 for c in name),"Safe original ZIP name")
                parts=name[:-1].split("/") if entry.is_dir() else name.split("/")
                require(all(part and part not in (".","..") and ":" not in part and
                            part.lower()!=".git" for part in parts),"Safe ZIP components")
                canonical="/".join(parts)
                require(canonical not in seen,"No duplicate original ZIP member")
                seen.add(canonical)
                kind=(entry.external_attr>>16)&0o170000
                require(not entry.flag_bits&1 and
                        entry.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED) and
                        kind in (0,0o100000,0o040000) and
                        0<=entry.file_size<=128*1024*1024,
                        "Bounded regular original ZIP payload")
                if entry.is_dir():
                    require(kind in (0,0o040000) and entry.file_size==0,"Regular empty ZIP directory")
                    continue
                total+=entry.file_size
                require(total<=1024*1024*1024,"Expanded original ZIP size bound")
                path="originals/"+canonical
                require(path in original_paths,"Every ZIP file has an exact original index row")
                check(zipped.read(entry),files[path],"Original61 ZIP member")
                members.add(path)
        require(members==original_paths and total==index["original_uncompressed_bytes"],
                "Complete ZIP original set; absence is never inferred from console omission")
    authorization=json.loads(get_blob(NATIVE61_ORIGINAL_AUTHORIZATION_PIN))
    require(authorization["owner"]=="/root" and authorization["targets"]==NATIVE61_TARGETS and
            authorization["head"]==NATIVE61_ORIGINAL_HEAD and
            authorization["plan_parent"]==NATIVE61_ORIGINAL_STAGE and
            authorization["run_id"]==str(NATIVE61_ORIGINAL_RUN) and
            authorization["manifest_sha256"]==NATIVE61_ORIGINAL_MANIFEST_PIN["sha256"] and
            authorization["selection_pin"]==NATIVE61_SELECTION_PIN and
            authorization["continuation_pin"]==NATIVE61_CONTINUATION_PIN and
            authorization["accepted_provider_count"]==1053 and
            authorization["cumulative_consumed_count"]==732 and
            authorization["accepted_provider_invocations"]==0 and
            authorization["previous_original_run"]==NATIVE60_ORIGINAL_RUN and
            authorization["previous_original_job"]==NATIVE60_ORIGINAL_JOB and
            authorization["native60_record"]==NATIVE60_RECORD_PIN and
            authorization["native60_adoption"]==NATIVE61_ADOPTION_PIN and
            authorization["current_cumulative_consumption"]==NATIVE61_CUMULATIVE_PIN,
            "Original61 authorization retains exact frozen controls and complete Original60 history")
    observation=json.loads(get_blob(NATIVE61_ORIGINAL_OBSERVATION_PIN))
    require(observation["controller"]==NATIVE61_ORIGINAL_CONTROLLER_PIN and
            observation["manifest_sha256"]==NATIVE61_ORIGINAL_MANIFEST_PIN["sha256"],
            "The archived observation pins the exact executed61 controller")
    prior_ledger_raw=get_blob(NATIVE61_CUMULATIVE_PIN)
    check(prior_ledger_raw,files[paths["previous_ledger"]],
          "Original61 retained the exact historical732 source barrier")
    prior_ledger=json.loads(prior_ledger_raw)
    require(len(prior_ledger["consumed_source_ids"])==len(set(prior_ledger["consumed_source_ids"]))==732 and
            set(prior_ledger["consumed_source_ids"])==set(consumed732),
            "Historical732 consumption is independently joined")
    restore=json.loads(get_blob(NATIVE61_ORIGINAL_INPUTS["restore"]))
    require(restore=={"status":"EXACT_ACCEPTED_COPIES","accepted_compiler_invocations":0,
                    "accepted_kernel_replays":0,
                    "objects":[{"module":row["module"],"source":row["source"],"object":row["object"],
                                "mode":"0444","provider":row["provider"]["kind"]}
                               for row in registry1053]},
            "Original61 restored all1053 exact accepted copies without replay")
    pattern=re.compile(re.escape(paths["source_prefix"])+r"(\d+)/(.*)")
    source_paths={}
    for path in original_paths:
        match=pattern.fullmatch(path)
        if match:
            i=int(match.group(1))
            require(0<=i<76 and str(i)==match.group(1),"No unselected or aliased source directory")
            source_paths.setdefault(i,set()).add(path)
    rows=[];complete=[];blocked=[];passed=[];installed=[];consumed61=[];unknown=[]
    available={x["module"] for x in registry1053}|set(OFFICIAL_SDK_MODULES)
    warning_reviews={}
    expected_warning_statuses={6:"ROOT_REVIEWED_EXACT_UNUSED_VARIABLE_WARNINGS",
                               35:"ROOT_REVIEWED_EXACT_UNNECESSARY_SIMPA_WARNING"}
    for warning_pin in NATIVE61_WARNING_REVIEW_PINS:
        warning=json.loads(get_blob(warning_pin));warning_index=warning["index"]
        require(type(warning_index) is int and warning_index in expected_warning_statuses and
                warning["schema"]=="P196_NATIVE61_EXACT_NON_AUDIT_STDOUT_REVIEW_V1" and
                warning["status"]==expected_warning_statuses[warning_index] and
                warning_index not in warning_reviews and
                warning["source"]==previous["subjects"][warning_index]["source"] and
                warning["stdout"]==pin_of(files[paths["source_prefix"]+str(warning_index)+"/STDOUT.txt"]) and
                warning["original_receipt"]==pin_of(files[paths["source_prefix"]+str(warning_index)+"/RECEIPT.json"]) and
                warning["axiom_parser_or_expected_audits_changed"] is False,
                "Exact Root-reviewed Original61 source, stdout, receipt and warning-kind metadata")
        warning_reviews[warning_index]=warning
    require(set(warning_reviews)=={6,35},"Only the two measured Original61 warning streams")
    stopped=False
    for i,target in enumerate(previous["subjects"]):
        prefix=paths["source_prefix"]+str(i)+"/"
        marker_path=prefix+"SOURCE_CONSUMED.json";receipt_path=prefix+"RECEIPT.json"
        blocked_path=prefix+"UNINVOKED.json";source_path=prefix+"SOURCE.lean.txt"
        stdout_path=prefix+"STDOUT.txt";stderr_path=prefix+"STDERR.txt"
        object_path=prefix+target["module"].split(".")[-1]+".olean"
        installed_path=prefix+"INSTALLED_SUPPLIER.json"
        observed=source_paths.get(i,set())
        require(observed<={marker_path,receipt_path,blocked_path,source_path,
                            stdout_path,stderr_path,object_path,installed_path},
                "Every original61 source file has an explicit known role")
        row={"index":i,"module":target["module"],"source":target["source"],
             "classification":None,"raw_status":None,
             "files":{path[len(prefix):]:pin_of(files[path]) for path in sorted(observed)}}
        missing=[name for name in target["imports"] if name not in available]
        if blocked_path in observed:
            require(not stopped and observed=={blocked_path} and missing,
                    "Only an unreached dependency check creates a blocked original record")
            item=json.loads(get_blob(files[blocked_path]))
            require(item=={"status":"UNINVOKED_MISSING_ACCEPTED_SUPPLIER",
                    "module":target["module"],"source":target["source"],
                    "missing_modules":missing,"original_invocations":0},
                    "Exact original61 blocked record and dependency state")
            blocked.append(item)
            row.update(classification="EXPLICIT_UNINVOKED",raw_status=item["status"],
                       missing_modules=missing,invocations=0)
            rows.append(row);continue
        if marker_path not in observed:
            require(observed in (set(),{source_path}) and receipt_path not in observed and
                    installed_path not in observed and object_path not in observed,
                    "No receipt, object or installed supplier without consume-before-process marker")
            if source_path in observed:
                check(get_blob(files[source_path]),target["source"],"Unentered original source bytes")
            stopped=True
            row.update(classification="UNENTERED",raw_status=None)
            rows.append(row);continue
        require(not stopped and not missing and source_path in observed and blocked_path not in observed,
                "Consumed original61 follows exact sequential dependency state")
        check(get_blob(files[source_path]),target["source"],"Exact consumed original61 source")
        marker=json.loads(get_blob(files[marker_path]))
        require(marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and marker["target"]==target and
                marker["limits"]==previous["limits"] and marker["reentry_allowed"] is False and
                marker["unknown_outcome_requires_preservation"] is True and
                isinstance(marker["command"],list) and len(marker["command"])==6 and
                marker["command"][1:4]==["-j","1","-o"] and
                marker["command"][-1]==target["relative_source"],
                "Exact original61 consume-before-process identity")
        consumed61.append(target["source"]["git_blob"])
        if receipt_path not in observed:
            require(installed_path not in observed,"Unknown original cannot be installed")
            unknown.append(target["source"]["git_blob"]);stopped=True
            row.update(classification="CONSUMED_UNKNOWN",raw_status=None)
            rows.append(row);continue
        require({stdout_path,stderr_path}<=observed,
                "Complete original receipt requires both raw output streams")
        result=json.loads(get_blob(files[receipt_path]))
        require(result["schema"]=="P196_SINGLE_NEW_CLOUD_ORIGINAL_V1" and
                result["module"]==target["module"] and result["source"]==target["source"] and
                result["status"] in ("PASS","REJECTED","TIMEOUT") and
                type(result["exit_code"]) is int and
                type(result["elapsed_seconds"]) in (int,float) and result["elapsed_seconds"]>=0 and
                result["limits"]==previous["limits"] and
                result["original_invocations"]==1 and result["accepted_provider_invocations"]==0,
                "Exact complete original61 receipt and unchanged limits")
        stdout=get_blob(files[stdout_path]);stderr=get_blob(files[stderr_path])
        check(stdout,result["stdout"],"Original61 stdout")
        check(stderr,result["stderr"],"Original61 stderr")
        if object_path in observed:
            require("candidate_object" in result and
                    all(files[object_path][key]==result["candidate_object"][key]
                        for key in ("git_blob","bytes","sha256")),
                    "Any candidate object binds the complete original receipt")
        else:
            require("candidate_object" not in result,"No missing receipt-named candidate object")
        if result["status"]=="PASS":
            require(result["exit_code"]==0 and result["adoptable_object"] is True and
                    object_path in observed,
                    "Whole PASS requires zero exit and exact original object")
            stdout_text=stdout.decode("utf-8")
            require(stderr==b"" and
                    audits(stdout_text,target["audits"])==result["printed_axioms"],
                    "Exact Original61 clean ordered axiom reports and empty PASS stderr")
            audit_pattern=re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.S)
            residual=[line.strip() for line in audit_pattern.sub("",stdout_text).splitlines() if line.strip()]
            if i in warning_reviews:
                warning=warning_reviews[i]
                require(warning["source"]==target["source"] and
                        warning["stdout"]==pin_of(files[stdout_path]) and
                        warning["original_receipt"]==pin_of(files[receipt_path]) and
                        residual==warning["lines"] and residual,
                        "Every allowed non-audit line binds the full original stdout and exact Root review")
                if i==6:
                    warning_line=re.compile(re.escape(target["relative_source"])+r":\d+:\d+: warning: unused variable \x60[A-Za-z_][A-Za-z_0-9]*\x60")
                    note="note: this linter can be disabled with \x60set_option linter.unusedVariables false\x60"
                    require(warning["status"]=="ROOT_REVIEWED_EXACT_UNUSED_VARIABLE_WARNINGS" and
                            len(residual)%2==0 and
                            all(warning_line.fullmatch(residual[j]) and residual[j+1]==note
                                for j in range(0,len(residual),2)),
                            "Only the exact source6 unused-variable warning/note pairs")
                else:
                    require(i==35 and warning["status"]=="ROOT_REVIEWED_EXACT_UNNECESSARY_SIMPA_WARNING" and
                            target["source"]=={"git_blob":"a1bda73e00da7cdbe2c7895151064afa4d55c93a","bytes":9929,"sha256":"026e60a368264297f6b839e32b076735cf9290388f9518a8fb38c6f38fc495cf"} and
                            pin_of(files[stdout_path])=={"git_blob":"67a7d0971ac0605c358b111dec66687b3c902641","bytes":1375,"sha256":"8d39d3cf3052963ae50e5b79fc0d17d33c315d9b05874125272b01b581e343d0"} and
                            residual==["P196/W20ScalarT240/Terminal2ElevenNineLowEightFifteenReturnAlgebra.lean:96:2: warning: try 'simp' instead of 'simpa'","note: this linter can be disabled with `set_option linter.unnecessarySimpa false`"],
                            "Only the exact source35 unnecessary-simpa warning/note pair")
            else:
                require(not residual,"All other Original61 PASS stdout consists solely of ordered reports")
            if installed_path in observed:
                installed_record=json.loads(get_blob(files[installed_path]))
                require(installed_record=={"module":target["module"],"source":target["source"],
                        "object":result["candidate_object"],"audits":result["printed_axioms"],
                        "mode":"0444","accepted_provider_invocations":0},
                        "Exact original61 installed supplier")
                installed.append(installed_record);available.add(target["module"])
            else:
                stopped=True
            passed.append((i,target,result,files[receipt_path],files[object_path]))
            row.update(invocations=1,ordered_audits=result["printed_axioms"],
                       object=result["candidate_object"])
        else:
            require(result["adoptable_object"] is False and installed_path not in observed,
                    "Rejected or timed-out originals are never installed or adopted")
            row.update(invocations=1,exit_code=result["exit_code"],stderr_text=stderr.decode("utf-8"),
                       audit_error=result.get("audit_error"),
                       candidate_object_preserved_unadopted=result.get("candidate_object"))
        complete.append(result)
        row.update(classification="CONSUMED_COMPLETE_"+result["status"],raw_status=result["status"])
        rows.append(row)
    actual_counts={
        "selected_count":76,"consumed_count":len(consumed61),
        "consumed_complete_count":len(complete),"consumed_unknown_count":len(unknown),
        "unentered_count":sum(x["classification"] in ("UNENTERED","EXPLICIT_UNINVOKED") for x in rows),
        "blocked_count":len(blocked),
        "unreached_count":sum(x["classification"]=="UNENTERED" and x["raw_status"] is None for x in rows),
        "pass_count":len(passed),
        "rejected_count":sum(x["status"]=="REJECTED" for x in complete),
        "timeout_count":sum(x["status"]=="TIMEOUT" for x in complete),
        "ordered_clean_audit_count":sum(len(x[2]["printed_axioms"]) for x in passed)}
    require(all(counts[key]==value for key,value in actual_counts.items()) and
            record["dispositions"]==rows and record["source_invocations"]==len(consumed61) and
            len(set(consumed61))==len(consumed61) and not set(consumed61)&set(consumed732) and
            not unknown and not stopped and actual_counts["unreached_count"]==0,
            "All76 Original61 dispositions follow exact individual original records")
    batch_raw=get_blob(record["batch"]);batch=json.loads(batch_raw)
    require(batch=={"results":complete,"selected_source_count":76,
                    "uninvoked":[x["source"]["git_blob"] for x in blocked],"blocked":blocked,
                    "installed_new_suppliers":installed,"accepted_provider_invocations":0,
                    "automatic_reentry_allowed":False},
            "Original BATCH equals its original receipts; no synthesized batch is accepted")
    require(record["new_objects"]==[
                {"index":i,"module":target["module"],"source":target["source"],
                 "object":result["candidate_object"],"receipt":pin_of(receipt)}
                 for i,target,result,receipt,object_pin in passed],
            "The Root record retains every exact PASS object and clean ordered report")
    adoption_raw=get_blob(NATIVE62_ADOPTION_PIN);adoption=json.loads(adoption_raw)
    require(adoption["schema"]=="P196_NATIVE61_ADOPTION_PROPOSAL_V1" and
            adoption["status"]=="ROOT_ADOPTED_20_EXACT_ORIGINAL61_PASS_OBJECTS" and
            adoption["record"]==NATIVE61_RECORD_PIN and
            adoption["original_run"]==NATIVE61_ORIGINAL_RUN and
            adoption["original_job"]==NATIVE61_ORIGINAL_JOB and
            adoption["original_head"]==NATIVE61_ORIGINAL_HEAD and adoption["attempt"]==1 and
            adoption["counts"]==canonical_counts and
            adoption["accepted_registry_before"]==NATIVE61_REGISTRY_PIN and
            adoption["accepted_registry_after"]==NATIVE62_REGISTRY_PIN and
            adoption["consumption_before"]==NATIVE61_CUMULATIVE_PIN and
            adoption["consumption_after"]==NATIVE62_CUMULATIVE_PIN and
            adoption["adoption_authorized"] is True and adoption["root_adoption_required"] is False and
            adoption["verification"]==record["verification"]==NATIVE61_RECONCILIATION_PIN and
            adoption["complete_result"]==record["complete_result"]==NATIVE61_COMPLETE_RESULT_PIN and
            adoption["physical_evidence_commit"]==record["physical_evidence_commit"]==NATIVE61_EVIDENCE_COMMIT and
            adoption["physical_evidence_root"]==record["evidence_root"] and
            adoption["accepted_prior_records_unchanged"] is True and
            adoption["consumption_prior_order_unchanged"] is True and
            adoption["uninvoked_source_ids_not_consumed"] is True and
            adoption["all_entered_source_ids_consumed"] is True and
            adoption["all_rejected_source_ids_consumed"] is True and adoption["p196"]=="OPEN",
            "Canonical Root adoption joins all20 exact Original61 PASS objects and ordered756 consumption")
    verification=json.loads(get_blob(NATIVE61_RECONCILIATION_PIN))
    require(verification["schema"]=="P196_ORIGINAL61_OWNER_EVIDENCE_VERIFICATION_V1" and
            verification["status"]=="CLOSED_STATIC_EVIDENCE_QUALIFICATION_NO_ADOPTION" and
            verification["counts"]==canonical_counts and
            verification["checks"]=={"preparation":722,"core":10066,"findings":0} and
            verification["original_run"]==NATIVE61_ORIGINAL_RUN and
            verification["original_job"]==NATIVE61_ORIGINAL_JOB and
            verification["original_head"]==NATIVE61_ORIGINAL_HEAD and
            verification["reconciliation"]==NATIVE61_COMPLETE_RESULT_PIN and
            verification["helper"]==NATIVE61_RECEIPT_HELPER_PIN and
            verification["helper_peer"]==NATIVE61_WARNING_HELPER_PEER_PIN and
            verification["warning_reviews"]==NATIVE61_WARNING_REVIEW_PINS and
            verification["executed_manifest"]==NATIVE61_ORIGINAL_MANIFEST_PIN and
            verification["publication"]==NATIVE61_IMMUTABLE_PUBLICATION_PIN and
            verification["file_index"]==NATIVE61_FILE_INDEX_PIN and
            verification["prior_registry"]==NATIVE61_REGISTRY_PIN and
            verification["prior_consumption"]==NATIVE61_CUMULATIVE_PIN and
            verification["root_adoption_required"] is True and
            verification["adoption_authorized"] is False and verification["proposal_is_not_adoption"] is True and
            verification["compiler_or_provider_invocations"]==verification["original_log_reads"]==
                verification["network_calls_by_reconciliation"]==0 and
            verification["original_binary_payload_reread"] is False,
            "Immutable original qualification stays separate from exact Root adoption authority")
    require(record["root_review"]==adoption["root_review"]==NATIVE61_ROOT_REVIEW_PIN,
            "Exact immutable independent Root adoption authority")
    root_review=json.loads(get_blob(NATIVE61_ROOT_REVIEW_PIN))
    require(root_review["schema"]=="P196_ORIGINAL61_ROOT_ADOPTION_REVIEW_V1" and
            root_review["status"]=="CLOSED_ROOT_ADOPTION_AUTHORIZED" and
            root_review["checker"]==NATIVE61_ROOT_CHECKER_PIN and
            root_review["checks"]==NATIVE61_ROOT_CHECKS_PIN and
            root_review["reconciliation"]==NATIVE61_COMPLETE_RESULT_PIN and
            root_review["verification"]==NATIVE61_RECONCILIATION_PIN and
            root_review["independent_static_checks"]==744 and root_review["findings"]==0 and
            root_review["original_sources_invoked_by_adoption"]==0 and
            root_review["root_adoption_authorized"] is True,
            "Exact independent744-check Root review authorizes Original61 adoption only")
    root_checks=json.loads(get_blob(NATIVE61_ROOT_CHECKS_PIN))
    root_counts={"accepted_before":1053,"accepted_after":1073,"consumed_before":732,
                 "consumed_after":756,"pass":20,"rejected":4,"uninvoked":52,
                 "clean_audits":152,"new_object_bytes":40823008}
    require(root_checks["schema"]=="P196_ORIGINAL61_ROOT_ADOPTION_CHECKS_V1" and
            root_checks["status"]=="CLOSED_READY_FOR_ROOT_ADOPTION" and
            root_checks["source_or_provider_invocations"]==0 and
            root_checks["count"]==len(root_checks["checks"])==744 and
            root_checks["findings"]==[] and
            all(item["pass"] is True for item in root_checks["checks"]) and
            root_checks["counts"]==root_review["counts"]==root_counts,
            "Root review preserves every original receipt, registry and consumption join")
    get_blob(NATIVE61_ROOT_CHECKER_PIN)
    get_blob(NATIVE61_RECEIPT_HELPER_PEER_PIN)
    get_blob(NATIVE61_WARNING_HELPER_PEER_PIN)
    get_blob(NATIVE61_SOURCE_EVIDENCE_PIN)
    require(isinstance(adoption["adoptions"],list),"All twenty rich adoption rows remain explicit")
    adopted_indices=[row["index"] for row in adoption["adoptions"]]
    require(all(type(i) is int for i in adopted_indices) and
            adopted_indices==sorted(set(adopted_indices)) and
            set(adopted_indices)=={x[0] for x in passed} and
            len(adopted_indices)==counts["adopted_pass_count"] and
            adopted_indices==NATIVE61_ADOPTED_SOURCE_INDICES,
            "Only the twenty complete Original61 PASS sources become project providers")
    adopted=[x for x in passed if x[0] in adopted_indices]
    expected_adoptions=[]
    for i,target,result,receipt,object_pin in adopted:
        source_prefix=paths["source_prefix"]+str(i)+"/"
        expected_provider={"module":target["module"],"source":target["source"],
            "imports":target["imports"],"object":result["candidate_object"],
            "destination":target["module"].replace(".","/")+".olean",
            "provider":{"kind":"direct_authenticated_git_blob",
                "object_blob":result["candidate_object"],"receipt":pin_of(receipt),
                "receipt_mode":"native","adoptable_object_required":True,
                "original_run":NATIVE61_ORIGINAL_RUN,"original_job":NATIVE61_ORIGINAL_JOB}}
        expected_adoptions.append({"index":i,"module":target["module"],"source":target["source"],
            "imports":target["imports"],"object":result["candidate_object"],
            "receipt":pin_of(receipt),
            "consumption_marker":pin_of(files[source_prefix+"SOURCE_CONSUMED.json"]),
            "stdout":pin_of(files[source_prefix+"STDOUT.txt"]),
            "stderr":pin_of(files[source_prefix+"STDERR.txt"]),
            "installed_supplier":pin_of(files[source_prefix+"INSTALLED_SUPPLIER.json"]),
            "audits":result["printed_axioms"],"exit_code":result["exit_code"],
            "elapsed_seconds":result["elapsed_seconds"],"original_invocations":1,
            "accepted_provider_invocations":0,"provider_record":expected_provider})
    require(adoption["adoptions"]==expected_adoptions and len(adopted)==len(passed)==20,
            "Every rich adoption field derives from exact original receipt and installed supplier")
    registry_raw=get_blob(NATIVE62_REGISTRY_PIN);registry=json.loads(registry_raw)
    require(isinstance(registry,list) and len(registry)==counts["accepted_after"] and
            registry==registry1053+[row["provider_record"] for row in expected_adoptions] and
            m["providers"]==registry and m["provider_count"]==len(registry)==NATIVE62_PROVIDER_COUNT,
            "All1053 old provider rows and the exact20 additions retain their order")
    current={x["module"]:x for x in registry};old={x["module"]:x for x in registry1053}
    require(len(current)==len(registry) and len(old)==1053 and
            all(current.get(name)==row for name,row in old.items()) and
            set(current)-set(old)=={target["module"] for _,target,_,_,_ in adopted},
            "All1053 old provider records unchanged; only exact adopted Original61 additions")
    for _,target,result,receipt,object_pin in adopted:
        row=current[target["module"]];provider=row["provider"]
        require(row["source"]==target["source"] and row["imports"]==target["imports"] and
                row["object"]==result["candidate_object"] and
                row["destination"]==target["module"].replace(".","/")+".olean" and
                provider["kind"]=="direct_authenticated_git_blob" and
                provider["receipt_mode"]=="native" and
                provider["adoptable_object_required"] is True and
                provider["original_run"]==NATIVE61_ORIGINAL_RUN and
                provider["original_job"]==NATIVE61_ORIGINAL_JOB and
                all(provider["receipt"][key]==receipt[key] and
                    provider["object_blob"][key]==object_pin[key]
                    for key in ("git_blob","bytes","sha256")),
                "Exact raw Original61 receipt/object provenance for every provider addition")
        check(get_blob(provider["object_blob"]),result["candidate_object"],"Adopted Original61 object")
    require(counts["new_object_bytes"]==adoption["counts"]["new_object_bytes"]==
                sum(result["candidate_object"]["bytes"] for _,_,result,_,_ in adopted) and
            counts["provider_raw_bytes"]==m["provider_raw_bytes"]==
                sum(row["object"]["bytes"] for row in registry),
            "Exact adopted raw object byte totals")
    require(all(m[key]==previous[key] for key in
                ("runtime","partial_artifact","stdlib_provider","limits","legacy_checkout_archive")),
            "Runtime, accepted archive transport, SDK and proof budgets unchanged")
    require(adoption["provider_raw_bytes"]==738961256 and
            sum(row["object"]["bytes"] for row in registry1053)==698138248 and
            sum(row["object"]["bytes"] for row in registry)==738961256,
            "Exact prior and current provider-object totals")
    require(adoption["consumed_source_additions"]==consumed61 and
            adoption["explicit_uninvoked_sources"]==[
                {"index":row["index"],"module":row["module"],"source":row["source"],
                 "missing_modules":row["missing_modules"],
                 "evidence":row["files"]["UNINVOKED.json"]}
                for row in rows if row["classification"]=="EXPLICIT_UNINVOKED"],
            "The canonical adoption retains all24 consumed and52 explicit uninvoked identities")
    ledger_raw=get_blob(NATIVE62_CUMULATIVE_PIN);ledger=json.loads(ledger_raw)
    expected_ledger={
        "schema":"P196_ROOT494839_CONSUMED_SOURCES_V1",
        "status":"ROOT_ADOPTED_CUMULATIVE_CONSUMPTION_AFTER_ORIGINAL61",
        "count":756,"consumed_source_ids":prior_ledger["consumed_source_ids"]+consumed61,
        "basis":NATIVE61_CUMULATIVE_PIN,
        "original61":{"original_run":NATIVE61_ORIGINAL_RUN,"original_job":NATIVE61_ORIGINAL_JOB,
            "head":NATIVE61_ORIGINAL_HEAD,"added":24,"explicit_uninvoked":52,"unknown":0},
        "automatic_reentry_allowed":False}
    consumed=set(ledger["consumed_source_ids"])
    require(ledger==expected_ledger and
            len(ledger["consumed_source_ids"])==len(consumed)==NATIVE62_CONSUMED_COUNT==756 and
            not set(NATIVE62_TARGETS)&consumed and
            not set(NATIVE62_TARGETS)&{row["source"]["git_blob"] for row in registry},
            "Canonical756 preserves all732 prior identities followed by every consumed Original61 identity")
    (OUT/"PREVIOUS_NATIVE61_RECORD.json").write_bytes(get_blob(NATIVE61_RECORD_PIN))
    (OUT/"PREVIOUS_NATIVE61_FILE_INDEX.json").write_bytes(index_raw)
    (OUT/"PREVIOUS_NATIVE61_CONTROLLER.py").write_bytes(controller_raw)
    (OUT/"PREVIOUS_NATIVE61_MANIFEST.json").write_bytes(manifest_raw)
    (OUT/"PREVIOUS_NATIVE61_ORIGINAL_BATCH.json").write_bytes(batch_raw)
    (OUT/"PREVIOUS_NATIVE61_ADOPTION.json").write_bytes(adoption_raw)
    (OUT/"CUMULATIVE_CONSUMPTION.json").write_bytes(ledger_raw)
    return rows,registry,consumed

