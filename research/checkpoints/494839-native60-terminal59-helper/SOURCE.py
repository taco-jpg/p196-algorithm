def original59_terminal_evidence_guard(m,record,previous,registry1022,consumed683):
    import io
    pin_of=lambda row:{key:row[key] for key in ("git_blob","bytes","sha256")}
    require(record["schema"]=="P196_NATIVE59_CANONICAL_ORIGINAL_DISPOSITIONS_V1" and
            record["status"]=="ROOT_ACCEPTED_ORIGINAL59_RECONCILED_NO_REPLAY" and
            record["original_run"]==NATIVE59_ORIGINAL_RUN and
            record["original_job"]==NATIVE59_ORIGINAL_JOB and
            record["original_head"]==NATIVE59_ORIGINAL_HEAD and record["attempt"]==1 and
            record["adoption_authorized"] is True and record["root_adoption_required"] is False,
            "Exact canonical Original59 evidence and Root adoption authority")
    require(record["controller"]=={"git_blob":NATIVE59_ORIGINAL_CONTROLLER_PIN["git_blob"]} and
            record["manifest"]=={"git_blob":NATIVE59_ORIGINAL_MANIFEST_PIN["git_blob"]} and
            record["provider_source_invocations"]==0 and record["source_invocations"]==25 and
            record["physical_evidence_commit"]==NATIVE59_EVIDENCE_COMMIT and
            record["evidence_root"]==NATIVE59_EVIDENCE_ROOT and
            record["verification"]==NATIVE59_RECONCILIATION_PIN and
            record["independent_peer"]==NATIVE59_INDEPENDENT_PEER_PIN and
            record["independent_review"]==NATIVE59_INDEPENDENT_REVIEW_PIN and
            record["source_evidence"]==NATIVE59_SOURCE_EVIDENCE_PIN and
            record["accepted_registry_after"]==NATIVE60_REGISTRY_PIN and
            record["consumption_after"]==NATIVE60_CUMULATIVE_PIN and record["p196"]=="OPEN",
            "Original59 binds its exact controller, manifest, canonical authority and current global barrier")
    canonical_counts=record["counts"]
    require(canonical_counts=={
        "selected":74,"pass":16,"rejected":9,"timeout":0,"uninvoked":49,
        "consumed":25,"unknown":0,"clean_audits":85,"accepted_before":1022,
        "accepted_after":1038,"consumed_before":683,"consumed_after_native":708,
        "consumed_after_global":710,"new_object_bytes":21772992} and
        all(type(value) is int for value in canonical_counts.values()),
        "Native59 consumption683 plus25 remains distinct from the two separate Stock3/Stock4 entries")
    counts={
        "selected_count":74,"consumed_count":25,"consumed_complete_count":25,
        "consumed_unknown_count":0,"unentered_count":49,"blocked_count":49,
        "unreached_count":0,"pass_count":16,"rejected_count":9,"timeout_count":0,
        "ordered_clean_audit_count":85,"adopted_pass_count":16,
        "new_object_bytes":21772992,"accepted_after":1038,
        "provider_raw_bytes":668678032,"cumulative_consumed_count":708}
    require(counts["provider_raw_bytes"]==
                sum(row["object"]["bytes"] for row in registry1022)+counts["new_object_bytes"] and
            counts["accepted_after"]==len(registry1022)+counts["adopted_pass_count"] and
            len(registry1022)==1022 and len(consumed683)==683,
            "Original59 exact prior accepted cone and historical consumption count")
    controller_raw=get_blob(NATIVE59_ORIGINAL_CONTROLLER_PIN)
    manifest_raw=get_blob(NATIVE59_ORIGINAL_MANIFEST_PIN)
    require(json.loads(manifest_raw)==previous and previous["providers"]==registry1022 and
            previous["provider_count"]==len(registry1022)==1022 and
            previous["provider_raw_bytes"]==sum(row["object"]["bytes"] for row in registry1022) and
            [x["source"]["git_blob"] for x in previous["subjects"]]==NATIVE59_TARGETS and
            len(previous["subjects"])==74,
            "Historical59 validation uses its exact archived74-source manifest")
    index_raw=get_blob(NATIVE59_FILE_INDEX_PIN);index=json.loads(index_raw)
    require(record["file_index"]==NATIVE59_FILE_INDEX_PIN and
            index["schema"]=="p196.evidence-file-sha-index.v1" and
            index["root"]==NATIVE59_EVIDENCE_ROOT==record["evidence_root"] and
            index["artifact_zip_downloaded"] is True and isinstance(index["files"],list),
            "Canonical Original59 complete ZIP file index")
    files={x["path"]:x for x in index["files"]}
    require(index["file_count"]==len(index["files"])==len(files)==1413 and
            all(isinstance(path,str) and path and not path.startswith("/") and
                "\\" not in path and not any(ord(c)<32 for c in path) and
                all(part and part not in (".","..") and ":" not in part and
                    part.lower()!=".git" for part in path.split("/"))
                for path in files),
            "Unique safe complete original file paths")
    original_paths={path for path in files if path.startswith("originals/")}
    require(len(original_paths)==index["original_file_count"]==1405 and
            sum(files[path]["bytes"] for path in original_paths)==
                index["original_uncompressed_bytes"]==105198272,
            "Every Original59 file and expanded byte is accounted")
    paths={"manifest":"originals/RESTORE_MANIFEST.json","batch":"originals/BATCH_RECEIPT.json",
           "restore":"originals/RESTORE_RECEIPT.json","authorization":"originals/AUTHORIZATION.json",
           "previous_ledger":"originals/CUMULATIVE_CONSUMPTION.json",
           "source_prefix":"originals/source_"}
    require(all(path in files for path in
            (paths["manifest"],paths["batch"],paths["restore"],paths["authorization"],
             paths["previous_ledger"],"originals/RUNTIME.json","originals/OFFICIAL_SDK_IMPORTS.json",
             "originals/OFFLINE_HISTORY_OBSERVATION.json")),
            "Original59 manifest, batch, runtime, SDK, restore, ledger and authorization are present")
    require(pin_of(files[paths["manifest"]])==NATIVE59_ORIGINAL_MANIFEST_PIN and
            pin_of(files[paths["batch"]])==record["batch"]==NATIVE59_ORIGINAL_BATCH_PIN and
            pin_of(files[paths["restore"]])==NATIVE59_ORIGINAL_INPUTS["restore"] and
            pin_of(files["originals/OFFICIAL_SDK_IMPORTS.json"])==NATIVE59_ORIGINAL_INPUTS["sdk"] and
            pin_of(files[paths["previous_ledger"]])==NATIVE59_CUMULATIVE_PIN and
            pin_of(files[paths["authorization"]])==NATIVE59_ORIGINAL_AUTHORIZATION_PIN and
            pin_of(files["originals/OFFLINE_HISTORY_OBSERVATION.json"])==NATIVE59_ORIGINAL_OBSERVATION_PIN,
            "Exact indexed Original59 control identities; Git-only canonical references are joined to full pins")
    get_blob(files["originals/RUNTIME.json"]);get_blob(NATIVE59_ORIGINAL_INPUTS["sdk"])
    metadata_paths=["metadata/native_job.json","metadata/native_job_normalized.json",
                    "metadata/native_run.json","metadata/original_artifact.json",
                    "metadata/recovery_activation.json"]
    require(all(path in files for path in metadata_paths),"All five authenticated recovery metadata files")
    for path in metadata_paths:
        require(pin_of(files[path])==NATIVE59_ORIGINAL_INPUTS[path],
                "Exact authenticated Original59 recovery metadata identity")
        get_blob(files[path])
    require(record["terminal"]=={"status":"completed","conclusion":"failure"},
            "Canonical terminal summary remains joined to raw run and raw job metadata")
    run=json.loads(get_blob(files["metadata/native_run.json"]))
    required_run={"id":NATIVE59_ORIGINAL_RUN,"run_number":59,"run_attempt":1,
        "head_sha":NATIVE59_ORIGINAL_HEAD,"head_branch":CURRENT_NATIVE_BRANCH,"event":"push",
        "workflow_id":472486473,"status":"completed","conclusion":"failure",
        "path":".github/workflows/"+WORKFLOW}
    require(all(run.get(k)==v for k,v in required_run.items()),"Exact terminal Original59 run")
    job=json.loads(get_blob(files["metadata/native_job.json"]))
    require(job["id"]==NATIVE59_ORIGINAL_JOB and job["run_id"]==NATIVE59_ORIGINAL_RUN and
            job["name"]=="originals" and job["status"]=="completed" and job["conclusion"]=="failure" and
            job["head_sha"]==NATIVE59_ORIGINAL_HEAD and job["run_attempt"]==1,
            "Exact raw terminal Original59 job")
    normalized_job=json.loads(get_blob(files["metadata/native_job_normalized.json"]))
    require(normalized_job=={key:job[key] for key in
            ("id","name","status","conclusion","run_id","steps")},
            "Normalized job retains the exact raw original fields")
    artifact=json.loads(get_blob(files["metadata/original_artifact.json"]))
    zip_pin=pin_of(record["artifact"])
    require(artifact["id"]==record["artifact"]["id"]==NATIVE59_ORIGINAL_ARTIFACT_ID and
            artifact["name"]=="p196-494839-native311-"+str(NATIVE59_ORIGINAL_RUN)+"-1" and
            artifact["size_in_bytes"]==zip_pin["bytes"]==NATIVE59_ORIGINAL_ARTIFACT_BYTES and
            artifact["digest"]=="sha256:"+zip_pin["sha256"] and
            zip_pin["sha256"]==NATIVE59_ORIGINAL_ARTIFACT_SHA256 and
            artifact["workflow_run"]["id"]==NATIVE59_ORIGINAL_RUN and
            artifact["workflow_run"]["head_sha"]==NATIVE59_ORIGINAL_HEAD,
            "Original59 artifact identity, size, digest and run")
    publication=json.loads(get_blob(NATIVE59_IMMUTABLE_PUBLICATION_PIN))
    require(record["immutable_publication"]==NATIVE59_IMMUTABLE_PUBLICATION_PIN and
            publication["schema"]=="P196_NATIVE59_IMMUTABLE_EVIDENCE_PUBLICATION_V1" and
            publication["status"]=="EXACT_BYTES_PUBLISHED_NO_SOURCE_ADOPTION" and
            publication["native_run"]==NATIVE59_ORIGINAL_RUN and
            publication["native_job"]==NATIVE59_ORIGINAL_JOB and
            publication["native_head"]==NATIVE59_ORIGINAL_HEAD and
            publication["artifact_id"]==NATIVE59_ORIGINAL_ARTIFACT_ID and
            publication["complete_file_index"]==NATIVE59_FILE_INDEX_PIN and
            publication["whole_original_zip"]==zip_pin and
            publication["all_original_bytes_preserved_in_published_zip"] is True and
            publication["compiler_or_provider_invocations"]==publication["git_ref_updates"]==
                publication["issue_or_comment_writes"]==0 and
            publication["automatic_retry"] is False and publication["original_batch_synthesized"] is False,
            "Evidence-only immutable publication is not a source replay or adoption")
    published={row["path"]:row for row in publication["published_files"]}
    zip_only={row["path"]:row for row in publication["zip_only_files"]}
    require(len(published)==len(publication["published_files"])==publication["published_file_count"]==441 and
            len(zip_only)==len(publication["zip_only_files"])==publication["zip_only_file_count"]==973 and
            not set(published)&set(zip_only) and
            set(published)|set(zip_only)==set(files)|{"FILE_INDEX.json"} and
            all(row["published_git_blob"]==row["git_blob"] for row in published.values()),
            "Every original/index file has exact immutable or complete-ZIP custody")
    for path,row in {**zip_only,**published}.items():
        require(pin_of(row)==(NATIVE59_FILE_INDEX_PIN if path=="FILE_INDEX.json" else pin_of(files[path])),
                "Publication and complete index identities agree")
    archive_path="original_artifact.zip"
    require(archive_path in files and pin_of(files[archive_path])==zip_pin,
            "Original ZIP bytes bind the artifact digest")
    if publication["all_original_bytes_preserved_in_published_zip"]:
        archive=get_blob(files[archive_path]);seen=set();members=set();total=0
        with zipfile.ZipFile(io.BytesIO(archive),"r") as zipped:
            entries=zipped.infolist()
            require(0<len(entries)<=10000,"Bounded original59 ZIP entry count")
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
                check(zipped.read(entry),files[path],"Original59 ZIP member")
                members.add(path)
        require(members==original_paths and total==index["original_uncompressed_bytes"],
                "Complete ZIP original set; absence is never inferred from console omission")
    authorization=json.loads(get_blob(NATIVE59_ORIGINAL_AUTHORIZATION_PIN))
    require(authorization["owner"]=="/root" and authorization["targets"]==NATIVE59_TARGETS and
            authorization["head"]==NATIVE59_ORIGINAL_HEAD and
            authorization["plan_parent"]==NATIVE59_ORIGINAL_STAGE and
            authorization["run_id"]==str(NATIVE59_ORIGINAL_RUN) and
            authorization["manifest_sha256"]==NATIVE59_ORIGINAL_MANIFEST_PIN["sha256"] and
            authorization["selection_pin"]==NATIVE59_SELECTION_PIN and
            authorization["continuation_pin"]==NATIVE59_CONTINUATION_PIN and
            authorization["accepted_provider_count"]==1022 and
            authorization["cumulative_consumed_count"]==683 and
            authorization["accepted_provider_invocations"]==0 and
            authorization["previous_original_run"]==NATIVE58_ORIGINAL_RUN and
            authorization["previous_original_job"]==NATIVE58_ORIGINAL_JOB and
            authorization["native58_record"]==NATIVE58_RECORD_PIN and
            authorization["native58_adoption"]==NATIVE59_ADOPTION_PIN and
            authorization["current_cumulative_consumption"]==NATIVE59_CUMULATIVE_PIN,
            "Original59 authorization retains exact frozen controls and complete Original58 history")
    observation=json.loads(get_blob(NATIVE59_ORIGINAL_OBSERVATION_PIN))
    require(observation["controller"]==NATIVE59_ORIGINAL_CONTROLLER_PIN and
            observation["manifest_sha256"]==NATIVE59_ORIGINAL_MANIFEST_PIN["sha256"],
            "The archived observation pins the exact executed59 controller")
    prior_ledger_raw=get_blob(NATIVE59_CUMULATIVE_PIN)
    check(prior_ledger_raw,files[paths["previous_ledger"]],
          "Original59 retained the exact historical683 source barrier")
    prior_ledger=json.loads(prior_ledger_raw)
    require(len(prior_ledger["consumed_source_ids"])==len(set(prior_ledger["consumed_source_ids"]))==683 and
            set(prior_ledger["consumed_source_ids"])==set(consumed683),
            "Historical683 consumption is independently joined")
    restore=json.loads(get_blob(NATIVE59_ORIGINAL_INPUTS["restore"]))
    require(restore=={"status":"EXACT_ACCEPTED_COPIES","accepted_compiler_invocations":0,
                    "accepted_kernel_replays":0,
                    "objects":[{"module":row["module"],"source":row["source"],"object":row["object"],
                                "mode":"0444","provider":row["provider"]["kind"]}
                               for row in registry1022]},
            "Original59 restored all1022 exact accepted copies without replay")
    pattern=re.compile(re.escape(paths["source_prefix"])+r"(\d+)/(.*)")
    source_paths={}
    for path in original_paths:
        match=pattern.fullmatch(path)
        if match:
            i=int(match.group(1))
            require(0<=i<74 and str(i)==match.group(1),"No unselected or aliased source directory")
            source_paths.setdefault(i,set()).add(path)
    rows=[];complete=[];blocked=[];passed=[];installed=[];consumed59=[];unknown=[]
    available={x["module"] for x in registry1022}|set(OFFICIAL_SDK_MODULES)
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
                "Every original59 source file has an explicit known role")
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
                    "Exact original59 blocked record and dependency state")
            blocked.append(item)
            row.update(classification="EXPLICIT_UNINVOKED",raw_status=item["status"],
                       missing_modules=missing,invocations=0,receipt=None)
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
                "Consumed original59 follows exact sequential dependency state")
        check(get_blob(files[source_path]),target["source"],"Exact consumed original59 source")
        marker=json.loads(get_blob(files[marker_path]))
        require(marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and marker["target"]==target and
                marker["limits"]==previous["limits"] and marker["reentry_allowed"] is False and
                marker["unknown_outcome_requires_preservation"] is True and
                isinstance(marker["command"],list) and len(marker["command"])==6 and
                marker["command"][1:4]==["-j","1","-o"] and
                marker["command"][-1]==target["relative_source"],
                "Exact original59 consume-before-process identity")
        consumed59.append(target["source"]["git_blob"])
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
                "Exact complete original59 receipt and unchanged limits")
        stdout=get_blob(files[stdout_path]);stderr=get_blob(files[stderr_path])
        check(stdout,result["stdout"],"Original59 stdout")
        check(stderr,result["stderr"],"Original59 stderr")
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
            require(audits(stdout.decode("utf-8"),target["audits"])==result["printed_axioms"],
                    "Exact original59 clean ordered axiom reports")
            if installed_path in observed:
                installed_record=json.loads(get_blob(files[installed_path]))
                require(installed_record=={"module":target["module"],"source":target["source"],
                        "object":result["candidate_object"],"audits":result["printed_axioms"],
                        "mode":"0444","accepted_provider_invocations":0},
                        "Exact original59 installed supplier")
                installed.append(installed_record);available.add(target["module"])
            else:
                stopped=True
            passed.append((i,target,result,files[receipt_path],files[object_path]))
            row.update(invocations=1,ordered_audits=result["printed_axioms"],
                       object=result["candidate_object"])
        else:
            require(result["adoptable_object"] is False and installed_path not in observed,
                    "Rejected or timed-out originals are never installed or adopted")
            row.update(invocations=1,exit_code=result["exit_code"],stderr_text=stderr.decode("utf-8"))
        complete.append(result)
        row.update(classification="CONSUMED_COMPLETE",raw_status=result["status"],
                   receipt=pin_of(files[receipt_path]))
        rows.append(row)
    actual_counts={
        "selected_count":74,"consumed_count":len(consumed59),
        "consumed_complete_count":len(complete),"consumed_unknown_count":len(unknown),
        "unentered_count":sum(x["classification"] in ("UNENTERED","EXPLICIT_UNINVOKED") for x in rows),
        "blocked_count":len(blocked),
        "unreached_count":sum(x["classification"]=="UNENTERED" and x["raw_status"] is None for x in rows),
        "pass_count":len(passed),
        "rejected_count":sum(x["status"]=="REJECTED" for x in complete),
        "timeout_count":sum(x["status"]=="TIMEOUT" for x in complete),
        "ordered_clean_audit_count":sum(len(x[2]["printed_axioms"]) for x in passed)}
    require(all(counts[key]==value for key,value in actual_counts.items()) and
            record["dispositions"]==rows and record["source_invocations"]==len(consumed59) and
            len(set(consumed59))==len(consumed59) and not set(consumed59)&set(consumed683) and
            not unknown and not stopped and actual_counts["unreached_count"]==0,
            "All74 Original59 dispositions follow exact individual original records")
    batch_raw=get_blob(record["batch"]);batch=json.loads(batch_raw)
    require(batch=={"results":complete,"selected_source_count":74,
                    "uninvoked":[x["source"]["git_blob"] for x in blocked],"blocked":blocked,
                    "installed_new_suppliers":installed,"accepted_provider_invocations":0,
                    "automatic_reentry_allowed":False},
            "Original BATCH equals its original receipts; no synthesized batch is accepted")
    require(record["new_objects"]==[
                {"index":i,"module":target["module"],"source":target["source"],
                 "object":result["candidate_object"],"receipt":pin_of(receipt),
                 "printed_axioms":result["printed_axioms"]}
                 for i,target,result,receipt,object_pin in passed],
            "The Root record retains every exact PASS object and clean ordered report")
    adoption_raw=get_blob(NATIVE60_ADOPTION_PIN);adoption=json.loads(adoption_raw)
    require(adoption["schema"]=="P196_NATIVE59_ROOT_OBJECT_ADOPTION_V1" and
            adoption["status"]=="ROOT_ACCEPTED_ORIGINAL59_OBJECTS_NO_REPLAY" and
            adoption["record"]==NATIVE59_RECORD_PIN and
            adoption["original_run"]==NATIVE59_ORIGINAL_RUN and
            adoption["original_job"]==NATIVE59_ORIGINAL_JOB and
            adoption["original_head"]==NATIVE59_ORIGINAL_HEAD and adoption["attempt"]==1 and
            adoption["counts"]==canonical_counts and
            adoption["accepted_registry_before"]=={"git_blob":NATIVE59_REGISTRY_PIN["git_blob"],"count":1022} and
            adoption["accepted_registry_after"]==NATIVE60_REGISTRY_PIN and
            adoption["consumption_before"]=={"git_blob":NATIVE59_CUMULATIVE_PIN["git_blob"],"count":683} and
            adoption["consumption_after_native"]==NATIVE59_TERMINAL_CUMULATIVE_PIN and
            adoption["consumption_after"]==NATIVE60_CUMULATIVE_PIN and
            adoption["adoption_authorized"] is True and adoption["root_adoption_required"] is False and
            adoption["verification"]==record["verification"]==NATIVE59_RECONCILIATION_PIN and
            adoption["independent_peer"]==record["independent_peer"]==NATIVE59_INDEPENDENT_PEER_PIN and
            adoption["physical_evidence_commit"]==record["physical_evidence_commit"]==NATIVE59_EVIDENCE_COMMIT and
            adoption["physical_evidence_root"]==record["evidence_root"] and
            adoption["accepted_prior_records_unchanged"] is True and
            adoption["consumption_prior_order_unchanged"] is True and
            adoption["uninvoked_source_ids_not_consumed"] is True and
            adoption["all_rejected_source_ids_consumed"] is True and adoption["p196"]=="OPEN",
            "Canonical Root adoption preserves the exact Native59 result and separate708/710 ledgers")
    verification=json.loads(get_blob(NATIVE59_RECONCILIATION_PIN))
    require(verification["schema"]=="P196_ROOT_ORIGINAL59_ACCEPTANCE_CHECKS_V1" and
            verification["findings"]==[] and
            verification["checks"]==len(verification["details"])==806 and
            all(check_row["ok"] is True for check_row in verification["details"]) and
            verification["summary"]=={"pass":16,"rejected":9,"uninvoked":49,
                "clean_audits":85,"registry":1038,"consumption":708},
            "Root receipt reconciliation matches independently reconstructed original dispositions")
    get_blob(NATIVE59_INDEPENDENT_PEER_PIN)
    get_blob(NATIVE59_INDEPENDENT_REVIEW_PIN)
    get_blob(NATIVE59_SOURCE_EVIDENCE_PIN)
    require(isinstance(adoption["adoptions"],list),"All sixteen rich adoption rows remain explicit")
    adopted_indices=[row["index"] for row in adoption["adoptions"]]
    require(all(type(i) is int for i in adopted_indices) and
            adopted_indices==sorted(set(adopted_indices)) and
            set(adopted_indices)=={x[0] for x in passed} and
            len(adopted_indices)==counts["adopted_pass_count"] and
            adopted_indices==[0,1,2,4,5,6,7,17,23,25,30,40,41,53,71,73],
            "Only the sixteen complete Original59 PASS sources become project providers")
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
                "original_run":NATIVE59_ORIGINAL_RUN,"original_job":NATIVE59_ORIGINAL_JOB}}
        expected_adoptions.append({"index":i,"module":target["module"],"source":target["source"],
            "object":result["candidate_object"],"provider":expected_provider,
            "original_receipt":pin_of(receipt),
            "source_consumed":pin_of(files[source_prefix+"SOURCE_CONSUMED.json"]),
            "installed_supplier":pin_of(files[source_prefix+"INSTALLED_SUPPLIER.json"]),
            "stdout":pin_of(files[source_prefix+"STDOUT.txt"]),
            "stderr":pin_of(files[source_prefix+"STDERR.txt"]),"audits":result["printed_axioms"]})
    require(adoption["adoptions"]==expected_adoptions and len(adopted)==len(passed)==16,
            "Every rich adoption field derives from exact original receipt and installed supplier")
    registry_raw=get_blob(NATIVE60_REGISTRY_PIN);registry=json.loads(registry_raw)
    require(isinstance(registry,list) and len(registry)==counts["accepted_after"] and
            registry==registry1022+[row["provider"] for row in expected_adoptions] and
            m["providers"]==registry and m["provider_count"]==len(registry)==NATIVE60_PROVIDER_COUNT,
            "All1022 old provider rows and the exact16 additions retain their order")
    current={x["module"]:x for x in registry};old={x["module"]:x for x in registry1022}
    require(len(current)==len(registry) and len(old)==1022 and
            all(current.get(name)==row for name,row in old.items()) and
            set(current)-set(old)=={target["module"] for _,target,_,_,_ in adopted},
            "All1022 old provider records unchanged; only exact adopted Original59 additions")
    for _,target,result,receipt,object_pin in adopted:
        row=current[target["module"]];provider=row["provider"]
        require(row["source"]==target["source"] and row["imports"]==target["imports"] and
                row["object"]==result["candidate_object"] and
                row["destination"]==target["module"].replace(".","/")+".olean" and
                provider["kind"]=="direct_authenticated_git_blob" and
                provider["receipt_mode"]=="native" and
                provider["adoptable_object_required"] is True and
                provider["original_run"]==NATIVE59_ORIGINAL_RUN and
                provider["original_job"]==NATIVE59_ORIGINAL_JOB and
                all(provider["receipt"][key]==receipt[key] and
                    provider["object_blob"][key]==object_pin[key]
                    for key in ("git_blob","bytes","sha256")),
                "Exact raw Original59 receipt/object provenance for every provider addition")
        check(get_blob(provider["object_blob"]),result["candidate_object"],"Adopted Original59 object")
    require(counts["new_object_bytes"]==adoption["counts"]["new_object_bytes"]==
                sum(result["candidate_object"]["bytes"] for _,_,result,_,_ in adopted) and
            counts["provider_raw_bytes"]==m["provider_raw_bytes"]==
                sum(row["object"]["bytes"] for row in registry),
            "Exact adopted raw object byte totals")
    require(all(m[key]==previous[key] for key in
                ("runtime","partial_artifact","stdlib_provider","limits","legacy_checkout_archive")),
            "Runtime, accepted archive transport, SDK and proof budgets unchanged")
    require(adoption["provider_raw_bytes_before"]==sum(row["object"]["bytes"] for row in registry1022)==646905040 and
            adoption["provider_raw_bytes_after"]==sum(row["object"]["bytes"] for row in registry)==668678032,
            "Exact old and new project-provider byte totals")
    native_ledger_raw=get_blob(NATIVE59_TERMINAL_CUMULATIVE_PIN)
    native_ledger=json.loads(native_ledger_raw)
    expected_native_ledger={
        "schema":"P196_ORIGINAL59_NATIVE_CONSUMPTION_DELTA_PROPOSAL_V1",
        "status":"PROPOSAL_NOT_CANONICAL","basis":NATIVE59_CUMULATIVE_PIN,
        "original_run":NATIVE59_ORIGINAL_RUN,"count":708,"prior_count":683,
        "added_count":25,"additions":consumed59,
        "consumed_source_ids":prior_ledger["consumed_source_ids"]+consumed59,
        "qualification":"Native59 exact frozen basis683 plus25 newly invoked identities. Later Stock3/Stock4 identities require a separate Root-owned merge; this is not a current global-ledger claim."}
    require(native_ledger==expected_native_ledger and
            len(native_ledger["consumed_source_ids"])==len(set(native_ledger["consumed_source_ids"]))==708,
            "Root-adopted native708 basis preserves its exact historical proposal annotation and all25 original entries")
    stock_sources=[];stock_records=[]
    for stock_pin,expected_source,expected_status in zip(
            [NATIVE60_STOCK3_RECORD_PIN,NATIVE60_STOCK4_RECORD_PIN],
            NATIVE60_STOCK_CONSUMED_IDS,("REJECTED","PASS")):
        stock_raw=get_blob(stock_pin);stock_record=json.loads(stock_raw)
        marker=json.loads(get_blob(stock_record["consumed_marker"]))
        receipt=json.loads(get_blob(stock_record["receipt"]))
        require(stock_record["source"]["git_blob"]==expected_source and
                stock_record["source_reentry_allowed"] is False and stock_record["run_attempt"]==1 and
                marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                marker["target"]["source"]==receipt["source"]==stock_record["source"] and
                marker["target"]["imports"]==["Lean"] and
                marker["target"]["module"]==receipt["module"] and
                marker["run_id"]==stock_record["run_id"] and marker["head"]==stock_record["head"] and
                marker["run_attempt"]==1 and marker["automatic_retry_allowed"] is False and
                marker["unknown_outcome_requires_preservation"] is True and
                marker["result_class"]==receipt["result_class"]==
                    "STOCK_LEAN_SOURCE_AND_AXIOM_VERIFICATION_ONLY" and
                marker["limits"]==receipt["limits"]==previous["limits"] and
                marker["command"]==receipt["command"] and
                len(marker["command"])==6 and marker["command"][1:4]==["-j","1","-o"] and
                marker["command"][-1]==marker["target"]["relative_source"] and
                receipt["schema"]=="P196_SEPARATE_STD_ORIGINAL_V1" and
                receipt["status"]==expected_status and
                receipt["original_invocations"]==1 and
                receipt["accepted_provider_invocations"]==receipt["project_provider_restorations"]==0 and
                receipt["separate_replay_or_imported_type_acceptance"] is False,
                "Exact separate Stock3/Stock4 consume-before-process records justify only two added consumption IDs")
        stock_stdout=get_blob(stock_record["stdout"]);stock_stderr=get_blob(stock_record["stderr"])
        check(stock_stdout,receipt["stdout"],"Separate stock original stdout")
        check(stock_stderr,receipt["stderr"],"Separate stock original stderr")
        if expected_status=="REJECTED":
            require(stock_record["schema"]=="P196_ROOT494839_STD3_COMPLETE_REJECTED_ORIGINAL_V1" and
                    stock_record["status"]=="REJECTED_MEASURED_OUT_OF_MEMORY" and
                    stock_record["scope"]=="STOCK_LEAN_SOURCE_AND_AXIOM_VERIFICATION_ONLY" and
                    stock_record["native59_frozen_683_modified"] is False and
                    stock_record["canonical_project_registry_count"]==1022 and
                    stock_record["accepted"] is False and stock_record["object"] is None and
                    receipt["exit_code"]==stock_record["actual_exit"]==1 and
                    receipt["adoptable_within_stock_scope"] is False and
                    stock_record["ordered_axiom_reports"]==[] and "candidate_object" not in receipt,
                    "Stock3 resource rejection remains consumed and is not an accepted project supplier")
        else:
            require(stock_record["schema"]=="P196_ROOT494839_STD4_COMPLETE_ACCEPTED_STOCK_ORIGINAL_V1" and
                    stock_record["status"]=="PASS_STOCK_SOURCE_AND_AXIOM_SCOPE" and
                    stock_record["accepted_within_stock_scope"] is True and
                    stock_record["project_registry_promotion"] is False and
                    stock_record["same_object_replay_or_imported_type_audit"] is False and
                    stock_record["original_source35ab_remains_consumed"] is True and
                    stock_record["original_failure_record"]==NATIVE60_STOCK3_RECORD_PIN["git_blob"] and
                    receipt["exit_code"]==0 and receipt["adoptable_within_stock_scope"] is True and
                    receipt["candidate_object"]==stock_record["object"] and
                    receipt["printed_axioms"]==stock_record["ordered_axiom_reports"]==
                        audits(stock_stdout.decode("utf-8"),marker["target"]["audits"]),
                    "Stock4 clean original reports stay within stock scope without project promotion")
        stock_sources.append(expected_source);stock_records.append(stock_raw)
    require(stock_sources==["35ab02b75ea18b46ba0f939174518c887eaa3151",
                            "ca6c3b8753b26d0509ce14e23103ba21fa4f18c2"] and
            len(set(stock_sources))==2 and
            not set(stock_sources)&set(native_ledger["consumed_source_ids"]) and
            not set(stock_sources)&{row["source"]["git_blob"] for row in registry},
            "Separate Stock3/Stock4 source identities are fresh to native708 and absent from project1038")
    stock3_ledger=json.loads(get_blob(NATIVE60_STOCK3_CUMULATIVE_PIN))
    require(stock3_ledger["count"]==684 and
            stock3_ledger["consumed_source_ids"]==prior_ledger["consumed_source_ids"]+stock_sources[:1],
            "Historical stock684 snapshot preserves the frozen native683 order")
    stock_snapshot_raw=get_blob(NATIVE60_STOCK_SNAPSHOT_PIN)
    stock_snapshot=json.loads(stock_snapshot_raw)
    require(stock_snapshot["schema"]=="P196_ROOT494839_STOCK_OVERLAY_CONSUMPTION_V1" and
            stock_snapshot["status"]=="KNOWN_STOCK_APPEND_PENDING_NATIVE59_RECONCILIATION" and
            stock_snapshot["consumed_source_ids"]==prior_ledger["consumed_source_ids"]+stock_sources and
            stock_snapshot["count"]==685 and
            stock_snapshot["basis_previous_ledger"]==NATIVE60_STOCK3_CUMULATIVE_PIN and
            stock_snapshot["std4"]==NATIVE60_STOCK4_RECORD_PIN and
            stock_snapshot["native59_dispositions"]=="UNRESOLVED_ORIGINAL_ARTIFACT_RECOVERY_REQUIRED" and
            stock_snapshot["complete_global_consumption_claim"] is False,
            "Separate685 historical snapshot retains its original unresolved59 annotation")
    ledger_raw=get_blob(NATIVE60_CUMULATIVE_PIN);ledger=json.loads(ledger_raw)
    expected_ledger={
        "schema":"P196_ROOT494839_CONSUMED_SOURCES_V1",
        "status":"CANONICAL_AFTER_ORIGINAL59_AND_STOCK4","count":710,
        "consumed_source_ids":native_ledger["consumed_source_ids"]+stock_sources,
        "basis_native59":NATIVE59_TERMINAL_CUMULATIVE_PIN,
        "basis_native59_prior":{"git_blob":NATIVE59_CUMULATIVE_PIN["git_blob"],"count":683},
        "basis_stock_overlay":NATIVE60_STOCK_SNAPSHOT_PIN,
        "native59":{"original_run":NATIVE59_ORIGINAL_RUN,"original_job":NATIVE59_ORIGINAL_JOB,
                    "added":25,"explicit_uninvoked":49,"unknown":0},
        "stock3":{"source":stock_sources[0],"status":"CONSUMED_REJECTED_OOM",
                  "record":{"git_blob":NATIVE60_STOCK3_RECORD_PIN["git_blob"]}},
        "stock4":{"source":stock_sources[1],"status":"CONSUMED_PASS_STOCK_ONLY",
                  "record":NATIVE60_STOCK4_RECORD_PIN},
        "automatic_reentry_allowed":False}
    consumed=set(ledger["consumed_source_ids"])
    require(ledger==expected_ledger and
            len(ledger["consumed_source_ids"])==len(consumed)==NATIVE60_CONSUMED_COUNT==710 and
            not set(NATIVE60_TARGETS)&consumed and
            not set(NATIVE60_TARGETS)&{row["source"]["git_blob"] for row in registry},
            "Exact global710 merge preserves native708 order and both separate consumed stock identities")
    (OUT/"PREVIOUS_NATIVE59_RECORD.json").write_bytes(get_blob(NATIVE59_RECORD_PIN))
    (OUT/"PREVIOUS_NATIVE59_FILE_INDEX.json").write_bytes(index_raw)
    (OUT/"PREVIOUS_NATIVE59_CONTROLLER.py").write_bytes(controller_raw)
    (OUT/"PREVIOUS_NATIVE59_MANIFEST.json").write_bytes(manifest_raw)
    (OUT/"PREVIOUS_NATIVE59_ORIGINAL_BATCH.json").write_bytes(batch_raw)
    (OUT/"PREVIOUS_NATIVE59_ADOPTION.json").write_bytes(adoption_raw)
    (OUT/"PREVIOUS_NATIVE59_NATIVE_CONSUMPTION.json").write_bytes(native_ledger_raw)
    (OUT/"SEPARATE_STOCK3_RECORD.json").write_bytes(stock_records[0])
    (OUT/"SEPARATE_STOCK4_RECORD.json").write_bytes(stock_records[1])
    (OUT/"SEPARATE_STOCK_CONSUMPTION.json").write_bytes(stock_snapshot_raw)
    (OUT/"CUMULATIVE_CONSUMPTION.json").write_bytes(ledger_raw)
    return rows,registry,consumed

