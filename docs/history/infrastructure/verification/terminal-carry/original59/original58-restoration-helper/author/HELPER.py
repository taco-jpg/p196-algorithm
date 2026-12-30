def original58_terminal_evidence_guard(m,record,previous,registry1006,consumed655):
    import io
    require(record["schema"]=="P196_NATIVE58_ORIGINAL_EVIDENCE_V1" and
            record["status"]=="ORIGINAL_RECONCILED_AND_ROOT_ACCEPTED" and
            record["original_run"]==NATIVE58_ORIGINAL_RUN and
            record["original_job"]==NATIVE58_ORIGINAL_JOB and
            record["original_head"]==NATIVE58_ORIGINAL_HEAD and record["attempt"]==1 and
            record["adoption_authorized"] is True and record["root_adoption_required"] is False,
            "Exact canonical Original58 evidence and Root adoption authority")
    require(record["controller"]==NATIVE58_ORIGINAL_CONTROLLER_PIN and
            record["manifest"]==NATIVE58_ORIGINAL_MANIFEST_PIN and
            record["inputs"]==NATIVE58_ORIGINAL_INPUTS and
            record["provider_source_invocations"]==0 and record["source_invocations"]==26 and
            record["physical_evidence_commit"]==NATIVE58_EVIDENCE_COMMIT and
            record["physical_evidence_root"]=="research/checkpoints/494839-native58-original-evidence" and
            record["root_review"]==NATIVE58_ROOT_VERIFICATION_PIN and
            record["verification"]==NATIVE58_RECONCILIATION_PIN,
            "Original58 uses its exact1006/655 inputs and published terminal custody")
    canonical_counts=record["counts"]
    require(canonical_counts=={
        "selected":73,"pass":16,"rejected":10,"timeout":0,"uninvoked":47,
        "consumed":26,"unknown":0,"clean_audits":90,"accepted_before":1006,
        "accepted_after":1022,"consumed_before":655,"consumed_after":681,
        "new_object_bytes":28633704} and
        all(type(value) is int for value in canonical_counts.values()),
        "Measured Original58 outcomes remain separate from the two Std consumptions")
    counts={
        "selected_count":canonical_counts["selected"],
        "consumed_count":canonical_counts["consumed"],
        "consumed_complete_count":canonical_counts["consumed"]-canonical_counts["unknown"],
        "consumed_unknown_count":canonical_counts["unknown"],
        "unentered_count":canonical_counts["uninvoked"],
        "blocked_count":canonical_counts["uninvoked"],"unreached_count":0,
        "pass_count":canonical_counts["pass"],"rejected_count":canonical_counts["rejected"],
        "timeout_count":canonical_counts["timeout"],
        "ordered_clean_audit_count":canonical_counts["clean_audits"],
        "adopted_pass_count":canonical_counts["pass"],
        "new_object_bytes":canonical_counts["new_object_bytes"],
        "accepted_after":canonical_counts["accepted_after"],
        "provider_raw_bytes":sum(row["object"]["bytes"] for row in registry1006)+canonical_counts["new_object_bytes"],
        "cumulative_consumed_count":655+canonical_counts["consumed"]}
    require(all(type(value) is int and value>=0 for value in counts.values()) and
            counts["consumed_complete_count"]+counts["consumed_unknown_count"]==counts["consumed_count"] and
            counts["consumed_count"]+counts["unentered_count"]==counts["selected_count"] and
            counts["blocked_count"]+counts["unreached_count"]==counts["unentered_count"] and
            counts["pass_count"]+counts["rejected_count"]+counts["timeout_count"]==counts["consumed_complete_count"] and
            counts["accepted_after"]==1006+counts["adopted_pass_count"] and
            counts["cumulative_consumed_count"]==681,
            "Complete, unknown, rejected and explicitly uninvoked dispositions stay distinct")
    controller_raw=get_blob(record["controller"])
    manifest_raw=get_blob(record["manifest"])
    require(json.loads(manifest_raw)==previous and previous["providers"]==registry1006 and
            previous["provider_count"]==len(registry1006)==1006 and
            previous["provider_raw_bytes"]==sum(row["object"]["bytes"] for row in registry1006) and
            [x["source"]["git_blob"] for x in previous["subjects"]]==NATIVE58_TARGETS and
            len(previous["subjects"])==73,
            "Historical58 validation uses the exact archived73-source manifest")
    index_raw=get_blob(record["inputs"]["file_index"]);index=json.loads(index_raw)
    require(index["schema"]=="p196.evidence-file-sha-index.v1" and
            index["root"]==NATIVE58_EVIDENCE_ROOT==record["evidence_root"] and
            index["artifact_zip_downloaded"] is True and isinstance(index["files"],list),
            "Canonical Original58 complete ZIP file index")
    files={x["path"]:x for x in index["files"]}
    require(index["file_count"]==len(index["files"])==len(files)==1385 and
            all(isinstance(path,str) and path and not path.startswith("/") and
                "\\" not in path and not any(ord(c)<32 for c in path) and
                all(part and part not in (".","..") and ":" not in part and
                    part.lower()!=".git" for part in path.split("/"))
                for path in files),
            "Unique safe complete original file paths")
    original_paths={path for path in files if path.startswith("originals/")}
    require(len(original_paths)==index["original_file_count"]==1377 and
            sum(files[path]["bytes"] for path in original_paths)==
                index["original_uncompressed_bytes"]==104048631,
            "Every original58 file and expanded byte is accounted")
    pin_of=lambda row:{key:row[key] for key in ("git_blob","bytes","sha256")}
    paths={"manifest":"originals/RESTORE_MANIFEST.json","batch":"originals/BATCH_RECEIPT.json",
           "restore":"originals/RESTORE_RECEIPT.json","authorization":"originals/AUTHORIZATION.json",
           "previous_ledger":"originals/CUMULATIVE_CONSUMPTION.json",
           "source_prefix":"originals/source_"}
    require(all(path in files for path in
            (paths["manifest"],paths["batch"],paths["restore"],paths["authorization"],
             paths["previous_ledger"],"originals/RUNTIME.json","originals/OFFICIAL_SDK_IMPORTS.json")),
            "Original58 manifest, batch, runtime, SDK, restore, ledger and authorization are present")
    require(pin_of(files[paths["manifest"]])==record["manifest"] and
            pin_of(files[paths["batch"]])==record["batch"]==NATIVE58_ORIGINAL_BATCH_PIN and
            pin_of(files[paths["restore"]])==record["restore"] and
            pin_of(files["originals/OFFICIAL_SDK_IMPORTS.json"])==record["sdk"] and
            pin_of(files[paths["previous_ledger"]])==record["inputs"]["consumption655"]==NATIVE58_CUMULATIVE_PIN and
            pin_of(files[paths["authorization"]])==record["metadata"]["authorization"]==NATIVE58_ORIGINAL_AUTHORIZATION_PIN and
            pin_of(files["originals/OFFLINE_HISTORY_OBSERVATION.json"])==record["metadata"]["observation"],
            "Exact indexed Original58 control identities")
    get_blob(files["originals/RUNTIME.json"]);get_blob(record["sdk"])
    metadata_paths=["metadata/native_job.json","metadata/native_job_normalized.json",
                    "metadata/native_run.json","metadata/original_artifact.json",
                    "metadata/recovery_activation.json"]
    require(all(path in files for path in metadata_paths),"All five authenticated recovery metadata files")
    for path in metadata_paths:get_blob(files[path])
    require(record["metadata"]["run"]==pin_of(files["metadata/native_run.json"]) and
            record["metadata"]["job"]==pin_of(files["metadata/native_job.json"]) and
            record["metadata"]["artifact"]==pin_of(files["metadata/original_artifact.json"]) and
            record["terminal"]=={"run_status":"completed","run_conclusion":"failure",
                                "job_status":"completed","job_conclusion":"failure"},
            "Raw terminal metadata is not replaced by a normalized or inferred outcome")
    run=json.loads(get_blob(record["metadata"]["run"]))
    required_run={"id":NATIVE58_ORIGINAL_RUN,"run_number":58,"run_attempt":1,
        "head_sha":NATIVE58_ORIGINAL_HEAD,"head_branch":CURRENT_NATIVE_BRANCH,"event":"push",
        "workflow_id":472486473,"status":"completed","conclusion":"failure",
        "path":".github/workflows/"+WORKFLOW}
    require(all(run.get(k)==v for k,v in required_run.items()),"Exact terminal original58 run")
    job=json.loads(get_blob(record["metadata"]["job"]))
    require(job["id"]==NATIVE58_ORIGINAL_JOB and job["run_id"]==NATIVE58_ORIGINAL_RUN and
            job["name"]=="originals" and job["status"]=="completed" and job["conclusion"]=="failure" and
            job["head_sha"]==NATIVE58_ORIGINAL_HEAD and job["run_attempt"]==1,
            "Exact raw terminal original58 job")
    normalized_job=json.loads(get_blob(files["metadata/native_job_normalized.json"]))
    require(normalized_job=={key:job[key] for key in
            ("id","name","status","conclusion","run_id","steps")},
            "Normalized job retains the exact raw original fields")
    artifact=json.loads(get_blob(record["metadata"]["artifact"]))
    require(artifact["id"]==record["artifact"]["id"]==NATIVE58_ORIGINAL_ARTIFACT_ID and
            artifact["name"]==record["artifact"]["name"] and
            artifact["size_in_bytes"]==record["artifact"]["zip"]["bytes"]==NATIVE58_ORIGINAL_ARTIFACT_BYTES and
            artifact["digest"]=="sha256:"+record["artifact"]["zip"]["sha256"] and
            record["artifact"]["zip"]["sha256"]==NATIVE58_ORIGINAL_ARTIFACT_SHA256 and
            artifact["workflow_run"]["id"]==NATIVE58_ORIGINAL_RUN and
            artifact["workflow_run"]["head_sha"]==NATIVE58_ORIGINAL_HEAD,
            "Original58 artifact identity, size, digest and run")
    publication=json.loads(get_blob(NATIVE58_IMMUTABLE_PUBLICATION_PIN))
    require(publication["schema"]=="P196_NATIVE58_IMMUTABLE_EVIDENCE_PUBLICATION_V1" and
            publication["status"]=="EXACT_BYTES_PUBLISHED_NO_SOURCE_ADOPTION" and
            publication["native_run"]==NATIVE58_ORIGINAL_RUN and
            publication["native_job"]==NATIVE58_ORIGINAL_JOB and
            publication["native_head"]==NATIVE58_ORIGINAL_HEAD and
            publication["artifact_id"]==NATIVE58_ORIGINAL_ARTIFACT_ID and
            publication["complete_file_index"]==record["inputs"]["file_index"] and
            publication["whole_original_zip"]==record["artifact"]["zip"] and
            publication["all_original_bytes_preserved_in_published_zip"] is True and
            publication["compiler_or_provider_invocations"]==publication["git_ref_updates"]==
                publication["issue_or_comment_writes"]==0 and
            publication["automatic_retry"] is False and publication["original_batch_synthesized"] is False,
            "Evidence-only immutable publication is not a source replay or adoption")
    published={row["path"]:row for row in publication["published_files"]}
    zip_only={row["path"]:row for row in publication["zip_only_files"]}
    require(len(published)==len(publication["published_files"])==publication["published_file_count"]==429 and
            len(zip_only)==len(publication["zip_only_files"])==publication["zip_only_file_count"]==957 and
            not set(published)&set(zip_only) and
            set(published)|set(zip_only)==set(files)|{"FILE_INDEX.json"} and
            all(row["published_git_blob"]==row["git_blob"] for row in published.values()),
            "Every original/index file has exact immutable or complete-ZIP custody")
    for path,row in {**zip_only,**published}.items():
        require(pin_of(row)==(record["inputs"]["file_index"] if path=="FILE_INDEX.json" else pin_of(files[path])),
                "Publication and complete index identities agree")
    archive_path="original_artifact.zip"
    require(archive_path in files and pin_of(files[archive_path])==record["artifact"]["zip"],
            "Original ZIP bytes bind the artifact digest")
    if publication["all_original_bytes_preserved_in_published_zip"]:
        archive=get_blob(files[archive_path]);seen=set();members=set();total=0
        with zipfile.ZipFile(io.BytesIO(archive),"r") as zipped:
            entries=zipped.infolist()
            require(0<len(entries)<=10000,"Bounded original58 ZIP entry count")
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
                check(zipped.read(entry),files[path],"Original58 ZIP member")
                members.add(path)
        require(members==original_paths and total==index["original_uncompressed_bytes"],
                "Complete ZIP original set; absence is never inferred from console omission")
    authorization=json.loads(get_blob(NATIVE58_ORIGINAL_AUTHORIZATION_PIN))
    require(authorization["owner"]=="/root" and authorization["targets"]==NATIVE58_TARGETS and
            authorization["head"]==NATIVE58_ORIGINAL_HEAD and
            authorization["plan_parent"]==NATIVE58_ORIGINAL_STAGE and
            authorization["run_id"]==str(NATIVE58_ORIGINAL_RUN) and
            authorization["manifest_sha256"]==record["manifest"]["sha256"] and
            authorization["selection_pin"]==NATIVE58_SELECTION_PIN and
            authorization["continuation_pin"]==NATIVE58_CONTINUATION_PIN and
            authorization["accepted_provider_count"]==1006 and
            authorization["cumulative_consumed_count"]==655 and
            authorization["accepted_provider_invocations"]==0 and
            authorization["previous_original_run"]==NATIVE57_ORIGINAL_RUN and
            authorization["previous_original_job"]==NATIVE57_ORIGINAL_JOB and
            authorization["native57_record"]==NATIVE57_RECORD_PIN and
            authorization["native57_adoption"]==NATIVE58_ADOPTION_PIN and
            authorization["current_cumulative_consumption"]==NATIVE58_CUMULATIVE_PIN,
            "Original58 authorization retains exact frozen controls and complete Original57 history")
    observation=json.loads(get_blob(record["metadata"]["observation"]))
    require(observation["controller"]==record["controller"] and
            observation["manifest_sha256"]==record["manifest"]["sha256"],
            "The archived observation pins the exact executed58 controller")
    prior_ledger_raw=get_blob(NATIVE58_CUMULATIVE_PIN)
    check(prior_ledger_raw,files[paths["previous_ledger"]],
          "Original58 retained the exact historical655 source barrier")
    prior_ledger=json.loads(prior_ledger_raw)
    require(len(prior_ledger["consumed_source_ids"])==len(set(prior_ledger["consumed_source_ids"]))==655 and
            set(prior_ledger["consumed_source_ids"])==set(consumed655),
            "Historical655 consumption is independently joined")
    restore=json.loads(get_blob(record["restore"]))
    require(restore=={"status":"EXACT_ACCEPTED_COPIES","accepted_compiler_invocations":0,
                    "accepted_kernel_replays":0,
                    "objects":[{"module":row["module"],"source":row["source"],"object":row["object"],
                                "mode":"0444","provider":row["provider"]["kind"]}
                               for row in registry1006]},
            "Original58 restored all1006 exact accepted copies without replay")
    pattern=re.compile(re.escape(paths["source_prefix"])+r"(\d+)/(.*)")
    source_paths={}
    for path in original_paths:
        match=pattern.fullmatch(path)
        if match:
            i=int(match.group(1))
            require(0<=i<73 and str(i)==match.group(1),"No unselected or aliased source directory")
            source_paths.setdefault(i,set()).add(path)
    rows=[];complete=[];blocked=[];passed=[];installed=[];consumed58=[];unknown=[]
    available={x["module"] for x in registry1006}|set(OFFICIAL_SDK_MODULES)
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
                "Every original58 source file has an explicit known role")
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
                    "Exact original58 blocked record and dependency state")
            blocked.append(item)
            row.update(classification="EXPLICIT_UNINVOKED",raw_status=item["status"],
                       files={},missing_modules=missing)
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
                "Consumed original58 follows exact sequential dependency state")
        check(get_blob(files[source_path]),target["source"],"Exact consumed original58 source")
        marker=json.loads(get_blob(files[marker_path]))
        require(marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and marker["target"]==target and
                marker["limits"]==previous["limits"] and marker["reentry_allowed"] is False and
                marker["unknown_outcome_requires_preservation"] is True and
                isinstance(marker["command"],list) and len(marker["command"])==6 and
                marker["command"][1:4]==["-j","1","-o"] and
                marker["command"][-1]==target["relative_source"],
                "Exact original58 consume-before-process identity")
        consumed58.append(target["source"]["git_blob"])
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
                "Exact complete original58 receipt and unchanged limits")
        stdout=get_blob(files[stdout_path]);stderr=get_blob(files[stderr_path])
        check(stdout,result["stdout"],"Original58 stdout")
        check(stderr,result["stderr"],"Original58 stderr")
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
                    "Exact original58 clean ordered axiom reports")
            if installed_path in observed:
                installed_record=json.loads(get_blob(files[installed_path]))
                require(installed_record=={"module":target["module"],"source":target["source"],
                        "object":result["candidate_object"],"audits":result["printed_axioms"],
                        "mode":"0444","accepted_provider_invocations":0},
                        "Exact original58 installed supplier")
                installed.append(installed_record);available.add(target["module"])
            else:
                stopped=True
            passed.append((i,target,result,files[receipt_path],files[object_path]))
        else:
            require(result["adoptable_object"] is False and installed_path not in observed,
                    "Rejected or timed-out originals are never installed or adopted")
        complete.append(result)
        row.update(classification="CONSUMED_COMPLETE",raw_status=result["status"],
                   receipt=pin_of(files[receipt_path]))
        rows.append(row)
    actual_counts={
        "selected_count":73,"consumed_count":len(consumed58),
        "consumed_complete_count":len(complete),"consumed_unknown_count":len(unknown),
        "unentered_count":sum(x["classification"] in ("UNENTERED","EXPLICIT_UNINVOKED") for x in rows),
        "blocked_count":len(blocked),
        "unreached_count":sum(x["classification"]=="UNENTERED" and x["raw_status"] is None for x in rows),
        "pass_count":len(passed),
        "rejected_count":sum(x["status"]=="REJECTED" for x in complete),
        "timeout_count":sum(x["status"]=="TIMEOUT" for x in complete),
        "ordered_clean_audit_count":sum(len(x[2]["printed_axioms"]) for x in passed)}
    require(all(counts[key]==value for key,value in actual_counts.items()) and
            record["dispositions"]==rows and record["source_invocations"]==len(consumed58) and
            len(set(consumed58))==len(consumed58) and not set(consumed58)&set(consumed655) and
            not unknown and not stopped and actual_counts["unreached_count"]==0,
            "All73 Original58 dispositions follow exact individual original records")
    batch_raw=get_blob(record["batch"]);batch=json.loads(batch_raw)
    require(batch=={"results":complete,"selected_source_count":73,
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
    adoption_raw=get_blob(NATIVE59_ADOPTION_PIN);adoption=json.loads(adoption_raw)
    require(adoption["schema"]=="P196_NATIVE58_VERIFIED_ADOPTION_V1" and
            adoption["status"]=="ROOT_ACCEPTED_FOR_RESTORE_ONLY" and
            adoption["record"]==NATIVE58_RECORD_PIN and
            adoption["original_run"]==NATIVE58_ORIGINAL_RUN and
            adoption["original_job"]==NATIVE58_ORIGINAL_JOB and
            adoption["original_head"]==NATIVE58_ORIGINAL_HEAD and adoption["attempt"]==1 and
            adoption["inputs"]==record["inputs"] and adoption["counts"]==canonical_counts and
            adoption["artifact"]==record["artifact"] and
            adoption["accepted_registry_before"]==NATIVE58_REGISTRY_PIN and
            adoption["accepted_registry_after"]==adoption["proposed_registry_after"]==NATIVE59_REGISTRY_PIN and
            adoption["consumption_before"]==NATIVE58_CUMULATIVE_PIN and
            adoption["consumption_after"]==adoption["proposed_consumption_after"]==NATIVE58_TERMINAL_CUMULATIVE_PIN and
            adoption["adoption_authorized"] is True and adoption["root_adoption_required"] is False and
            adoption["root_review"]==record["root_review"]==NATIVE58_ROOT_VERIFICATION_PIN and
            adoption["verification"]==record["verification"]==NATIVE58_RECONCILIATION_PIN and
            adoption["physical_evidence_commit"]==record["physical_evidence_commit"]==NATIVE58_EVIDENCE_COMMIT and
            adoption["physical_evidence_root"]==record["physical_evidence_root"] and
            adoption["accepted_prior_records_unchanged"] is True and
            adoption["consumption_prior_order_unchanged"] is True and
            adoption["uninvoked_source_ids_not_consumed"] is True and
            adoption["all_rejected_source_ids_consumed"] is True,
            "Canonical Root adoption preserves its exact Native58 scope and per-run681 ledger")
    get_blob(NATIVE58_ROOT_VERIFICATION_PIN)
    verification=json.loads(get_blob(NATIVE58_RECONCILIATION_PIN))
    require(verification["verified"] is True and verification["findings"]==[] and
            verification["counts"]==canonical_counts and verification["dispositions"]==rows and
            verification["consumed"]==consumed58 and
            all(check_row["pass"] is True for check_row in verification["checked_predicates"]),
            "Published receipt reconciliation is consistent with independently checked originals")
    basis_record=json.loads(get_blob(NATIVE58_LEDGER_BASIS_RECORD_PIN))
    expected_record=dict(basis_record)
    expected_record.update(schema="P196_NATIVE58_ORIGINAL_EVIDENCE_V1",
        status="ORIGINAL_RECONCILED_AND_ROOT_ACCEPTED",root_adoption_required=False,
        adoption_authorized=True,root_review=NATIVE58_ROOT_VERIFICATION_PIN,
        physical_evidence_root="research/checkpoints/494839-native58-original-evidence",
        physical_evidence_commit=NATIVE58_EVIDENCE_COMMIT)
    require(record==expected_record,
            "The historical681 ledger basis and canonical Root record differ only by exact adoption metadata")
    require(isinstance(adoption["adoptions"],list),"All sixteen rich adoption rows remain explicit")
    adopted_indices=[row["index"] for row in adoption["adoptions"]]
    require(all(type(i) is int for i in adopted_indices) and
            adopted_indices==sorted(set(adopted_indices)) and
            set(adopted_indices)=={x[0] for x in passed} and
            len(adopted_indices)==counts["adopted_pass_count"] and
            adopted_indices==[1,4,6,7,8,9,10,13,16,20,27,30,37,44,69,71],
            "Only the sixteen complete Original58 PASS sources become project providers")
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
                "original_run":NATIVE58_ORIGINAL_RUN,"original_job":NATIVE58_ORIGINAL_JOB}}
        expected_adoptions.append({"index":i,"module":target["module"],"source":target["source"],
            "object":result["candidate_object"],"provider":expected_provider,
            "original_receipt":pin_of(receipt),
            "source_consumed":pin_of(files[source_prefix+"SOURCE_CONSUMED.json"]),
            "installed_supplier":pin_of(files[source_prefix+"INSTALLED_SUPPLIER.json"]),
            "stdout":pin_of(files[source_prefix+"STDOUT.txt"]),
            "stderr":pin_of(files[source_prefix+"STDERR.txt"]),"audits":result["printed_axioms"]})
    require(adoption["adoptions"]==expected_adoptions and
            verification["adoptions"]==expected_adoptions and len(adopted)==len(passed)==16,
            "Every rich adoption field derives from exact original receipt and installed supplier")
    registry_raw=get_blob(NATIVE59_REGISTRY_PIN);registry=json.loads(registry_raw)
    require(isinstance(registry,list) and len(registry)==counts["accepted_after"] and
            registry==registry1006+[row["provider"] for row in expected_adoptions] and
            m["providers"]==registry and m["provider_count"]==len(registry)==NATIVE59_PROVIDER_COUNT,
            "All1006 old provider rows and the exact16 additions retain their order")
    current={x["module"]:x for x in registry};old={x["module"]:x for x in registry1006}
    require(len(current)==len(registry) and len(old)==1006 and
            all(current.get(name)==row for name,row in old.items()) and
            set(current)-set(old)=={target["module"] for _,target,_,_,_ in adopted},
            "All1006 old provider records unchanged; only exact adopted original58 additions")
    for _,target,result,receipt,object_pin in adopted:
        row=current[target["module"]];provider=row["provider"]
        require(row["source"]==target["source"] and row["imports"]==target["imports"] and
                row["object"]==result["candidate_object"] and
                row["destination"]==target["module"].replace(".","/")+".olean" and
                provider["kind"]=="direct_authenticated_git_blob" and
                provider["receipt_mode"]=="native" and
                provider["adoptable_object_required"] is True and
                provider["original_run"]==NATIVE58_ORIGINAL_RUN and
                provider["original_job"]==NATIVE58_ORIGINAL_JOB and
                all(provider["receipt"][key]==receipt[key] and
                    provider["object_blob"][key]==object_pin[key]
                    for key in ("git_blob","bytes","sha256")),
                "Exact raw original58 receipt/object provenance for every provider addition")
        check(get_blob(provider["object_blob"]),result["candidate_object"],"Adopted original58 object")
    require(counts["new_object_bytes"]==adoption["counts"]["new_object_bytes"]==
                sum(result["candidate_object"]["bytes"] for _,_,result,_,_ in adopted) and
            counts["provider_raw_bytes"]==m["provider_raw_bytes"]==
                sum(row["object"]["bytes"] for row in registry),
            "Exact adopted raw object byte totals")
    require(all(m[key]==previous[key] for key in
                ("runtime","partial_artifact","stdlib_provider","limits","legacy_checkout_archive")),
            "Runtime, accepted archive transport, SDK and proof budgets unchanged")
    require(adoption["provider_raw_bytes_before"]==sum(row["object"]["bytes"] for row in registry1006) and
            adoption["provider_raw_bytes_after"]==sum(row["object"]["bytes"] for row in registry)==646905040,
            "Exact old and new project-provider byte totals")
    native_ledger_raw=get_blob(NATIVE58_TERMINAL_CUMULATIVE_PIN)
    native_ledger=json.loads(native_ledger_raw)
    expected_native_ledger=dict(prior_ledger)
    expected_native_ledger["basis_controller"]=record["controller"]
    expected_native_ledger["basis_file_index"]=record["inputs"]["file_index"]
    expected_native_ledger["basis_record"]=NATIVE58_LEDGER_BASIS_RECORD_PIN
    expected_native_ledger["basis_previous_ledger"]=record["inputs"]["consumption655"]
    expected_native_ledger["runs"]=prior_ledger["runs"]+[{
        "native":58,"consumed_source_ids":consumed58,"original_batch":record["batch"]}]
    expected_native_ledger["consumed_source_ids"]=prior_ledger["consumed_source_ids"]+consumed58
    require(native_ledger==expected_native_ledger and
            len(native_ledger["consumed_source_ids"])==len(set(native_ledger["consumed_source_ids"]))==681,
            "The original58 per-run ledger retains all655 prior IDs and26 actual source entries")
    std_record_pins=[NATIVE59_STD1_RECORD_PIN,NATIVE59_STD2_RECORD_PIN]
    std_sources=[];std_records=[]
    for std_pin,expected_source,expected_status in zip(
            std_record_pins,NATIVE59_STD_CONSUMED_IDS,("REJECTED","PASS")):
        std_raw=get_blob(std_pin);std_record=json.loads(std_raw)
        require(std_record["source"]["git_blob"]==expected_source and
                std_record["scope"]=="STOCK_LEAN_SOURCE_AND_AXIOM_VERIFICATION_ONLY" and
                std_record["source_reentry_allowed"] is False and
                std_record["canonical1006_changed"] is False and std_record["run_attempt"]==1,
                "Separate Std source authority does not add a project provider")
        marker=json.loads(get_blob(std_record["consumed_marker"]))
        receipt=json.loads(get_blob(std_record["receipt"]))
        require(marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                marker["target"]["source"]==receipt["source"]==std_record["source"] and
                marker["target"]["imports"]==["Std"] and
                marker["run_id"]==std_record["run_id"] and marker["head"]==std_record["head"] and
                marker["run_attempt"]==1 and marker["automatic_retry_allowed"] is False and
                marker["unknown_outcome_requires_preservation"] is True and
                marker["result_class"]==receipt["result_class"]==std_record["scope"] and
                marker["limits"]==receipt["limits"]==previous["limits"] and
                marker["command"]==receipt["command"] and
                receipt["status"]==expected_status and receipt["exit_code"]==std_record["actual_exit"] and
                receipt["original_invocations"]==1 and
                receipt["accepted_provider_invocations"]==receipt["project_provider_restorations"]==0 and
                receipt["separate_replay_or_imported_type_acceptance"] is False,
                "Exact separate consume-before-process records justify only two added consumption IDs")
        std_sources.append(expected_source);std_records.append(std_raw)
    require(std_sources==["4120c9b0507c991ef4415faae2899b0d029738ab",
                          "97af87b772b78410a0cd1ca659eb70d946dffd1e"] and
            len(set(std_sources))==2 and
            not set(std_sources)&set(native_ledger["consumed_source_ids"]) and
            not set(std_sources)&{row["source"]["git_blob"] for row in registry},
            "Separate consumed Std originals are fresh to the native ledger and absent from project providers")
    std_snapshot_raw=get_blob(NATIVE59_STD_SNAPSHOT_PIN)
    std_snapshot=json.loads(std_snapshot_raw)
    require(std_snapshot["consumed_source_ids"]==prior_ledger["consumed_source_ids"]+std_sources and
            std_snapshot["count"]==657 and
            std_snapshot["separate_std1"]==NATIVE59_STD1_RECORD_PIN and
            std_snapshot["std2"]==NATIVE59_STD2_RECORD_PIN,
            "The separate657 snapshot preserves the same655 baseline before the global merge")
    ledger_raw=get_blob(NATIVE59_CUMULATIVE_PIN);ledger=json.loads(ledger_raw)
    expected_ledger=dict(native_ledger)
    expected_ledger.update(
        basis_previous_ledger=NATIVE58_TERMINAL_CUMULATIVE_PIN,
        separate_std1=NATIVE59_STD1_RECORD_PIN,std2=NATIVE59_STD2_RECORD_PIN,
        scope="Exact Native58 ledger681 plus separate consumed Std1/Std2 source identities; accepted project registry remains1022.",
        count=683,consumed_source_ids=native_ledger["consumed_source_ids"]+std_sources,
        merge={"native58_adoption":NATIVE59_ADOPTION_PIN,"native58_count":681,
               "separate_std_snapshot":NATIVE59_STD_SNAPSHOT_PIN["git_blob"],
               "extras":std_sources,"prior_order_preserved":True})
    consumed=set(ledger["consumed_source_ids"])
    require(ledger==expected_ledger and
            len(ledger["consumed_source_ids"])==len(consumed)==NATIVE59_CONSUMED_COUNT==683 and
            not set(NATIVE59_TARGETS)&consumed and
            not set(NATIVE59_TARGETS)&{row["source"]["git_blob"] for row in registry},
            "Exact global683 merge preserves681 native order and both separate consumed Std identities")
    (OUT/"PREVIOUS_NATIVE58_RECORD.json").write_bytes(get_blob(NATIVE58_RECORD_PIN))
    (OUT/"PREVIOUS_NATIVE58_FILE_INDEX.json").write_bytes(index_raw)
    (OUT/"PREVIOUS_NATIVE58_CONTROLLER.py").write_bytes(controller_raw)
    (OUT/"PREVIOUS_NATIVE58_MANIFEST.json").write_bytes(manifest_raw)
    (OUT/"PREVIOUS_NATIVE58_ORIGINAL_BATCH.json").write_bytes(batch_raw)
    (OUT/"PREVIOUS_NATIVE58_ADOPTION.json").write_bytes(adoption_raw)
    (OUT/"PREVIOUS_NATIVE58_CUMULATIVE_CONSUMPTION.json").write_bytes(native_ledger_raw)
    (OUT/"SEPARATE_STD1_RECORD.json").write_bytes(std_records[0])
    (OUT/"SEPARATE_STD2_RECORD.json").write_bytes(std_records[1])
    (OUT/"SEPARATE_STD_CONSUMPTION.json").write_bytes(std_snapshot_raw)
    (OUT/"CUMULATIVE_CONSUMPTION.json").write_bytes(ledger_raw)
    return rows,registry,consumed

