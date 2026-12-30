def original54_terminal_evidence_guard(m,record,previous,registry934,consumed542):
    import io
    require(record["schema"]=="P196_NATIVE54_TERMINAL_ORIGINAL_EVIDENCE_V1" and
            record["status"]=="ROOT_VERIFIED_TERMINAL_ORIGINAL_FILES" and
            record["run_id"]==NATIVE54_ORIGINAL_RUN and
            record["job_id"]==NATIVE54_ORIGINAL_JOB and
            record["run_number"]==54 and record["run_attempt"]==1 and
            record["head"]==NATIVE54_ORIGINAL_HEAD,
            "Exact terminal Original54 authority; no inferred active-run outcome")
    require(record["original_controller"]==NATIVE54_ORIGINAL_CONTROLLER_PIN and
            record["original_manifest"]==NATIVE54_ORIGINAL_MANIFEST_PIN and
            record["selection"]==NATIVE54_SELECTION_PIN and
            record["continuation"]=={"status":"SEVEN_MEASURED_SOURCE_REPAIRS_PLUS52_EXPLICIT_UNINVOKED; NEW MATH SUBJECTS REMAIN OUTSIDE ORIGINAL54","source_reentry":False} and
            record["old_registry"]==NATIVE54_REGISTRY_PIN and
            record["previous_cumulative_consumption"]==NATIVE54_CUMULATIVE_PIN and
            record["accepted_provider_invocations"]==record["accepted_replays"]==0,
            "Exact executed53 controller, unchanged931 providers and535-source barrier")
    counts=record["counts"]
    integer_fields=("selected_count","consumed_count","consumed_complete_count",
        "consumed_unknown_count","unentered_count","blocked_count","unreached_count",
        "pass_count","rejected_count","timeout_count","ordered_clean_audit_count",
        "adopted_pass_count","new_object_bytes","accepted_after","provider_raw_bytes",
        "cumulative_consumed_count")
    require(all(type(counts.get(k)) is int and counts[k]>=0 for k in integer_fields) and
            counts["selected_count"]==66 and
            counts["consumed_complete_count"]+counts["consumed_unknown_count"]==counts["consumed_count"] and
            counts["consumed_count"]+counts["unentered_count"]==66 and
            counts["blocked_count"]+counts["unreached_count"]==counts["unentered_count"] and
            counts["pass_count"]+counts["rejected_count"]+counts["timeout_count"]==
                counts["consumed_complete_count"] and
            counts["adopted_pass_count"]<=counts["pass_count"] and
            counts["accepted_after"]==934+counts["adopted_pass_count"] and
            counts["provider_raw_bytes"]==sum(row["object"]["bytes"] for row in registry934)+counts["new_object_bytes"] and
            counts["cumulative_consumed_count"]==542+counts["consumed_count"],
            "Frozen actual54 counts preserve complete, unknown and unentered distinctions")
    require(counts["selected_count"]==66 and counts["consumed_count"]==counts["consumed_complete_count"]==14 and
            counts["unentered_count"]==counts["blocked_count"]==52 and
            counts["consumed_unknown_count"]==counts["unreached_count"]==counts["timeout_count"]==0 and
            counts["pass_count"]==counts["adopted_pass_count"]==7 and counts["rejected_count"]==7 and
            counts["ordered_clean_audit_count"]==52 and counts["new_object_bytes"]==6602360 and
            counts["accepted_after"]==941 and counts["cumulative_consumed_count"]==556 and
            record["batch_state"]=="COMPLETE_ORIGINAL" and
            record["custody_mode"]=="COMPLETE_ORIGINAL_ZIP",
            "Exact measured54 sixty-six-source outcome and seven original object adoptions")
    require(record["batch_state"] in ("ABSENT","COMPLETE_ORIGINAL") and
            record["custody_mode"] in ("COMPLETE_ORIGINAL_ZIP","COMPLETE_ORIGINAL_LOG") and
            (record["batch_state"]=="COMPLETE_ORIGINAL" or
             record["custody_mode"]=="COMPLETE_ORIGINAL_ZIP"),
            "Missing-BATCH accounting requires complete original ZIP custody")
    controller_raw=get_blob(record["original_controller"])
    manifest_raw=get_blob(record["original_manifest"])
    require(json.loads(manifest_raw)==previous and previous["providers"]==registry934 and
            previous["provider_count"]==len(registry934)==934 and
            previous["provider_raw_bytes"]==sum(row["object"]["bytes"] for row in registry934) and
            [x["source"]["git_blob"] for x in previous["subjects"]]==NATIVE54_TARGETS and
            len(previous["subjects"])==66,
            "Historical53 validation receives the exact archived sixty-six-source manifest")
    index_raw=get_blob(record["file_index"]);index=json.loads(index_raw)
    require(index["schema"] in ("p196.evidence-file-sha-index.v1",
                                "P196_ORIGINAL_LOG_RECOVERY_FILE_INDEX_V1") and
            index["root"]==NATIVE54_EVIDENCE_ROOT and
            index["root"]==record["evidence_root"] and isinstance(index["files"],list),
            "Exact Original54 file-index authority")
    files={x["path"]:x for x in index["files"]}
    require(index["file_count"]==len(index["files"])==len(files)==record["file_count"] and
            all(isinstance(path,str) and path and not path.startswith("/") and
                "\\" not in path and not any(ord(c)<32 for c in path) and
                all(part and part not in (".","..") and ":" not in part and
                    part.lower()!=".git" for part in path.split("/"))
                for path in files),
            "Unique safe complete original file paths")
    original_paths={path for path in files if path.startswith("originals/")}
    require(len(original_paths)==record["original_file_count"] and
            sum(files[path]["bytes"] for path in original_paths)==record["original_uncompressed_bytes"],
            "Exact original file inventory and uncompressed byte total")
    pin_of=lambda row:{key:row[key] for key in ("git_blob","bytes","sha256")}
    paths={"manifest":"originals/RESTORE_MANIFEST.json","batch":"originals/BATCH_RECEIPT.json",
           "restore":"originals/RESTORE_RECEIPT.json","authorization":"originals/AUTHORIZATION.json",
           "previous_ledger":"originals/CUMULATIVE_CONSUMPTION.json",
           "source_prefix":"originals/source_"}
    require(paths["manifest"] in files and paths["restore"] in files and
            paths["authorization"] in files and paths["previous_ledger"] in files,
            "Original54 reached the retained manifest, restore and authorization records")
    for key,path in (("original_manifest",paths["manifest"]),
                     ("restored_providers",paths["restore"]),
                     ("authorization",paths["authorization"]),
                     ("official_runtime","originals/RUNTIME.json"),
                     ("official_sdk","originals/OFFICIAL_SDK_IMPORTS.json"),
                     ("previous_cumulative_consumption",paths["previous_ledger"])):
        require(path in files and pin_of(files[path])==record[key],
                "Exact indexed original54 control identity: "+key)
    metadata_paths=record["metadata_paths"]
    require(metadata_paths==["metadata/native_job.json","metadata/native_job_normalized.json",
            "metadata/native_run.json","metadata/original_artifact.json",
            "metadata/recovery_activation.json"] and
            all(path in files for path in metadata_paths),
            "Exact five indexed metadata locators; recovery metadata is not an original source receipt")
    for path in metadata_paths:get_blob(files[path])
    metadata={"run":"metadata/native_run.json","job":"metadata/native_job.json",
              "artifacts":"metadata/original_artifact.json","log":None}
    for key,field in (("run","run_metadata"),("job","job_metadata"),
                      ("artifacts","artifact_metadata")):
        require(pin_of(files[metadata[key]])==record[field],
                "Original metadata locator: "+key)
    require(record["original_log"] is None and record["custody_mode"]=="COMPLETE_ORIGINAL_ZIP",
            "Canonical54 has complete ZIP custody and no fabricated original native job log")
    log_raw=None
    run=json.loads(get_blob(record["run_metadata"]))
    required_run={"id":NATIVE54_ORIGINAL_RUN,"run_number":54,"run_attempt":1,
        "head_sha":NATIVE54_ORIGINAL_HEAD,"head_branch":CURRENT_NATIVE_BRANCH,"event":"push",
        "workflow_id":472486473,"status":"completed","path":".github/workflows/"+WORKFLOW}
    require(all(run.get(k)==v for k,v in required_run.items()) and
            run.get("conclusion") in ("success","failure","cancelled","timed_out") and
            run["conclusion"]==record["run_conclusion"],
            "Actual53 terminal run status, never an active-run assumption")
    job=json.loads(get_blob(record["job_metadata"]))
    require(job["id"]==NATIVE54_ORIGINAL_JOB and job["run_id"]==NATIVE54_ORIGINAL_RUN and
            job["name"]=="originals" and job["status"]=="completed" and
            job["conclusion"] in ("success","failure","cancelled","timed_out") and
            job["conclusion"]==record["job_conclusion"] and
            ("head_sha" not in job or job["head_sha"]==NATIVE54_ORIGINAL_HEAD) and
            ("run_attempt" not in job or job["run_attempt"]==1),
            "Exact actual54 job; normalized absent fields are not invented")
    normalized_job=json.loads(get_blob(files["metadata/native_job_normalized.json"]))
    require(normalized_job=={key:job[key] for key in
            ("id","name","status","conclusion","run_id","steps")},
            "Canonical normalized job preserves exact raw original54 fields")
    artifact_doc=json.loads(get_blob(record["artifact_metadata"]))
    artifacts=([artifact_doc] if isinstance(artifact_doc,dict) and "id" in artifact_doc else
               artifact_doc["artifacts"] if isinstance(artifact_doc,dict) else artifact_doc)
    require(isinstance(artifacts,list),"Original artifact metadata collection")
    matching=[x for x in artifacts if x["id"]==record["artifact"]["id"]]
    require(len(matching)==1,"Exactly the pinned Original54 artifact")
    artifact=matching[0]
    require(artifact["id"]==record["artifact"]["id"]==NATIVE54_ORIGINAL_ARTIFACT_ID and
            artifact["size_in_bytes"]==record["artifact"]["bytes"]==NATIVE54_ORIGINAL_ARTIFACT_BYTES and
            artifact["digest"]=="sha256:"+record["artifact"]["sha256"] and
            record["artifact"]["sha256"]==NATIVE54_ORIGINAL_ARTIFACT_SHA256 and
            artifact["workflow_run"]["id"]==NATIVE54_ORIGINAL_RUN and
            artifact["workflow_run"]["head_sha"]==NATIVE54_ORIGINAL_HEAD,
            "Actual original54 artifact size, digest and run binding")
    if record["custody_mode"]=="COMPLETE_ORIGINAL_ZIP":
        archive_path=record["artifact_zip_path"]
        require(isinstance(archive_path,str) and archive_path in files and
                all(files[archive_path][k]==record["artifact"][k] for k in ("bytes","sha256")) and
                pin_of(files[archive_path])==record["artifact"]["zip_blob"],
                "Original ZIP bytes bind the published artifact digest")
        archive=get_blob(files[archive_path]);seen=set();members=set();total=0
        with zipfile.ZipFile(io.BytesIO(archive),"r") as zipped:
            entries=zipped.infolist()
            require(0<len(entries)<=10000,"Bounded original54 ZIP entry count")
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
                check(zipped.read(entry),files[path],"Original54 ZIP member")
                members.add(path)
        require(members==original_paths and total==record["original_uncompressed_bytes"],
                "Complete ZIP original set; absence is never inferred from console omission")
    else:
        require(isinstance(log_raw,bytes) and record["artifact"]["zip_downloaded"] is False and
                record["artifact_zip_path"] is None and
                index["schema"]=="P196_ORIGINAL_LOG_RECOVERY_FILE_INDEX_V1" and
                index["archive_downloaded"] is False,
                "Log custody does not claim ZIP access")
        import zlib
        headers={};chunks={}
        for line in log_raw.decode("utf-8").splitlines():
            if "P196_CLOUD_FILE " in line:
                value=json.loads(line.split("P196_CLOUD_FILE ",1)[1])
                path=value["path"]
                require(path not in headers,"Unique original cloud-file header")
                headers[path]=value
            if "P196_CLOUD_CHUNK " in line:
                value=json.loads(line.split("P196_CLOUD_CHUNK ",1)[1])
                path=value["path"];number=value["index"]
                require(type(number) is int and number>=0 and
                        number not in chunks.setdefault(path,{}),"Unique original cloud-file chunk")
                chunks[path][number]=value["data"]
        require({"originals/"+path for path in headers}==original_paths and
                set(chunks)<=set(headers),"Complete emitted original54 marker inventory")
        for path,header in headers.items():
            require(type(header["parts"]) is int and 0<=header["parts"]<=100000 and
                    set(chunks.get(path,{}))==set(range(header["parts"])),
                    "Every original file has all indexed compressed chunks")
            encoded="".join(chunks[path][i] for i in range(header["parts"]))
            compressed=base64.b64decode(encoded,validate=True)
            require(len(compressed)==header["zlib_bytes"] and
                    sha(compressed)==header["zlib_sha256"] and
                    0<=header["bytes"]<=128*1024*1024,
                    "Exact compressed original file identity and size bound")
            decoder=zlib.decompressobj()
            data=decoder.decompress(compressed,header["bytes"]+1)
            require(len(data)==header["bytes"] and decoder.eof and
                    not decoder.unused_data and not decoder.unconsumed_tail,
                    "Bounded complete zlib original file")
            check(data,header,"Original54 log payload")
            check(data,files["originals/"+path],"Original54 indexed log file")
    require(pin_of(files[paths["manifest"]])==record["original_manifest"],
            "Exact archived original54 manifest")
    authorization=json.loads(get_blob(record["authorization"]))
    require(authorization["owner"]=="/root" and authorization["targets"]==NATIVE54_TARGETS and
            authorization["head"]==NATIVE54_ORIGINAL_HEAD and
            authorization["plan_parent"]==NATIVE54_ORIGINAL_STAGE and
            authorization["run_id"]==str(NATIVE54_ORIGINAL_RUN) and
            authorization["manifest_sha256"]==record["original_manifest"]["sha256"] and
            authorization["selection_pin"]==NATIVE54_SELECTION_PIN and
            authorization["continuation_pin"]==NATIVE54_CONTINUATION_PIN and
            authorization["accepted_provider_count"]==934 and
            authorization["cumulative_consumed_count"]==542 and
            authorization["accepted_provider_invocations"]==0 and
            authorization["previous_original_run"]==NATIVE53_ORIGINAL_RUN and
            authorization["previous_original_job"]==NATIVE53_ORIGINAL_JOB and
            authorization["native53_record"]==NATIVE53_RECORD_PIN and
            authorization["native53_adoption"]==NATIVE54_ADOPTION_PIN and
            authorization["current_cumulative_consumption"]==NATIVE54_CUMULATIVE_PIN,
            "Original54 authorization matches its frozen controls and complete Original52 history")
    prior_ledger_raw=get_blob(NATIVE54_CUMULATIVE_PIN)
    check(prior_ledger_raw,files[paths["previous_ledger"]],
          "Original54 retained the exact historical542 source barrier")
    restore=json.loads(get_blob(record["restored_providers"]))
    require(restore=={"status":"EXACT_ACCEPTED_COPIES","accepted_compiler_invocations":0,
                    "accepted_kernel_replays":0,
                    "objects":[{"module":row["module"],"source":row["source"],"object":row["object"],
                                "mode":"0444","provider":row["provider"]["kind"]}
                               for row in registry934]},
            "Original54 restored all934 exact accepted copies without replay")
    pattern=re.compile(re.escape(paths["source_prefix"])+r"(\d+)/(.*)")
    source_paths={}
    for path in original_paths:
        match=pattern.fullmatch(path)
        if match:
            i=int(match.group(1))
            require(0<=i<66 and str(i)==match.group(1),"No unselected or aliased source directory")
            source_paths.setdefault(i,set()).add(path)
    rows=[];complete=[];blocked=[];passed=[];installed=[];consumed54=[];unknown=[]
    available={x["module"] for x in registry934}|set(OFFICIAL_SDK_MODULES)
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
                "Every original54 source file has an explicit known role")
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
                    "Exact original54 blocked record and dependency state")
            blocked.append(item)
            row.update(classification="UNINVOKED",raw_status=item["status"],
                       uninvoked=pin_of(files[blocked_path]),missing_modules=missing)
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
                "Consumed original54 follows exact sequential dependency state")
        check(get_blob(files[source_path]),target["source"],"Exact consumed original54 source")
        marker=json.loads(get_blob(files[marker_path]))
        require(marker["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and marker["target"]==target and
                marker["limits"]==previous["limits"] and marker["reentry_allowed"] is False and
                marker["unknown_outcome_requires_preservation"] is True and
                isinstance(marker["command"],list) and len(marker["command"])==6 and
                marker["command"][1:4]==["-j","1","-o"] and
                marker["command"][-1]==target["relative_source"],
                "Exact original54 consume-before-process identity")
        consumed54.append(target["source"]["git_blob"])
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
                "Exact complete original54 receipt and unchanged limits")
        stdout=get_blob(files[stdout_path]);stderr=get_blob(files[stderr_path])
        check(stdout,result["stdout"],"Original54 stdout")
        check(stderr,result["stderr"],"Original54 stderr")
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
                    "Exact original54 clean ordered axiom reports")
            if installed_path in observed:
                installed_record=json.loads(get_blob(files[installed_path]))
                require(installed_record=={"module":target["module"],"source":target["source"],
                        "object":result["candidate_object"],"audits":result["printed_axioms"],
                        "mode":"0444","accepted_provider_invocations":0},
                        "Exact original54 installed supplier")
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
        "selected_count":66,"consumed_count":len(consumed54),
        "consumed_complete_count":len(complete),"consumed_unknown_count":len(unknown),
        "unentered_count":sum(x["classification"] in ("UNENTERED","UNINVOKED") for x in rows),
        "blocked_count":len(blocked),
        "unreached_count":sum(x["classification"]=="UNENTERED" and x["raw_status"] is None for x in rows),
        "pass_count":len(passed),
        "rejected_count":sum(x["status"]=="REJECTED" for x in complete),
        "timeout_count":sum(x["status"]=="TIMEOUT" for x in complete),
        "ordered_clean_audit_count":sum(len(x[2]["printed_axioms"]) for x in passed)}
    require(all(counts[key]==value for key,value in actual_counts.items()) and
            record["dispositions"]==rows and record["consumed_source_ids"]==consumed54 and
            record["consumed_unknown_source_ids"]==unknown and
            record["uninvoked_source_ids"]==[item["source"]["git_blob"] for item in blocked] and
            len(set(consumed54))==len(consumed54) and not set(consumed54)&set(consumed542),
            "Every actual54 target has one independently derived exact original disposition")
    batch_path=paths["batch"];batch_raw=None
    if record["batch_state"]=="COMPLETE_ORIGINAL":
        require(batch_path in files and pin_of(files[batch_path])==record["original_batch"] and
                not unknown and not stopped and actual_counts["unreached_count"]==0,
                "Complete original BATCH is present and the sequential loop finished")
        batch_raw=get_blob(record["original_batch"]);batch=json.loads(batch_raw)
        require(batch=={"results":complete,"selected_source_count":66,
                        "uninvoked":[x["source"]["git_blob"] for x in blocked],"blocked":blocked,
                        "installed_new_suppliers":installed,"accepted_provider_invocations":0,
                        "automatic_reentry_allowed":False},
                "Original BATCH equals its raw individual records; no reconstructed file is accepted")
    else:
        require(batch_path not in files and record["original_batch"] is None,
                "Absent original BATCH remains explicitly absent")
    adoption_raw=get_blob(record["adoption"]);adoption=json.loads(adoption_raw)
    require(adoption["schema"]=="P196_NATIVE54_ORIGINAL_PASS_ADOPTION_V1" and
            adoption["status"]=="ROOT_VERIFIED_ORIGINAL_TERMINAL_EVIDENCE" and
            adoption["run"]==NATIVE54_ORIGINAL_RUN and adoption["job"]==NATIVE54_ORIGINAL_JOB and
            adoption["head"]==NATIVE54_ORIGINAL_HEAD and
            adoption["file_index"]==record["file_index"] and
            adoption["original_batch"]==record["original_batch"] and
            adoption["old_registry"]==record["old_registry"] and
            adoption["providers"]==record["new_registry"] and
            adoption["accepted_before"]==934 and adoption["accepted_after"]==counts["accepted_after"] and
            adoption["verified_raw_individual_receipts"] is True and
            adoption["accepted_replays"]==adoption["compiler_invocations_for_adoption"]==0 and
            adoption["source_reentry_allowed"] is False,
            "Separately frozen original54 adoption; no inference from partial audits")
    adopted_indices=adoption["adopted_source_indices"]
    require(isinstance(adopted_indices,list) and
            all(type(i) is int for i in adopted_indices) and
            adopted_indices==sorted(set(adopted_indices)) and
            set(adopted_indices)<={x[0] for x in passed} and
            len(adopted_indices)==counts["adopted_pass_count"] and adopted_indices==[2,3,4,5,7,33,48],
            "Only expressly adopted complete PASS originals become providers")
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
                "original_run":NATIVE54_ORIGINAL_RUN,"original_job":NATIVE54_ORIGINAL_JOB}}
        expected_adoptions.append({"index":i,"module":target["module"],"source":target["source"],
            "object":result["candidate_object"],"provider":expected_provider,
            "original_receipt":pin_of(receipt),
            "source_consumed":pin_of(files[source_prefix+"SOURCE_CONSUMED.json"]),
            "installed_supplier":pin_of(files[source_prefix+"INSTALLED_SUPPLIER.json"]),
            "stdout":pin_of(files[source_prefix+"STDOUT.txt"]),
            "stderr":pin_of(files[source_prefix+"STDERR.txt"]),"audits":target["audits"]})
    require(adoption["adoptions"]==expected_adoptions and adoption["original_dispositions"]==rows and
            adoption["unadopted_pass_sources"]==
                [target["source"]["git_blob"] for i,target,_,_,_ in passed if i not in adopted_indices],
            "All original PASS, failed, unknown and unentered records are retained")
    registry_raw=get_blob(record["new_registry"]);registry=json.loads(registry_raw)
    require(isinstance(registry,list) and len(registry)==counts["accepted_after"] and
            m["providers"]==registry and m["provider_count"]==len(registry)==NATIVE55_PROVIDER_COUNT,
            "Exact next accepted provider registry")
    current={x["module"]:x for x in registry};old={x["module"]:x for x in registry934}
    require(len(current)==len(registry) and len(old)==934 and
            all(current.get(name)==row for name,row in old.items()) and
            set(current)-set(old)=={target["module"] for _,target,_,_,_ in adopted},
            "All934 old provider records unchanged; only exact adopted original54 additions")
    for _,target,result,receipt,object_pin in adopted:
        row=current[target["module"]];provider=row["provider"]
        require(row["source"]==target["source"] and row["imports"]==target["imports"] and
                row["object"]==result["candidate_object"] and
                row["destination"]==target["module"].replace(".","/")+".olean" and
                provider["kind"]=="direct_authenticated_git_blob" and
                provider["receipt_mode"]=="native" and
                provider["adoptable_object_required"] is True and
                provider["original_run"]==NATIVE54_ORIGINAL_RUN and
                provider["original_job"]==NATIVE54_ORIGINAL_JOB and
                all(provider["receipt"][key]==receipt[key] and
                    provider["object_blob"][key]==object_pin[key]
                    for key in ("git_blob","bytes","sha256")),
                "Exact raw original54 receipt/object provenance for every provider addition")
        check(get_blob(provider["object_blob"]),result["candidate_object"],"Adopted original54 object")
    require(counts["new_object_bytes"]==adoption["new_object_bytes"]==
                sum(result["candidate_object"]["bytes"] for _,_,result,_,_ in adopted) and
            counts["provider_raw_bytes"]==m["provider_raw_bytes"]==
                sum(row["object"]["bytes"] for row in registry),
            "Exact adopted raw object byte totals")
    require(all(m[key]==previous[key] for key in
                ("runtime","partial_artifact","stdlib_provider","limits","legacy_checkout_archive")),
            "Runtime, accepted archive transport, SDK and proof budgets unchanged")
    ledger_raw=get_blob(record["cumulative_consumption"]);ledger=json.loads(ledger_raw)
    prior_ledger=json.loads(prior_ledger_raw)
    consumed=set(consumed542)|set(consumed54)
    expected_ledger=dict(prior_ledger)
    expected_ledger["basis_previous_ledger"]=record["previous_cumulative_consumption"]
    expected_ledger["runs"]=prior_ledger["runs"]+[{
        "native":54,"run_id":NATIVE54_ORIGINAL_RUN,"job_id":NATIVE54_ORIGINAL_JOB,
        "original_file_index":record["file_index"],"original_batch":record["original_batch"],
        "batch_state":"COMPLETE_ORIGINAL","consumed_source_ids":consumed54,
        "consumed_unknown_source_ids":[],
        "uninvoked_source_ids":[x["source"]["git_blob"] for x in blocked]}]
    expected_ledger["consumed_source_ids"]=prior_ledger["consumed_source_ids"]+consumed54
    require(ledger==expected_ledger and len(consumed)==556 and
            record["cumulative_consumption"]==NATIVE55_CUMULATIVE_PIN and
            record["previous_cumulative_consumption"]==NATIVE54_CUMULATIVE_PIN and
            not set(NATIVE55_TARGETS)&consumed and
            not set(NATIVE55_TARGETS)&{row["source"]["git_blob"] for row in registry},
            "Exact published556 ledger preserves all prior fields and fourteen consumed54 identities")
    (OUT/"PREVIOUS_NATIVE54_RECORD.json").write_bytes(get_blob(NATIVE54_RECORD_PIN))
    (OUT/"PREVIOUS_NATIVE54_FILE_INDEX.json").write_bytes(index_raw)
    (OUT/"PREVIOUS_NATIVE54_CONTROLLER.py").write_bytes(controller_raw)
    (OUT/"PREVIOUS_NATIVE54_MANIFEST.json").write_bytes(manifest_raw)
    if batch_raw is not None:
        (OUT/"PREVIOUS_NATIVE54_ORIGINAL_BATCH.json").write_bytes(batch_raw)
    (OUT/"PREVIOUS_NATIVE54_ADOPTION.json").write_bytes(adoption_raw)
    (OUT/"CUMULATIVE_CONSUMPTION.json").write_bytes(ledger_raw)
    return rows,registry,consumed


