"""Validate the genuine three-module original context and reuse only FirstExit.

All inputs are bytes. This adapter performs no I/O, subprocess, provider call, or
binary read. Actual copied source/object bytes are checked by the outer adapter.
"""
import hashlib
import json

CONTEXT_PIN = {'bytes': 1792384, 'sha256': '63884b8c33b225cfe9cb403be9c961cf58cac12d62fed5c4a09bb96b10a310a4', 'git_blob': '5239b8728f57ab68cb7162edd4d3e4eaf3cbef06'}
ROOT_PIN = {"bytes":81740,"sha256":"affce829dfeebe14efc932f744864f9561f104a73c077548371a96e5e3196d22","git_blob":"196ca5ea8c3d57516b86449293795b2a29535df8"}
PEER_PIN = {"bytes":978226,"sha256":"4345b911c05dfa2fae4d6df77b681d20b00d921a3b8973d5fc7c00d5a850cac3","git_blob":"58098c6630a3bea698ee3cc8ea657f9962cb171b"}
MANIFEST_PIN = {"bytes":18381,"sha256":"e929b52986d1bcfa0963e273815c9b05a802a54693f550c46234ca262348c3dd","git_blob":"09b2fcfc7cde13244bc372d5d77909b697d8656b"}
CANDIDATE = "799911bc97ea9d428eddb8b3d1d2a620ed9ce867"
CUSTODY = "12f9b046bdc586af0f6b0376bbeae8983007a561"
PREFIX = "reports/research/Direct196Nongrowth/MirroredPairedTerminalThree/51990563882_1"
RUN = "51990563882"
JOB = 160747577507
FIRST = "P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit"
ORDER = [FIRST,"P196.Direct196Nongrowth.ElevenFiveFourMirroredTerminalRows","P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedTerminal"]
COUNTS = [2,1,1]
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200}
P = "r91-mirrored-paired-terminal-"

def require(ok,message):
    if not ok: raise ValueError(message)

def pin(raw):
    require(isinstance(raw,bytes),"Exact original bytes required")
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def shape(value):
    return {key:value[key] for key in ("bytes","sha256","git_blob")}

def expected_audit(row):
    require(row["audit_layout"]=="batched" and row["audit_query_order"]=="examples_then_queries",
            "Original audit layout changed")
    return row["audit_header"]+"\n".join(row["type_examples"])+"\n"+"".join(
        "#print axioms "+name+"\n" for name in row["endpoints"])

def validate_context(raw, prior_spec, prior_validation, parse_axioms, native_processes):
    require(native_processes==0,"Original context validation cannot execute native")
    require(pin(raw)==CONTEXT_PIN,"Pinned complete FirstExit original context differs")
    context=json.loads(raw)
    require(context["schema"]=="p196-six-boundary-first-exit-original-copy-context-v1"
            and context["reuse_indices"]==[0] and context["validation_only_indices"]==[1,2]
            and context["current_native_processes"]==context["current_binary_reads"]
            ==context["provider_original_requests"]==0,
            "Exact selected original module and zero execution required")
    files={}
    require(len(context["files"])==60,"57 original texts plus three exact authorities required")
    for name,item in context["files"].items():
        body=item["content"].encode("utf-8")
        require(pin(body)==shape(item),"Original exact text differs: "+name)
        files[name]=body
    root=json.loads(files["ROOT_ADMISSION.json"])
    peer=json.loads(files["INDEPENDENT_ORIGINAL_REVIEW.json"])
    manifest=json.loads(files["CONSOLE_MEMBER_MANIFEST.json"])
    require(pin(files["ROOT_ADMISSION.json"])==ROOT_PIN
            and pin(files["INDEPENDENT_ORIGINAL_REVIEW.json"])==PEER_PIN
            and pin(files["CONSOLE_MEMBER_MANIFEST.json"])==MANIFEST_PIN,
            "Actual Root admission and independent original authority required")
    identity={"run":int(RUN),"job":JOB,"attempt":1,"head":CANDIDATE,"event":"push"}
    require(root["status"]=="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"
            and root["original_identity"]==identity
            and root["accepted_module_count"]==3 and root["accepted_full_endpoint_count"]==4
            and root["accepted_original_stage_count"]==9,
            "Genuine original three/full4/nine-stage admission required")
    require(root["scope"]=={"new_module_count":3,"new_endpoint_count":4,"new_native_processes":9,
                           "old_module_count":5,"old_native_processes":0,"project_import_closure_count":8},
            "Original batch scope must remain complete")
    require(root["custody"]["commit"]==CUSTODY and root["custody"]["prefix"]==PREFIX
            and root["custody"]["manifest"]==MANIFEST_PIN
            and root["custody"]["original_files"]==60 and root["custody"]["absent_traces"]==3
            and root["custody"]["log_requests"]==1 and root["custody"]["zip_requests"]==0
            and root["custody"]["intake_closed"] is True,
            "Closed original custody identity differs")
    require(root["independent_validation"]["report"]==PEER_PIN
            and root["independent_validation"]["original_checks"]==1518
            and root["independent_validation"]["decoder_checks"]==854
            and root["independent_validation"]["findings"]==24
            and root["root_actual_replay"]["status"]=="COMPLETE_BYTE_EXACT_REPORT_REPRODUCTION"
            and root["root_actual_replay"]["report"]==PEER_PIN,
            "Actual independent original review and Root exact replay required")
    require(peer["status"]=="PASS_INDEPENDENT_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT_PENDING_ROOT_ADMISSION"
            and len(peer["checks"])==1518 and peer["finding_count"]==24,
            "Original independent status must not be relabeled")
    original={name:body for name,body in files.items() if name.startswith(P)}
    require(len(original)==57 and len(manifest["files"])==60,"Complete original text and object inventory required")
    binary_paths={item["object"]["path"].split("/selected_originals/",1)[1]
                  for item in root["accepted_modules"]}
    require(set(original)==set(manifest["files"])-binary_paths and len(binary_paths)==3,
            "Only the three original binary bodies may be omitted")
    for name,body in original.items():
        require(pin(body)==shape(manifest["files"][name]),"Original manifest text binding: "+name)
    for item in root["accepted_modules"]:
        rel=item["object"]["path"].split("/selected_originals/",1)[1]
        require(shape(item["object"])==shape(manifest["files"][rel])
                and item["object"]["commit"]==CUSTODY,"Original object descriptor differs")
    prepared_raw=original[P+"prepare/packet/control.json"]
    run_raw=original[P+"run/control.json"]
    preflight_raw=original[P+"preflight/control.json"]
    control=json.loads(prepared_raw)
    require(pin(prepared_raw)==shape(root["original_control"]["prepared"])
            and pin(run_raw)==shape(root["original_control"]["run"])
            and prepared_raw!=run_raw and json.loads(run_raw)==control
            and json.loads(preflight_raw)==control,
            "Distinct original prepared/run encodings must both match")
    require([row["module"] for row in control["modules"]]==ORDER
            and [len(row["endpoints"]) for row in control["modules"]]==COUNTS
            and control["dependencies"]==prior_spec["dependencies"]
            and control["dependency_compilations"]==control["dependency_replays"]==0,
            "Original full3/full4/old5 context must not be narrowed")
    for key in ("runtime","toolchain","checker_commit"):
        require(control[key]==prior_spec[key],"Original accepted "+key+" differs")
    require(json.loads(original[P+"prepare/packet/provenance/ACCEPTED_IMPORTS.json"])==prior_spec,
            "Original complete accepted-import input differs")
    require(json.loads(original[P+"prepare/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json"])==prior_validation,
            "Original accepted-context validation differs")
    copied=json.loads(original[P+"prepare/packet/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json"])
    require(copied["status"]=="EXACT_FIVE_ACCEPTED_SOURCE_OBJECT_IMPORTS_COPIED_NO_NATIVE"
            and copied["semantic_old_modules"]==prior_spec["semantic_order"]
            and copied["copied_file_count"]==11
            and copied["native_processes"]==copied["dependency_compilations"]==copied["dependency_replays"]==0,
            "Original full five-import copy receipt differs")
    for entry in copied["files"]:
        require(shape(entry)==shape(prior_spec["materials"][entry["module"]]["material"][entry["suffix"]]),
                "Original copied member descriptor differs")
    prepare=json.loads(original[P+"prepare/preparation.json"])
    preflight=json.loads(original[P+"preflight/result.json"])
    runtime=json.loads(original[P+"runtime-receipt.json"])
    outcomes=json.loads(original[P+"job-outcomes.json"])
    require(prepare["status"]=="EXACT_THREE_TARGETS_FOUR_ENDPOINTS_PREPARED_NO_NATIVE"
            and prepare["control_sha256"]==pin(prepared_raw)["sha256"]
            and prepare["copied_old_module_count"]==5 and prepare["copied_old_file_count"]==11
            and prepare["native_processes"]==0,
            "Original preparation did not pass")
    require(preflight["status"]=="PREPARED_ONLY" and preflight["native_processes"]==0
            and preflight["accepted_modules"]==[],"Original preflight did not remain data-only")
    require(outcomes["source_commit"]==CANDIDATE and outcomes["workflow_run"]==RUN
            and outcomes["outcomes"]=={"PREPARE_OUTCOME":"success","RUNTIME_OUTCOME":"success","NATIVE_OUTCOME":"success"},
            "Original job outcomes differ")
    require(runtime==peer["original_context"]["runtime"],"Exact original runtime receipt differs")
    aggregate=json.loads(original[P+"run/result.json"])
    progress=json.loads(original[P+"run/progress.json"])
    require(aggregate["status"]=="THREE_MODULES_FOUR_ENDPOINTS_PASS"
            and aggregate["native_processes"]==9
            and aggregate["dependency_compilations"]==aggregate["dependency_replays"]==0
            and progress["status"]=="ALL_MODULES_ACCEPTED" and progress["next_module"] is None,
            "Original complete success and progress required")
    accepted=[]
    summaries=[]
    for index,(row,admitted) in enumerate(zip(control["modules"],root["accepted_modules"])):
        name=row["module"];stem=name.rsplit(".",1)[-1]
        module_root=P+"run/modules/%02d-"%index+stem+"/"
        source_path=P+"run/work/"+name.replace(".","/")+".lean"
        source=original[source_path];audit=original[module_root+"ImportedAudit.lean"]
        result_raw=original[module_root+"result.json"];result=json.loads(result_raw)
        require(admitted["module"]==name and shape(admitted["source"])==pin(source)
                and shape(admitted["audit"])==pin(audit)
                and shape(admitted["result"])==pin(result_raw),"Full original accepted module identities differ")
        require(original[P+"prepare/packet/work/"+name.replace(".","/")+".lean"]==source
                and original[P+"prepare/packet/audits/"+stem+".lean.txt"]==audit,
                "Original prepared and compiled text bytes differ")
        require(row==json.loads(original[module_root+"evidence/control.json"])
                and audit.decode()==expected_audit(row),"Original complete endpoint contract differs")
        require(result["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
                and result["module"]==name and result["source_commit"]==CANDIDATE
                and str(result["workflow_run"])==RUN
                and result["source_sha256"]==pin(source)["sha256"]
                and result["audit_sha256"]==pin(audit)["sha256"]
                and result["object_sha256"]==admitted["object"]["sha256"]
                and result["object_bytes"]==admitted["object"]["bytes"]
                and result["control_sha256"]==pin(prepared_raw)["sha256"]
                and result["native_processes"]==3
                and result["dependency_compilations"]==result["dependency_replays"]==0,
                "Original compile/replay/full audit acceptance differs")
        require(result["endpoints"]==row["endpoints"]
                and result["explicit_type_examples"]==row["type_examples"]
                and result["full_type_examples"]==COUNTS[index]
                and len(admitted["endpoints"])==COUNTS[index],
                "Original full intended types cannot be weakened")
        reuse=json.loads(original[module_root+"evidence/dependency-reuse.json"])
        require(reuse=={"original_dependencies":prior_spec["dependencies"],"accepted_prior_targets":accepted,
                        "dependency_compilations":0,"dependency_replays":0},
                "Original batch index/prefix/dependency snapshot differs")
        records=[]
        for stage in ("compile","replay","audit"):
            record_raw=original[module_root+"evidence/"+stage+".json"]
            record=json.loads(record_raw);log=original[module_root+"evidence/"+stage+".log"]
            require(record["stage"]==stage and record["status"]=="PASS" and record["exit_code"]==0
                    and record["limits"]==LIMITS and record["LEAN_NUM_THREADS"]=="1"
                    and record["source_sha256"]==pin(source)["sha256"]
                    and record["audit_source_sha256"]==pin(audit)["sha256"]
                    and record["object_sha256"]==admitted["object"]["sha256"]
                    and record["object_bytes"]==admitted["object"]["bytes"]
                    and record["log_sha256"]==pin(log)["sha256"]
                    and record["dependency_reuse_sha256"]==pin(original[module_root+"evidence/dependency-reuse.json"])["sha256"],
                    "Original exact successful stage differs: "+name+"/"+stage)
            command=record["command"]
            if stage=="replay":
                require(command[-2:]==["-v",name] and command[0].endswith("/lean4checker")
                        and record["input_object_sha256"]==admitted["object"]["sha256"],
                        "Original same-object replay command differs")
            else:
                require(command[1:3]==["-DwarningAsError=true","-j1"]
                        and command[0].endswith("/lean"),"Original strict compiler command differs")
                if stage=="audit":
                    require(record["input_object_sha256"]==admitted["object"]["sha256"],
                            "Original audit object identity differs")
            authority=admitted["records"][("compile","replay","audit").index(stage)]
            require(authority["record"]==record and authority["record_pin"]==pin(record_raw)
                    and authority["log_pin"]==pin(log),"Root original stage binding differs")
            records.append(record)
        require(records==result["records"],"Original module stage sequence differs")
        parsed=parse_axioms(original[module_root+"evidence/audit.log"].decode(),row["endpoints"])
        require(parsed==result["axioms"],"Original full axiom audit differs")
        for endpoint,example,entry in zip(row["endpoints"],row["type_examples"],admitted["endpoints"]):
            require(entry["endpoint"]==endpoint and entry["full_type"]==example
                    and entry["full_type_pin"]==pin(example.encode())
                    and entry["axioms"]==parsed[endpoint],"Root full endpoint table differs")
        readback=root["root_object_readbacks"][index]
        require(shape(readback)==shape(admitted["object"]) and readback["ref"]==CUSTODY
                and readback["full_readback_exact"] is True,"Actual Root whole object readback required")
        trace=admitted["trace"]
        require(trace["status"]=="ABSENT" and trace["path"] in manifest["absent"],
                "Original trace absence must remain explicit")
        aggregate_item=aggregate["accepted_modules"][index]
        require(all(aggregate_item[k]==v for k,v in result.items())
                and aggregate_item["result_sha256"]==pin(result_raw)["sha256"]
                and progress["accepted_modules"][index]==aggregate_item,
                "Original aggregate/progress result binding differs")
        accepted.append({"module":name,"source_sha256":result["source_sha256"],
                         "object_sha256":result["object_sha256"],"result_sha256":pin(result_raw)["sha256"]})
        summaries.append({"index":index,"module":name,"source":pin(source),"audit":pin(audit),
                          "object":shape(admitted["object"]),"result":pin(result_raw),
                          "full_endpoint_count":COUNTS[index],"original_accepted_prefix":reuse["accepted_prior_targets"]})
    selected=root["accepted_modules"][0]
    require(native_processes==0,"Original validation executed native")
    return {"schema":"p196-six-boundary-first-exit-context-validation-v1",
            "status":"GENUINE_FIRST_EXIT_FULL2_ORIGINAL_CONTEXT_VALIDATED_NO_NATIVE",
            "original_candidate":CANDIDATE,"original_run":RUN,"original_job":JOB,
            "original_module_order":ORDER,"original_full_endpoint_counts":COUNTS,
            "original_semantic_old_modules":prior_spec["semantic_order"],
            "current_reuse_indices":[0],"validation_only_indices":[1,2],
            "root_admission":ROOT_PIN,"independent_original_review":PEER_PIN,
            "custody_manifest":MANIFEST_PIN,"original_text_count":57,
            "original_module_contexts":summaries,
            "accepted_import":{"module":FIRST,"source":shape(selected["source"]),
                "object":shape(selected["object"]),"audit":shape(selected["audit"]),
                "result":shape(selected["result"]),"full_endpoint_count":2,
                "source_material":selected["source"],"object_material":selected["object"],
                "original_batch_index":0,"original_batch_module_count":3,
                "original_batch_full_endpoint_count":4,"original_accepted_prefix_count":0,
                "root_admission":ROOT_PIN},
            "current_native_processes":0,"current_binary_reads":0,"provider_original_requests":0}

