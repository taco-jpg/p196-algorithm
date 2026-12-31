def verified_local_provider_inputs(C,P,B,module):
    """Bind one of two fixed original results and its raw pair; never execute a provider."""
    need(module in LOCAL_VERIFIED_SPECS,"Unselected local provider")
    D=C["local_verified_providers"][module];Q=LOCAL_PROVIDER_RULES[module]
    need(D==LOCAL_VERIFIED_SPECS[module] and
         D["status"]=="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY" and D["object"] is not None and
         D["original_run"] is not None and D["publication_run"] is not None,
         "Local provider actual result or raw custody remains pending")
    module=D["module"];provider=P["providers"][module]
    need(provider["status"]=="LOCAL_FOUR_GATE_VERIFIED" and
         provider["source"]==D["source"] and provider["object"]==D["object"] and
         provider["authority"]["report"]==D["files"]["report"]["pin"] and
         provider["authority"]["completion"]==D["files"]["completion"]["pin"] and
         provider["authority"]["source_consumption"]==D["files"]["source_consumption"]["pin"] and
         provider["authority"]["canonical_registry_admission"] is False,
         "Local provider authority differs")
    raw={}
    for role,record in D["files"].items():
        path=safe(ROOT,record["path"]);exact(path,record["pin"]);raw[role]=path.read_bytes()
    def bound(role,want):
        got=pin(raw[role])
        need(got["bytes"]==want["bytes"] and got["sha256"]==want["sha256"] and
             ("git_blob" not in want or got["git_blob"]==want["git_blob"]),
             "Original local provider link differs: "+role)
        return got
    publication=unique(raw["publication_manifest"])
    need(publication["repository"]=="taco-jpg/p196-algorithm" and
         publication["target_module"]==D["module"] and
         publication["target_source"]==D["source"]["git_blob"] and
         publication["original_run"]==D["original_run"]["run_id"] and
         publication["original_job"]==D["original_run"]["job_id"] and
         publication["original_head"]==D["original_run"]["head"] and
         publication["publication_run"]==D["publication_run"]["run_id"],
         "Original published custody manifest differs")
    for role in ("report","completion","source_consumption","ready","accepted_object",
                 "stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit"):
        matches=[r for r in publication["selected"] if r["role"]==role]
        need(len(matches)==1 and matches[0]["original"]==D["files"][role]["pin"],
             "Original published member identity differs")
    report=unique(raw["report"]);completion=unique(raw["completion"])
    marker=unique(raw["source_consumption"]);ready=unique(raw["ready"])
    config=unique(raw["config"]);guard=unique(raw["guard"])
    target=unique(raw["target"]);old_plan=unique(raw["plan"])
    source=D["source"]["git_blob"]
    bound("report",completion["result"]);bound("source_consumption",completion["source_consumption"])
    bound("source_consumption",report["source_consumption"]["pin"])
    need(completion["module"]==marker["module"]==module and
         completion["source"]==marker["source"]==source and
         marker["automatic_reentry_allowed"] is False and
         completion["status"]==report["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
         completion["accepted"] is True and
         completion["actual_stages"]==completion["started_stages"]==4 and
         completion["not_run_stages"]==[] and completion["provider_executions"]==0 and
         report["target_order"]==report["accepted_modules"]==[module] and
         report["final_input_integrity_errors"]==report["local_final_integrity_errors"]==[],
         "Original local provider did not pass all four gates and final integrity")
    bound("ready",marker["ready"]);bound("ready",marker[Q["ready_key"]])
    bound("ready",report[Q["report_context_key"]]["ready"])
    for role in ("config","adapter"):
        bound(role,marker[role]);bound(role,ready[role])
    bound("guard",marker["fresh_authority"]);bound("guard",marker["reservation"])
    bound("guard",marker["current_consumption"]);bound("guard",config["fresh_authority"]["pin"])
    need(guard["target"]==source and guard["module"]==module and
         config["context"]==ready["context"]==marker["context"] and
         ready["source"]==source and ready["module"]==module and
         ready["schema"]==Q["ready_schema"] and
         ready["status"]==Q["ready_status"] and
         ready["provider_count"]==len(ready["restored_accepted_objects"])==Q["provider_count"] and
         len(ready["context_files"])==Q["context_files"] and ready["runtime_records"]==B["runtime_records"] and
         len(ready["runtime_records"])==1497 and
         report[Q["report_context_key"]]["effective_provider_count"]==Q["provider_count"],
         "Original local provider context differs")
    spec=ready["selected_target"]
    need(spec==target and target["module"]==module and target["source_git_sha1"]==source and
         [len(target[k+"_queries"]) for k in ("source","imported_axiom","audit")]==Q["query_counts"] and
         target["literal_declarations"]==Q["literal_declarations"] and target["required_leaf_stage_count"]==4 and
         target["required_leaf_stage_order"]==STAGES and
         pin(raw["plan"])["git_blob"]==target["source_plan_git_sha1"],
         "Original local provider literal query contract differs")
    for role in ("source","audit","imported_axiom"):
        got=bound(role,config["inputs"][role]["pin"])
        need(got["git_blob"]==target[role+"_git_sha1"] and
             [got["bytes"],got["sha256"]]==target[role+"_pin"],
             "Original provider source or audit bytes differ")
        records=[r for r in ready["context_files"] if r["path"]=="work/source/"+target[role+"_relative_path"]]
        need(len(records)==1 and records[0]["bytes"]==got["bytes"] and
             records[0]["sha256"]==got["sha256"] and records[0]["permissions"]==0o444,
             "Original provider prepared source record differs")
    need(set(old_plan["providers"])==set(Q["dependency_modules"]) and
         set(config["provider_basis"]["providers"])==set(Q["dependency_modules"]),
         "Original local provider dependency scope differs")
    for name in Q["dependency_modules"]:
        inherited=P["providers"][name];original=old_plan["providers"][name]
        need(inherited==original,"Original provider row changed through local result")
        rows=[r for r in ready["restored_accepted_objects"] if r["module"]==name]
        need(len(rows)==1,"Missing original local context provider")
        row=rows[0];want=config["provider_basis"]["providers"][name]
        need(row["provider_compilation_or_replay"] is False and
             row["source_git_blob"]==want["source"]["git_blob"]==inherited["source"]["git_blob"] and
             row["source_identity"]["bytes"]==want["source"]["bytes"]==inherited["source"]["bytes"] and
             row["source_identity"]["sha256"]==want["source"]["sha256"]==inherited["source"]["sha256"] and
             row["object_git_blob"]==want["object"]["git_blob"]==inherited["object"]["git_blob"] and
             row["bytes"]==want["object"]["bytes"]==inherited["object"]["bytes"] and
             row["sha256"]==want["object"]["sha256"]==inherited["object"]["sha256"],
             "Original local dependency identity differs")
    need(len(report["stages"])==4 and [r["kind"] for r in report["stages"]]==STAGES,
         "Original local provider stage order differs")
    for stage in report["stages"]:
        kind=stage["kind"];role="stage_"+kind
        suffix="_default_same_object_replay" if kind=="default_replay" else "_"+kind
        label="01_"+module+suffix
        need(stage["label"]==label and stage["role"]=="leaf" and
             stage["log"]["path"]=="logs/"+label+".log" and
             stage["status"]=="PASS" and stage["returncode"]==0 and stage["started"] is True,
             "Original local provider stage did not pass")
        bound(role,stage["log"])
    objects=[r for r in report["generated_objects_preserved"] if r["module"]==module]
    modules=[r for r in report["modules"] if r["module"]==module]
    need(len(objects)==len(modules)==1 and objects[0]["component_accepted"] is True and
         objects[0]["path"]=="objects/"+module.replace(".","/")+".olean" and
         modules[0]["accepted"] is True and
         [modules[0]["source_query_count"],modules[0]["imported_axiom_query_count"],
          modules[0]["full_audit_query_count"]]==Q["query_counts"],
         "Original local object was not accepted")
    bound("accepted_object",objects[0]);bound("accepted_object",modules[0]["compiled_object"])
    need(objects[0]["logical_git_blob"]==D["object"]["git_blob"],
         "Original accepted object Git identity differs")
    return {"module":module,"source_path":str(safe(ROOT,D["files"]["source"]["path"])),
            "object_path":str(safe(ROOT,D["files"]["accepted_object"]["path"])),
            "bytes":D["object"]["bytes"],"sha256":D["object"]["sha256"],"permissions":0o444,
            "source_identity":{"bytes":D["source"]["bytes"],"sha256":D["source"]["sha256"],"permissions":0o444},
            "source_git_blob":source,"object_git_blob":D["object"]["git_blob"],
            "provider_compilation_or_replay":False,"copied_from_prepared_ready":D["files"]["ready"]["pin"]}

