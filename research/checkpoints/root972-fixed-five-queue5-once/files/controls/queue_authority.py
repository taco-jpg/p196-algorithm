"""Explicit fixed-five authority successor. Original Guard1-9/raw-receipt checks remain.
This function is bound to the pinned singleton support globals by the queue runner.
The fifth queue retains four partial predecessor queues and all27 post-basis entries.
Original accepted objects are copied only after custody; no provider or consumed source is retried.
No pending provider or source receipt authorizes execution.
"""
def authority(C,target,providers):
    descriptor=C["fresh_authority"];path=safe(ROOT,descriptor["path"])
    exact(path,descriptor["pin"]);F=read(path)
    need(F["schema"]=="p196.root972.fixed-five-source-guard.v1" and
         F["status"]=="ROOT_FROZEN_FIXED_FIVE_SOURCE_ENTRIES" and F["execution_authorized"] is True,
         "Fresh authority is unselected or incomplete")
    need(F["owner"]=="Root972" and target["source"] in QUEUED_SOURCES and
         F["targets"]==QUEUE_TARGET_IDENTITIES and
         next(x["module"] for x in F["targets"] if x["source"]==target["source"])==target["module"] and
         F["automatic_reentry_allowed"] is False and
         F["canonical_registry_writes"]==0 and F["provider_executions"]==0,
         "Wrong fresh singleton authority")
    need(set(BASE_ROOT_RESERVED)&set(QUEUED_SOURCES)==
         {"16422e69f0822a7499c2984e4151aedc07a31d27"} and
         F["root_reserved_sources"]==BASE_ROOT_RESERVED+
             [s for s in QUEUED_SOURCES if s not in BASE_ROOT_RESERVED] and
         target["source"] in F["root_reserved_sources"],"Root972 fixed queue ownership differs")
    need(F["provider_basis"]==C["provider_basis"],"Fresh guard uses another original provider basis")
    def document(d):
        q=safe(ROOT,d["path"]);exact(q,d["pin"]);return read(q)
    inputs=F["inputs"]
    need(set(inputs)=={"registry","global_consumption","local_overlay","reservation","owner_snapshot","historical_selection"},
         "Incomplete current authority inputs")
    reservation_path=safe(ROOT,inputs["reservation"]["path"])
    exact(reservation_path,inputs["reservation"]["pin"])
    need(inputs["reservation"]["pin"]["git_blob"]=="ec7522f63009a4a92189063cea8c507259baabe8",
         "Historical two-target reservation changed")
    need(F["queue_allocation"]=={"owner":"Root972","sources":QUEUED_SOURCES,
                                "context":C["context"]},
         "Missing exact shared fixed-five allocation")
    registry=document(inputs["registry"]);global_consumed=document(inputs["global_consumption"])
    local=document(inputs["local_overlay"]);owner=document(inputs["owner_snapshot"])
    global_ids=global_consumed["consumed_source_ids"]
    need(len(registry)==F["registry_count"] and len({r["module"] for r in registry})==len(registry) and
         len(global_ids)==len(set(global_ids))==global_consumed["count"]==F["global_consumed_count"] and
         global_consumed["automatic_reentry_allowed"] is False,"Wrong current canonical snapshot")
    need(inputs["local_overlay"]["pin"]["git_blob"]==CURRENT["consumed"],
         "Original local outcomes changed")
    local_ids={r["source"] for r in local["local_actual_entries"]}
    need(local_ids=={"bef9e986b1492d774274e3febf196b1e97e9e4a7",
                    "3c9a58a9b06971dcd8228fa4a5c798704f44dbde",
                    "5a810e0f284330b9b08299990785dd83349735ea",
                    "e1b0000cbe677da2b3cf47d6563ce20d5a7b899b",
                    "d7906c60f590e3eb9247b76359cfa139627065ed",
                    "f894740007f227d4f45507d8b9ca9620a8dc8d90",
                    "c72dc4a1317d498e92f56ef2c9d38afb3dba59ae",
                    "825cab035cbdd7334df26f53b1114b67c90806dc"} and
         len(local["local_actual_entries"])==8 and local["automatic_reentry_allowed"] is False,
         "Wrong eight authentic local outcomes")
    need(owner["id"]==8252230896 and owner["updated_at"]==F["owner_snapshot_updated_at"] and
         "ef8a38a5923cbdf99f0c6e28132d925fdfc2c760" in owner["body"] and
         "Root972" in owner["body"] and "did not enter646137 or41e334" in owner["body"],
         "Missing actual owner preparation handoff")
    legacy=document(inputs["historical_selection"])
    need(legacy["schema"]=="P196_NATIVE62_EXACT_SOURCE_SELECTION_V1" and
         len(legacy["subjects"])==71 and
         local["active_native62_selection"]==inputs["historical_selection"]["pin"],
         "Original historical selection identity differs")
    additions=set(local["external_native64_additions"])
    need(additions=={"55c1c4ec26ac5132f59f92802de7f4d65ae7df4a",
                     "22aa7f13f75f2542a229fad7c89746ea63ddc647"},
         "Original historical two-source additions differ")
    legacy_ids={r["source"]["git_blob"] for r in legacy["subjects"]}|additions
    need(len(legacy_ids)==73 and F["historical_excluded_source_ids"]==sorted(legacy_ids),
         "Historical nonduplication exclusions differ")
    guards=F["guards"]
    need([g["label"] for g in guards]==["Guard"+str(i) for i in range(1,10)],
         "Incomplete Guard1-9 scope")
    guard_consumed=set();guard_reserved=set(legacy_ids);scope_records=[]
    for g in guards:
        need(g["status"]=="SEALED_EXACT_SOURCE_SCOPE","Unsealed native guard scope")
        A=document(g["authority"]);S=document(g["selection"])
        selected=set(A["source_ids"])|set(A.get("dependency_cache_source_ids",[]))
        need(selected==set(g["source_ids"]) and len(g["source_ids"])==len(selected),
             "Guard source IDs differ")
        need(all(isinstance(s,str) and re.fullmatch(r"[0-9a-f]{40}",s) for s in selected),
             "Malformed guard source identity")
        selection_text=json.dumps(S,sort_keys=True)
        need(all(s in selection_text for s in selected),"Guard source missing from exact selection")
        taken=set()
        for receipt in g["consumed_receipts"]:
            R=document(receipt)
            source_id=consumed_receipt_source(R,receipt["source"])
            need(source_id==receipt["source"] and source_id in selected and
                 R["status"]=="CONSUMED_BEFORE_PROCESS_ENTRY" and
                 R.get("reentry_allowed",R.get("automatic_reentry_allowed")) is False,
                 "Wrong original guard consumption receipt")
            taken.add(source_id)
        need(taken==set(g["consumed_source_ids"]),"Guard consumed extraction differs")
        need(set(g["reserved_source_ids"])==selected-taken,
             "Guard conservative reservation extraction differs")
        guard_consumed|=taken;guard_reserved|=selected
        scope_records.append({"label":g["label"],"authority":g["authority"]["pin"],
                              "selection":g["selection"]["pin"],
                              "consumed":sorted(taken),"selected":sorted(selected)})
    extra_ids=set()
    need(len(F["post_basis_entries"])==27 and
         F["post_basis_entries"][0]["pin"]==PRECEDING_CONSUMPTION_PIN and
         F["post_basis_entries"][1]["source"]==PRECEDING6E41_SOURCE and
         F["post_basis_entries"][2]["source"]==PRECEDING6F47_SOURCE and
         F["post_basis_entries"][3]["source"]=="156b1b1eca8879964c9964a6e921490b6cd66a2a" and
         F["post_basis_entries"][4]["source"]=="24c2d96d2f94ab7010a120ce8f84b99c00ba695d" and
         F["post_basis_entries"][5]["source"]=="9187de358d85e89f094769be886f58a236f07169" and
         F["post_basis_entries"][6]["source"]=="45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e" and
         F["post_basis_entries"][7]["source"]=="e44680771ef84e9ac21ff60c273bb7a34bcef429" and
         F["post_basis_entries"][8]["source"]=="1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb" and
         [x["source"] for x in F["post_basis_entries"][9:13]]==[
             "4f713ce24b7362d985a5bd3d0178d1f714734bb3",
             "d6ffaa829d3183f222733477c9484956cdc45aa3",
             "0382f5497e8824105c94d5fe58310c170c4cfaa5",
             "e30d2edb784e27ee9a662bd16328ef557ff004ac"] and
         [x["source"] for x in F["post_basis_entries"][13:18]]==[
             "ffb9d481a4a38ec010b4ca9f1a6ea017118062f0",
             "46a77e061a42c14181f8bfd274cd1867e0cb42eb",
             "a060844dafb2edd2fb85ed079c0d6a38896c7f85",
             "a438961c93d4b40707a4db81402d78d895d1c56c",
             "e8c50b0b492e8eb9828aad391840e3f7094bd819"] and
         [x["source"] for x in F["post_basis_entries"][18:23]]==["d763f5fc1b6482235e14553f21e68b75fb62ddab","e2d2c53fad7ac81f1690fe213d918a6cb264dd76","41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0","c29fcf45f47990a4db0651b446ef437cec6319c7","00210b496b9558d6cdaabf160ea7ea06b955fde5"] and
         [x["source"] for x in F["post_basis_entries"][23:]]==[
             "58c3e67027b8d8d69b2b145c344c428b8ad236c1",
             "f9f5620e824293c164cfd44d2a981e62059ddefd",
             "aaa7ab06133679fb256099f5fc4a21eb1324c5bd",
             "e4d955538e00b1e4865aab7ea369b4d3a8fc05b7"],
         "Missing exact original646, measured6e41, actual6f47, failedclock2, accepted24c and repairedclock2 consumption extensions")
    for d in F["post_basis_entries"]:
        E=document(d);sid=E["source"]
        need(E["schema"]=="p196.root972.local-source-entry.v1" and
             E["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
             E["automatic_reentry_allowed"] is False and sid in F["root_reserved_sources"] and
             sid==d["source"] and E["module"]==d["module"],
             "Wrong additional original local source-consumption receipt")
        extra_ids.add(sid)
    need(len(extra_ids)==len(F["post_basis_entries"]),"Duplicate additional consumed source")
    ids=set(global_ids)|local_ids|guard_consumed|extra_ids
    reserved=guard_reserved-ids
    need(F["consumed_source_ids"]==sorted(ids) and F["consumed_count"]==len(ids) and
         F["reserved_source_ids"]==sorted(reserved),"Fresh consumption/reservation union differs")
    unconsumed(target,ids,registry)
    need(target["source"] not in guard_reserved,"Selected source is externally reserved")
    modules={r["module"] for r in registry}
    source_ids={r["source"].get("git_blob") for r in registry};source_sha={r["source"].get("sha256") for r in registry}
    object_ids={r["object"].get("git_blob") for r in registry};object_sha={r["object"].get("sha256") for r in registry}
    for r in providers.values():
        need(r["module"] not in modules and r["raw_source"]["git_blob"] not in source_ids and
             r["raw_source"]["sha256"] not in source_sha and r["raw_object"]["git_blob"] not in object_ids and
             r["raw_object"]["sha256"] not in object_sha,"Unexpected current provider overlap")
    exact(C["basis_ready"]["path"],BASIS_READY)
    need(C["preceding_run"]["run_id"]==52973677783 and
         C["preceding_run"]["job_id"]==164015545146 and
         C["preceding_run"]["source"]=="646137d668645465989a23a11863737669216e09" and
         C["preceding_run"]["terminal_status"]=="SUCCESS" and
         C["preceding_run"]["source_entry_status"]=="ENTERED",
         "Missing truthful repaired646 terminal observation")
    evidence=C["preceding_run_evidence"]
    need(len(evidence)==2 and {d["role"] for d in evidence}==
         {"SOURCE_CONSUMPTION","COMPLETION"},"Incomplete exact preceding terminal receipts")
    prior={d["role"]:(d,document(d)) for d in evidence}
    ed,entry=prior["SOURCE_CONSUMPTION"];cd,completion=prior["COMPLETION"]
    need(ed["pin"]==PRECEDING_CONSUMPTION_PIN and cd["pin"]==PRECEDING_COMPLETION_PIN and
         ed["pin"]==F["post_basis_entries"][0]["pin"] and
         entry["source"]==completion["source"]==C["preceding_run"]["source"] and
         entry["module"]==completion["module"] and
         completion["source_consumption"]==PRECEDING_CONSUMPTION_PIN and
         completion["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and completion["accepted"] is True and
         completion["actual_stages"]==completion["started_stages"]==4 and
         completion["not_run_stages"]==[] and completion["provider_executions"]==0 and
         entry["source"] in ids,
         "Preceding native outcome or source consumption differs")
    next_prior=C["preceding6e41"]
    need(next_prior["status"]=="COMPLETE_ENTRY_RESULT_BOUND" and
         next_prior["source"]==PRECEDING6E41_SOURCE and next_prior["module"]==PRECEDING6E41_MODULE and
         next_prior["run_id"]==52980839489 and next_prior["job_id"]==164039334239 and
         next_prior["consumption"]["pin"]==FAILED6E_CONSUMPTION_PIN and
         next_prior["completion"]["pin"]==FAILED6E_COMPLETION_PIN,
         "Root-owned6e41 outcome is not yet bound")
    prior_entry=document(next_prior["consumption"]);prior_done=document(next_prior["completion"])
    need(next_prior["consumption"]["pin"]==F["post_basis_entries"][1]["pin"] and
         prior_entry["source"]==prior_done["source"]==PRECEDING6E41_SOURCE and
         prior_entry["module"]==prior_done["module"]==PRECEDING6E41_MODULE and
         prior_entry["schema"]=="p196.root972.local-source-entry.v1" and
         prior_entry["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
         prior_entry["automatic_reentry_allowed"] is False and
         prior_done["source_consumption"]==next_prior["consumption"]["pin"] and
         prior_done["status"] in {"PASS_LOCAL_ALL_FOUR_GATES","FAILED_OR_INCOMPLETE_PRESERVED"} and
         isinstance(prior_done["accepted"],bool) and prior_done["provider_executions"]==0 and
         PRECEDING6E41_SOURCE in ids,
         "Measured6e41 source accounting differs")
    if prior_done["accepted"]:
        need(prior_done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
             prior_done["actual_stages"]==prior_done["started_stages"]==4 and
             prior_done["not_run_stages"]==[],"Incomplete claimed6e41 four-gate outcome")
    recent=C["preceding6f47"]
    need(recent["status"]=="COMPLETE_ENTRY_RESULT_BOUND" and
         recent["source"]==PRECEDING6F47_SOURCE and recent["module"]==PRECEDING6F47_MODULE and
         type(recent["run_id"]) is int and recent["run_id"]>0 and
         type(recent["job_id"]) is int and recent["job_id"]>0 and
         recent["terminal_status"] in {"SUCCESS","FAILURE"} and
         recent["source_entry_status"]=="ENTERED",
         "Root-owned6f47 outcome has not been bound; no source entry permitted")
    recent_entry=document(recent["consumption"]);recent_done=document(recent["completion"])
    need(recent["consumption"]["pin"]==F["post_basis_entries"][2]["pin"] and
         recent_entry["source"]==recent_done["source"]==PRECEDING6F47_SOURCE and
         recent_entry["module"]==recent_done["module"]==PRECEDING6F47_MODULE and
         recent_entry["schema"]=="p196.root972.local-source-entry.v1" and
         recent_entry["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
         recent_entry["automatic_reentry_allowed"] is False and
         recent_done["source_consumption"]==recent["consumption"]["pin"] and
         recent_done["status"] in {"PASS_LOCAL_ALL_FOUR_GATES","FAILED_OR_INCOMPLETE_PRESERVED"} and
         isinstance(recent_done["accepted"],bool) and recent_done["provider_executions"]==0 and
         PRECEDING6F47_SOURCE in ids,
         "Actual6f47 consumption/completion join differs")
    if recent_done["accepted"]:
        need(recent_done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
             recent_done["actual_stages"]==recent_done["started_stages"]==4 and
             recent_done["not_run_stages"]==[],"Incomplete claimed6f47 four-gate outcome")
    else:
        need(recent_done["status"]=="FAILED_OR_INCOMPLETE_PRESERVED",
             "Contradictory actual6f47 failed outcome")
    additional=C["additional_actual_entries"]
    need(len(additional)==6 and
         [x["source"] for x in additional]==[
             "156b1b1eca8879964c9964a6e921490b6cd66a2a",
             "24c2d96d2f94ab7010a120ce8f84b99c00ba695d",
             "9187de358d85e89f094769be886f58a236f07169",
             "45bbb686f3042dd478cb3ef29b0efcb5d5bd2b0e",
             "e44680771ef84e9ac21ff60c273bb7a34bcef429",
             "1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb"] and
         [x["run_id"] for x in additional[:5]]==[52989749420,52990395298,52994080384,52998579259,53004154776] and
         [x["job_id"] for x in additional[:5]]==[164069069045,164071227975,164083689386,164098760170,164117544803] and
         additional[5]==C["preceding1902"] and
         additional[5]["run_id"]==53009048897 and
         additional[5]["job_id"]==164133966168,
         "Additional original source outcomes differ")
    for index,record in enumerate(additional,3):
        entered=document(record["consumption"]);done=document(record["completion"])
        need(record["consumption"]["pin"]==F["post_basis_entries"][index]["pin"] and
             entered["source"]==done["source"]==record["source"] and
             entered["module"]==done["module"]==record["module"] and
             entered["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
             entered["automatic_reentry_allowed"] is False and
             done["source_consumption"]==record["consumption"]["pin"] and
             done["provider_executions"]==0 and record["source"] in ids,
             "Additional original consumption/completion link differs")
        if index==3:
            need(done["accepted"] is False and done["status"]=="FAILED_OR_INCOMPLETE_PRESERVED" and
                 done["actual_stages"]==done["started_stages"]==1 and
                 done["not_run_stages"]==STAGES[1:],"Failed original clock2 scope differs")
        else:
            need(done["accepted"] is True and done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
                 done["actual_stages"]==done["started_stages"]==4 and
                 done["not_run_stages"]==[],"Accepted original24c or repairedclock2 scope differs")
    need(recent_done["accepted"] is True,"The selected local6f47 provider must be four-gate accepted")
    prior_queue=C["preceding_fixed_queue"]
    old_sources=["4f713ce24b7362d985a5bd3d0178d1f714734bb3",
        "d6ffaa829d3183f222733477c9484956cdc45aa3",
        "0382f5497e8824105c94d5fe58310c170c4cfaa5",
        "e30d2edb784e27ee9a662bd16328ef557ff004ac",
        "58f76812bc65a3dbabee7c5afc8f94f35e03ae4a"]
    need(prior_queue["status"]=="ORIGINAL_PARTIAL_QUEUE_ENTRY_ACCOUNTING_BOUND" and
         prior_queue["run_id"]==53021313567 and prior_queue["job_id"]==164175018483 and
         prior_queue["head"]=="6e2a623d7150a200f60ac81111a8003818937e57" and
         prior_queue["source_order"]==old_sources and
         len(prior_queue["entries"])==4 and F["preceding_fixed_queue"]==prior_queue and
         set(old_sources).isdisjoint(QUEUED_SOURCES),
         "Prior fixed queue or new non-reentry scope differs")
    prior_completion=document(prior_queue["completion"])
    need(prior_completion["status"]=="PARTIAL_OR_FAILED_QUEUE_PRESERVED" and
         prior_completion["source_order"]==old_sources and
         prior_completion["accepted"]==old_sources[:3] and
         prior_completion["native_processes"]==13 and
         prior_completion["provider_builds"]==prior_completion["provider_replays"]==0 and
         prior_completion["automatic_retry"] is False and
         prior_completion["final_shared_integrity_errors"]==[],
         "Original partial queue accounting differs")
    for index,record in enumerate(prior_queue["entries"]):
        entered=document(record["consumption"]);done=document(record["completion"])
        need(record["source"]==old_sources[index] and
             record["consumption"]["pin"]==F["post_basis_entries"][9+index]["pin"] and
             entered["source"]==done["source"]==record["source"] and
             entered["module"]==done["module"]==record["module"] and
             entered["schema"]=="p196.root972.local-source-entry.v1" and
             entered["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
             entered["automatic_reentry_allowed"] is False and
             entered["context"]=="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five_v1" and
             entered["fresh_authority"]==C["historical_guard"]["pin"] and
             entered["adapter"]==prior_queue["adapter"] and
             entered["config"]==prior_queue["config"] and
             done["source_consumption"]==record["consumption"]["pin"] and
             done["provider_executions"]==0 and record["source"] in ids,
             "Original consumed queued source receipt differs")
        if index<3:
            need(done["accepted"] is True and done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
                 done["actual_stages"]==done["started_stages"]==4 and done["not_run_stages"]==[],
                 "Original accepted queue leaf lost a gate")
        else:
            need(done["accepted"] is False and done["status"]=="FAILED_OR_INCOMPLETE_PRESERVED" and
                 done["actual_stages"]==done["started_stages"]==1 and
                 done["not_run_stages"]==STAGES[1:],
                 "Original paired source failure was not preserved")
    skipped=document(prior_queue["skipped"])
    need(skipped["status"]=="SKIPPED_DEPENDENCY" and
         skipped["module"]=="P196.Direct196Overflow.COneAOneActualNinePair" and
         skipped["consumption"] is None and skipped["completion"] is None and
         skipped["native_processes"]==0 and skipped["blocked_by"]==[old_sources[3]] and
         old_sources[4] not in ids and old_sources[4] in BASE_ROOT_RESERVED,
         "Original58f skipped/unentered scope differs")
    prior2=C["preceding_fixed_queue2"]
    queue2_sources=[
        "ffb9d481a4a38ec010b4ca9f1a6ea017118062f0",
        "46a77e061a42c14181f8bfd274cd1867e0cb42eb",
        "a060844dafb2edd2fb85ed079c0d6a38896c7f85",
        "a438961c93d4b40707a4db81402d78d895d1c56c",
        "e8c50b0b492e8eb9828aad391840e3f7094bd819"]
    accepted2=[queue2_sources[i] for i in (0,1,3,4)]
    need(prior2["status"]=="ORIGINAL_PARTIAL_QUEUE2_ALL_FIVE_CONSUMED_BOUND" and
         prior2["run_id"]==53031160724 and prior2["job_id"]==164207650509 and
         prior2["head"]=="709277b64a236cb1afaa3218ac0d0348b9a23942" and
         prior2["source_order"]==queue2_sources and len(prior2["entries"])==5 and
         F["preceding_fixed_queue2"]==prior2 and set(queue2_sources).isdisjoint(QUEUED_SOURCES) and
         prior2["guard"]["pin"]["git_blob"]=="502a1e97a17e1a60170aa08ec9b551f90f921b5a" and
         prior2["config"]["git_blob"]=="1029bed9a7316868aa5740baaab915005af749f6" and
         prior2["adapter"]["git_blob"]=="cb90b8297908391019e4750d3fe1bb7ef1838a61",
         "Original queue2 exact five-source accounting differs")
    prior2_guard=document(prior2["guard"])
    need(prior2_guard["root_reserved_sources"]==BASE_ROOT_RESERVED[:len(prior2_guard["root_reserved_sources"])] and
         F["post_basis_entries"][:13]==prior2_guard["post_basis_entries"],
         "Original queue2 guard or retained13 consumption records differ")
    done2=document(prior2["completion"]);result2=document(prior2["result"])
    need(done2["status"]==result2["status"]=="PARTIAL_OR_FAILED_QUEUE_PRESERVED" and
         done2["result"]==prior2["result"]["pin"] and done2["source_order"]==queue2_sources and
         done2["accepted"]==result2["qualified_accepted_sources"]==accepted2 and
         done2["native_processes"]==result2["native_processes"]==17 and
         done2["provider_builds"]==done2["provider_replays"]==
             result2["provider_builds"]==result2["provider_replays"]==0 and
         done2["automatic_retry"] is False and result2["automatic_source_retry"] is False and
         result2["automatic_queue_retry"] is False and
         done2["final_shared_integrity_errors"]==result2["final_shared_integrity_errors"]==[],
         "Original queue2 partial result or zero-provider accounting differs")
    for index,record in enumerate(prior2["entries"]):
        entered=document(record["consumption"]);done=document(record["completion"])
        source=queue2_sources[index];state=result2["targets"][source]
        need(record["source"]==source and record["consumption"]["pin"]==F["post_basis_entries"][13+index]["pin"] and
             entered["source"]==done["source"]==source and
             entered["module"]==done["module"]==record["module"]==state["module"] and
             entered["schema"]=="p196.root972.local-source-entry.v1" and
             entered["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
             entered["automatic_reentry_allowed"] is False and
             entered["context"]=="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five2_v1" and
             entered["adapter"]==prior2["adapter"] and entered["config"]==prior2["config"] and
             entered["fresh_authority"]==prior2["guard"]["pin"] and
             done["source_consumption"]==record["consumption"]["pin"]==state["consumption"] and
             state["completion"]==record["completion"]["pin"] and
             done["provider_executions"]==0 and source in ids,
             "Original queue2 consumed source receipt differs")
        if index==2:
            need(done["accepted"] is False and done["status"]=="FAILED_OR_INCOMPLETE_PRESERVED" and
                 done["actual_stages"]==done["started_stages"]==state["native_processes"]==1 and
                 done["not_run_stages"]==STAGES[1:] and state["status"]=="FAILED_CONSUMED",
                 "Measured actual5 failure and consumed source must remain preserved")
        else:
            need(done["accepted"] is True and done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
                 done["actual_stages"]==done["started_stages"]==state["native_processes"]==4 and
                 done["not_run_stages"]==[] and state["status"]=="ACCEPTED_FOUR_GATES",
                 "Original accepted queue2 leaf lost a gate")
    prior3=C["preceding_fixed_queue3"]
    queue3_sources=[
        "d763f5fc1b6482235e14553f21e68b75fb62ddab",
        "e2d2c53fad7ac81f1690fe213d918a6cb264dd76",
        "41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0",
        "c29fcf45f47990a4db0651b446ef437cec6319c7",
        "00210b496b9558d6cdaabf160ea7ea06b955fde5"]
    accepted3=[queue3_sources[i] for i in (0,1,3,4)]
    need(prior3["status"]=="ORIGINAL_PARTIAL_QUEUE3_ALL_FIVE_CONSUMED_BOUND" and
         prior3["run_id"]==53039924746 and prior3["job_id"]==164236622218 and
         prior3["head"]=="510bdb0092e7387f27442ab60dd7b4fe305544af" and
         prior3["source_order"]==queue3_sources and len(prior3["entries"])==5 and
         F["preceding_fixed_queue3"]==prior3 and set(queue3_sources).isdisjoint(QUEUED_SOURCES) and
         prior3["guard"]["pin"]["git_blob"]=="75ca5508ba9195e873dc92092c4629e40166e8be" and
         prior3["config"]["git_blob"]=="5fb0745959bf6e60b83804b97db27aefe8a32a41" and
         prior3["adapter"]["git_blob"]=="2d854e1744523d4f42a79e3b35bee79a1023aedb",
         "Original queue3 exact five-source accounting differs")
    prior3_guard=document(prior3["guard"])
    need(prior3_guard["root_reserved_sources"]==BASE_ROOT_RESERVED[:len(prior3_guard["root_reserved_sources"])] and
         F["post_basis_entries"][:18]==prior3_guard["post_basis_entries"],
         "Original queue3 guard or retained18 consumption records differ")
    done3=document(prior3["completion"]);result3=document(prior3["result"])
    need(done3["status"]==result3["status"]=="PARTIAL_OR_FAILED_QUEUE_PRESERVED" and
         done3["result"]==prior3["result"]["pin"] and done3["source_order"]==queue3_sources and
         done3["accepted"]==result3["qualified_accepted_sources"]==accepted3 and
         done3["native_processes"]==result3["native_processes"]==17 and
         done3["provider_builds"]==done3["provider_replays"]==
             result3["provider_builds"]==result3["provider_replays"]==0 and
         done3["automatic_retry"] is False and result3["automatic_source_retry"] is False and
         result3["automatic_queue_retry"] is False and
         done3["final_shared_integrity_errors"]==result3["final_shared_integrity_errors"]==[],
         "Original queue3 partial result or zero-provider accounting differs")
    for index,record in enumerate(prior3["entries"]):
        entered=document(record["consumption"]);done=document(record["completion"])
        source=queue3_sources[index];state=result3["targets"][source]
        need(record["source"]==source and record["consumption"]["pin"]==F["post_basis_entries"][18+index]["pin"] and
             entered["source"]==done["source"]==source and
             entered["module"]==done["module"]==record["module"]==state["module"] and
             entered["schema"]=="p196.root972.local-source-entry.v1" and
             entered["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
             entered["automatic_reentry_allowed"] is False and
             entered["context"]=="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five3_v1" and
             entered["adapter"]==prior3["adapter"] and entered["config"]==prior3["config"] and
             entered["fresh_authority"]==prior3["guard"]["pin"] and
             done["source_consumption"]==record["consumption"]["pin"]==state["consumption"] and
             state["completion"]==record["completion"]["pin"] and
             done["provider_executions"]==0 and source in ids,
             "Original queue3 consumed source receipt differs")
        if index==2:
            need(done["accepted"] is False and done["status"]=="FAILED_OR_INCOMPLETE_PRESERVED" and
                 done["actual_stages"]==done["started_stages"]==state["native_processes"]==1 and
                 done["not_run_stages"]==STAGES[1:] and state["status"]=="FAILED_CONSUMED",
                 "Measured G47 history failure and consumed source must remain preserved")
        else:
            need(done["accepted"] is True and done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
                 done["actual_stages"]==done["started_stages"]==state["native_processes"]==4 and
                 done["not_run_stages"]==[] and state["status"]=="ACCEPTED_FOUR_GATES",
                 "Original accepted queue3 leaf lost a gate")
    prior4=C["preceding_fixed_queue4"]
    queue4_sources=[
        "58c3e67027b8d8d69b2b145c344c428b8ad236c1",
        "f9f5620e824293c164cfd44d2a981e62059ddefd",
        "aaa7ab06133679fb256099f5fc4a21eb1324c5bd",
        "16422e69f0822a7499c2984e4151aedc07a31d27",
        "e4d955538e00b1e4865aab7ea369b4d3a8fc05b7"]
    accepted4=[queue4_sources[i] for i in (0,1,4)]
    consumed4=[queue4_sources[i] for i in (0,1,2,4)]
    need(prior4["status"]=="ORIGINAL_PARTIAL_QUEUE4_FOUR_CONSUMED_ONE_SKIPPED_BOUND" and
         prior4["run_id"]==53045501257 and prior4["job_id"]==164255015286 and
         prior4["head"]=="e4d515e3025b956bf1b2d60311b1c75580bb76bd" and
         prior4["source_order"]==queue4_sources and len(prior4["entries"])==4 and
         F["preceding_fixed_queue4"]==prior4 and
         set(consumed4).isdisjoint(QUEUED_SOURCES) and
         set(queue4_sources)&set(QUEUED_SOURCES)=={queue4_sources[3]} and
         prior4["guard"]["pin"]["git_blob"]=="0b8fa816c4f53b1b6f70f9a974295a876c1e9587" and
         prior4["config"]["git_blob"]=="b369b4055c233a71176d2137375b8d1084187f77" and
         prior4["adapter"]["git_blob"]=="dbc104706e091b2a9d876a1d609a5960c7a6d5ba",
         "Original queue4 exact partial source accounting differs")
    prior4_guard=document(prior4["guard"])
    need(prior4_guard["root_reserved_sources"]==BASE_ROOT_RESERVED and
         F["post_basis_entries"][:23]==prior4_guard["post_basis_entries"],
         "Original queue4 guard or retained23 consumption records differ")
    done4=document(prior4["completion"]);result4=document(prior4["result"])
    need(done4["status"]==result4["status"]=="PARTIAL_OR_FAILED_QUEUE_PRESERVED" and
         done4["result"]==prior4["result"]["pin"] and done4["source_order"]==queue4_sources and
         done4["accepted"]==result4["qualified_accepted_sources"]==accepted4 and
         done4["native_processes"]==result4["native_processes"]==13 and
         done4["provider_builds"]==done4["provider_replays"]==
             result4["provider_builds"]==result4["provider_replays"]==0 and
         done4["automatic_retry"] is False and result4["automatic_source_retry"] is False and
         result4["automatic_queue_retry"] is False and
         done4["final_shared_integrity_errors"]==result4["final_shared_integrity_errors"]==[],
         "Original queue4 partial result or zero-provider accounting differs")
    for offset,record in enumerate(prior4["entries"]):
        entered=document(record["consumption"]);done=document(record["completion"])
        source=consumed4[offset];state=result4["targets"][source]
        need(record["source"]==source and record["consumption"]["pin"]==F["post_basis_entries"][23+offset]["pin"] and
             entered["source"]==done["source"]==source and
             entered["module"]==done["module"]==record["module"]==state["module"] and
             entered["schema"]=="p196.root972.local-source-entry.v1" and
             entered["status"]=="ENTERED_RESULT_NOT_YET_KNOWN" and
             entered["automatic_reentry_allowed"] is False and
             entered["context"]=="/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five4_v1" and
             entered["adapter"]==prior4["adapter"] and entered["config"]==prior4["config"] and
             entered["fresh_authority"]==prior4["guard"]["pin"] and
             done["source_consumption"]==record["consumption"]["pin"]==state["consumption"] and
             state["completion"]==record["completion"]["pin"] and
             done["provider_executions"]==0 and source in ids,
             "Original queue4 consumed source receipt differs")
        if source==queue4_sources[2]:
            need(done["accepted"] is False and done["status"]=="FAILED_OR_INCOMPLETE_PRESERVED" and
                 done["actual_stages"]==done["started_stages"]==state["native_processes"]==1 and
                 done["not_run_stages"]==STAGES[1:] and state["status"]=="FAILED_CONSUMED",
                 "Measured firstlive failure and consumed source must remain preserved")
        else:
            need(done["accepted"] is True and done["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
                 done["actual_stages"]==done["started_stages"]==state["native_processes"]==4 and
                 done["not_run_stages"]==[] and state["status"]=="ACCEPTED_FOUR_GATES",
                 "Original accepted queue4 leaf lost a gate")
    skipped4=document(prior4["skipped"])
    need(skipped4==result4["targets"][queue4_sources[3]] and
         skipped4["status"]=="SKIPPED_DEPENDENCY" and
         skipped4["module"]=="P196.Direct196Overflow.COneAOneG47LastHeadNine" and
         skipped4["consumption"] is None and skipped4["completion"] is None and
         skipped4["native_processes"]==0 and skipped4["blocked_by"]==[queue4_sources[2]] and
         queue4_sources[3] not in ids and queue4_sources[3] in BASE_ROOT_RESERVED,
         "Original lasthead skipped/unentered scope differs")
    if ENTRY_READY_PIN is not None:
        exact(ENTRY_READY_PATH,{**ENTRY_READY_PIN,"permissions":0o444})
    return {"reservation":inputs["reservation"]["pin"],"registry":inputs["registry"]["pin"],
            "consumption":descriptor["pin"],"global_consumption":inputs["global_consumption"]["pin"],
            "active_selection":descriptor["pin"],"owner_snapshot":inputs["owner_snapshot"]["pin"],
            "join":descriptor["pin"],"target_unconsumed":True,
            "scope":"PINNED_PREENTRY_SNAPSHOT_QUEUE_DURABLE_ENTRIES_REVALIDATED_SEPARATELY","provider_overlap":0,
            "observed_global_counts":[len(registry),len(global_ids)],"local_consumption_union":len(ids),
            "canonical_registry_adoption_by_this_run":False,"private_task_or_ci_identity_claimed":False,
            "external_original_outcomes":"EXACT_ORIGINAL_GUARD1_TO9_RECORDS_BOUND",
            "active_selection_record_role":"PINNED_GUARD1_TO9_AND_ROOT972_FIXED_FIVE_ALLOCATION",
            "externally_reserved_count":len(reserved),"canonical_global_snapshot_mutated":False,
            "guard_scopes":scope_records,"known_consumed_source_ids":sorted(ids),
            "reserved_source_ids":sorted(reserved),"original_local_overlay":inputs["local_overlay"]["pin"],
            "retained_historical_exclusions":inputs["historical_selection"]["pin"],
            "post_basis_consumed_source_ids":sorted(extra_ids),
            "preceding_run_observation":C["preceding_run"],
            "preceding6f47_observation":C["preceding6f47"],
            "additional_actual_entries":C["additional_actual_entries"],
            "preceding_fixed_queue":prior_queue,"preceding_fixed_queue2":prior2,"preceding_fixed_queue3":prior3,
            "preceding_fixed_queue4":prior4,
            "consumption_scope":"KNOWN_ACTUAL_CONSUMPTION_PLUS_CONSERVATIVE_SELECTED_EXCLUSIONS"}

