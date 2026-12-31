# Disabled queue5 component. Original queue3 metadata only; no network or execution.
# Insertion uses the existing runner's need, pin, D and POLICY bindings.
QUEUE3_ORIGINAL_CONTEXT_PINS = {
    "queue_ready": {
        "bytes": 770528,
        "sha256": "55e9c7f70cff0c4630cb1d09cde8490da091c5f68c2d4a5c3ef25989879adb98",
        "git_blob": "859603418e0de9dc87bb0061928be031672174e9"
    },
    "provider_plan": {
        "bytes": 236847,
        "sha256": "6c8bf27b7b3080c2a9bef4aa37deb485051a1bbca774136681c67506666b7ad8",
        "git_blob": "5110a478ff89d3b211ddb70fa2e241c9845dd900"
    },
    "config": {
        "bytes": 222443,
        "sha256": "8e2d42f5722ef0183520e0e5d1775177cfff3c02ebb2cbf0e3de5f7f3032aaf7",
        "git_blob": "5fb0745959bf6e60b83804b97db27aefe8a32a41"
    },
    "selection": {
        "bytes": 49275,
        "sha256": "4c9dd923f8d44896d352cba2c18c769da4d09f658b2c07e46af09fcd18451154",
        "git_blob": "e37fb108d73d8b1917297610882ff5c9640eb2b8"
    },
    "guard": {
        "bytes": 178837,
        "sha256": "17c3cc365e80cf62d9ae933a0999c0bbf01baf7f1a854b9f70dfd33e3c81fb4e",
        "git_blob": "75ca5508ba9195e873dc92092c4629e40166e8be"
    },
    "adapter": {
        "bytes": 56979,
        "sha256": "a4936dccc6bf8eeebbba9200aa6ccac4de2bdb67f355254b02ae3921252d6e1c",
        "git_blob": "2d854e1744523d4f42a79e3b35bee79a1023aedb"
    },
    "queue_result": {
        "bytes": 14925,
        "sha256": "8ff70ddc02e98bd37dbf1dea9b2f072d3e0136c18dbcc4d6b10587287d2d26a1",
        "git_blob": "2dbc88fb3009e1ea54ad5a161717907c9df8f3b3"
    },
    "queue_completion": {
        "bytes": 850,
        "sha256": "9f85d7a5790abaac92882c918828a70b79abdd9d962f71a9cf6ea22977988125",
        "git_blob": "29b51cc69ee2838cd5355661b405f608b7dac4d8"
    },
    "queue_started": {
        "bytes": 988,
        "sha256": "bcb4f661874759d745f89f28fb00081b2ece13ecdc305b186f1108112ac0db18",
        "git_blob": "a5c245201b6332102d830dfe424616af88622b9e"
    },
    "publication_manifest": {
        "bytes": 651312,
        "sha256": "9358e4f92ab9dc5aba595cbaefe90a7fec949fca473c49d16e839f31dec3e9b5",
        "git_blob": "258bd4a92def83f3e83361c725c19494a8a49bdc"
    },
    "custody_adoption": {
        "bytes": 4077,
        "sha256": "22831740be6eeac1fb4e06cb4283b76cc8211b3ae389f3704c1253fa34c57b12",
        "git_blob": "b96d073ec2ada55743f9c2f685e9754ddacd3eec"
    }
}
QUEUE3_METADATA_ONLY = {
    "P196.Direct196Overflow.COneAOneFiveParentFinite": {
        "source": {
            "bytes": 2672,
            "sha256": "948e810edb659adc066b348aa7581c66373e499a36d2b26f1710c5b692fca0bc",
            "git_blob": "46a77e061a42c14181f8bfd274cd1867e0cb42eb"
        },
        "object": {
            "bytes": 83952,
            "sha256": "a603fa6f32cc1a9d882d6bffd36e59b521a2a8300ffc110ee98a92d79fd809a1",
            "git_blob": "0f4de2093545ab48634878e988382a1843d3a66a"
        }
    },
    "P196.Direct196Overflow.COneAOneFiveParentActual": {
        "source": {
            "bytes": 7953,
            "git_blob": "d763f5fc1b6482235e14553f21e68b75fb62ddab",
            "sha256": "a31e28c6d08d4cb8d0fdcd3eeeb9ad500ee91da319ec69f888334f05d85dcd9a"
        },
        "object": {
            "bytes": 1165856,
            "git_blob": "e98ebf15de1cd66915b470c9b71858311848bd31",
            "sha256": "16713d4b1a6ee95295eec7feec1af717bdf5262fdd77e7c7ceea5dfe31105596"
        }
    }
}

def queue3_same_pin(left,right):
    return all(left.get(k)==right.get(k) for k in ("bytes","sha256","git_blob"))

def queue3_original_shared_intersection(old_providers,base,old_config,P):
    """Verify all original88 pairs independently; copy only the required intersection."""
    old=old_providers["providers"]
    selected=P["providers"]
    excluded={"P196.Direct196Overflow.COneAOneFiveParentFinite"}
    need(len(old)==88 and old_providers["pending_provider_count"]==0 and
         set(old_config["provider_basis"]["providers"])==set(old) and
         base["provider_count"]==base["initial_provider_count"]==88 and
         len(base["context_files"])==191 and
         len({r["path"] for r in base["context_files"]})==191 and
         len(base["restored_accepted_objects"])==88 and
         {r["module"] for r in base["restored_accepted_objects"]}==set(old),
         "Exact original88 metadata/context differs")
    need(set(old)-set(selected)==excluded and len(set(old)&set(selected))==87 and
         not (set(QUEUE3_METADATA_ONLY)&set(selected)),
         "Original queue3 metadata-only rows leaked into the selected provider union")
    for name,provider in old.items():
        rows=[r for r in base["restored_accepted_objects"] if r["module"]==name]
        need(len(rows)==1,"Original queue3 provider pair not unique")
        item=rows[0]
        need(item["source_git_blob"]==provider["source"]["git_blob"] and
             item["source_identity"]["bytes"]==provider["source"]["bytes"] and
             item["source_identity"]["sha256"]==provider["source"]["sha256"] and
             item["source_identity"]["permissions"]==0o444 and
             item["object_git_blob"]==provider["object"]["git_blob"] and
             item["bytes"]==provider["object"]["bytes"] and
             item["sha256"]==provider["object"]["sha256"] and
             item["permissions"]==0o444 and item["provider_compilation_or_replay"] is False and
             old_config["provider_basis"]["providers"][name]==
                 {"source":provider["source"],"object":provider["object"]},
             "Original queue3 source/object metadata differs")
        if name in excluded:
            expected=QUEUE3_METADATA_ONLY[name]
            need(queue3_same_pin(provider["source"],expected["source"]) and
                 queue3_same_pin(provider["object"],expected["object"]),
                 "Unselected original finite metadata identity differs")
        else:
            current=selected[name]
            need(queue3_same_pin(current["source"],provider["source"]) and
                 queue3_same_pin(current["object"],provider["object"]) and
                 current["imports"]==provider["imports"],
                 "Shared queue3 source/object/import identity differs")
            for field in ("audit","imported_audit","contracts",
                          "theorem_endpoints","definition_endpoints"):
                need(current.get(field)==provider.get(field),
                     "Shared queue3 public metadata differs: "+field)
    return sorted(set(old)&set(selected))

def queue3_original_leaf_intersection(ready,old_providers,old_selection,P):
    """Keep the two original nonimport rows as metadata; acquire neither object."""
    rows=ready["restored_accepted_objects"]
    modules={r["module"] for r in rows}
    selected=P["providers"]
    need(len(modules)==len(rows) and modules-set(selected)==set(QUEUE3_METADATA_ONLY) and
         not (set(QUEUE3_METADATA_ONLY)&set(selected)),
         "Original queue3 leaf metadata-only scope differs")
    old_targets={r["module"]:r for r in old_selection["targets"]}
    for item in rows:
        name=item["module"]
        if name in QUEUE3_METADATA_ONLY:
            expected=QUEUE3_METADATA_ONLY[name]
            need(item["source_git_blob"]==expected["source"]["git_blob"] and
                 item["source_identity"]["bytes"]==expected["source"]["bytes"] and
                 item["source_identity"]["sha256"]==expected["source"]["sha256"] and
                 item["object_git_blob"]==expected["object"]["git_blob"] and
                 item["bytes"]==expected["object"]["bytes"] and
                 item["sha256"]==expected["object"]["sha256"] and
                 item["provider_compilation_or_replay"] is False,
                 "Original nonimport source/object identity differs")
            continue
        provider=selected[name]
        original_imports=(old_providers["providers"][name]["imports"]
            if name in old_providers["providers"] else old_targets[name]["spec"]["source_imports"])
        need(item["source_git_blob"]==provider["source"]["git_blob"] and
             item["source_identity"]["bytes"]==provider["source"]["bytes"] and
             item["source_identity"]["sha256"]==provider["source"]["sha256"] and
             item["object_git_blob"]==provider["object"]["git_blob"] and
             item["bytes"]==provider["object"]["bytes"] and
             item["sha256"]==provider["object"]["sha256"] and
             item["provider_compilation_or_replay"] is False and
             provider["imports"]==original_imports,
             "Selected queue3 leaf intersection identity differs")
    return sorted(modules&set(selected))

def verify_queue3_provider(descriptor,P,B,raw,module):
    """Validate one of three exact original queue3 results; no execution or network."""
    original_order=[
        "d763f5fc1b6482235e14553f21e68b75fb62ddab",
        "e2d2c53fad7ac81f1690fe213d918a6cb264dd76",
        "41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0",
        "c29fcf45f47990a4db0651b446ef437cec6319c7",
        "00210b496b9558d6cdaabf160ea7ea06b955fde5"]
    rules={
        "P196.Direct196Overflow.COneAOneG42PairedHistory":(1,[1,0,2,1],1),
        "P196.Direct196Overflow.COneAOneG42EightGrandparentsFinite":(3,[3,0,6,3],3),
        "P196.Direct196Overflow.COneAOneG47ParentFinite":(4,[3,0,6,3],3)}
    need(module in rules,"Unselected original queue provider")
    index,events,declarations=rules[module];source=original_order[index]
    wanted_roles={"source","audit","imported_axiom","plan","target","report","completion",
        "source_consumption","ready","promotion","accepted_object","publication_manifest",
        "queue_result","queue_completion","queue_ready","queue_started","config","adapter","guard",
        "selection","provider_plan","stage_compile","stage_default_replay",
        "stage_imported_axiom_audit","stage_full_literal_audit","custody_adoption","qualified_row"}
    need(set(raw)==set(descriptor["files"])==wanted_roles and
         descriptor["schema"]=="p196.original-queue3-four-gate-copied-provider.v1" and
         descriptor["status"]=="LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY" and
         descriptor["module"]==module and descriptor["source"]["git_blob"]==source and
         descriptor["query_events"]==events and descriptor["provider_execution_permitted"] is False and
         descriptor["canonical_registry_promotion"] is False,
         "Original queue provider descriptor differs or remains pending")
    for role,data in raw.items():
        need(pin(data)==descriptor["files"][role]["pin"],"Original queue input identity differs: "+role)
    for role,expected in QUEUE3_ORIGINAL_CONTEXT_PINS.items():
        need(pin(raw[role])==expected,"Pinned original queue3 context differs: "+role)
    def doc(role):
        return D.unique(raw[role])
    def bound(role,want):
        got=pin(raw[role])
        need(got["bytes"]==want["bytes"] and got["sha256"]==want["sha256"] and
             ("git_blob" not in want or got["git_blob"]==want["git_blob"]),
             "Original queue evidence link differs: "+role)
        return got
    need(descriptor["original_run"]=={"run_id":53039924746,"job_id":164236622218,
        "head":"510bdb0092e7387f27442ab60dd7b4fe305544af"},
        "Wrong original queue run")
    publication=doc("publication_manifest")
    need(publication["schema"]=="P196_ROOT972_FIXED_FIVE_ORIGINAL_BLOB_MANIFEST_V1" and
         publication["repository"]=="taco-jpg/p196-algorithm" and
         publication["original_run"]==53039924746 and publication["original_job"]==164236622218 and
         publication["original_head"]==descriptor["original_run"]["head"] and
         publication["publication_run"]==descriptor["publication_run"]["run_id"] and
         publication["fixed_source_order"]==original_order and
         publication["original_artifact"]["artifact"]==18360551858 and
         publication["original_archive"]["bytes"]==18122872 and
         publication["original_archive"]["sha256"]=="d6773da30a72cf25d95cc378b2a12320b7aa028c28327f164bc1eebf375f787b",
         "Original queue publication custody differs")
    for role in ("report","completion","source_consumption","ready","promotion","accepted_object",
                 "stage_compile","stage_default_replay","stage_imported_axiom_audit","stage_full_literal_audit",
                 "queue_result","queue_completion","queue_ready","queue_started"):
        published_role=role if role.startswith("queue_") else source+"/"+role
        matches=[r for r in publication["selected"] if r["role"]==published_role]
        need(len(matches)==1 and matches[0]["original"]==descriptor["files"][role]["pin"],
             "Original queue publication member differs: "+role)
    work=[r for r in publication["selected"] if r["role"]==source+"/work_object"]
    need(len(work)==1 and work[0]["original"]==descriptor["object"]==
         descriptor["files"]["accepted_object"]["pin"],"Original queued object aliases differ")
    queue=doc("queue_result");queue_done=doc("queue_completion");base=doc("queue_ready")
    start=doc("queue_started");old_config=doc("config");old_guard=doc("guard")
    old_selection=doc("selection");old_providers=doc("provider_plan")
    need([r["source"]["git_blob"] for r in old_selection["targets"]]==original_order and
         queue_done["source_order"]==start["source_order"]==base["source_order"]==original_order,
         "Original queue source order differs")
    qualified=[original_order[i] for i in (0,1,3,4)]
    need(queue["schema"]=="p196.root972.fixed-five-queue-result.v1" and
         queue["status"]==queue_done["status"]=="PARTIAL_OR_FAILED_QUEUE_PRESERVED" and
         queue["qualified_accepted_sources"]==queue_done["accepted"]==qualified and
         queue["native_processes"]==queue_done["native_processes"]==17 and
         queue["provider_builds"]==queue["provider_replays"]==
             queue_done["provider_builds"]==queue_done["provider_replays"]==0 and
         queue["final_shared_integrity_errors"]==queue_done["final_shared_integrity_errors"]==[] and
         queue["automatic_source_retry"] is False and queue["automatic_queue_retry"] is False and
         queue_done["automatic_retry"] is False and source in qualified and
         queue["targets"][original_order[2]]["status"]=="FAILED_CONSUMED" and
         queue["targets"][source]["status"]=="ACCEPTED_FOUR_GATES",
         "Original partial qualification or non-reentry accounting differs")
    bound("queue_result",queue_done["result"])
    for role in ("config","adapter","selection"):
        bound(role,queue[role]);bound(role,base[role])
    bound("queue_ready",queue["initial_ready"]);bound("queue_ready",start["ready"])
    bound("config",start["config"]);bound("selection",start["selection"])
    bound("guard",old_config["fresh_authority"]["pin"])
    bound("provider_plan",old_config["provider_plan"]["pin"])
    bound("selection",old_config["selection"]["pin"])
    bound("adapter",old_config["adapter_pin"])
    need(old_config["context"]==base["context"]==
         "/workspace/scratch/5c8c105226cc/local_firstentry_646137_v2/contexts/fixed_five3_v1" and
         old_guard["targets"]==[{"source":s["source"]["git_blob"],"module":s["module"]}
                               for s in old_selection["targets"]] and
         len(old_providers["providers"])==88 and old_providers["pending_provider_count"]==0 and
         base["schema"]=="p196.root972.fixed-five-shared-preparation.v1" and
         base["status"]=="PASS_COPY_ONLY_FIXED_FIVE_PREPARATION_UNENTERED" and
         base["provider_count"]==base["initial_provider_count"]==88 and
         len(base["context_files"])==191 and base["promoted"]==[] and
         base["runtime_records"]==B["runtime_records"] and len(base["runtime_records"])==1497,
         "Original queue context or provider scope differs")
    queue3_original_shared_intersection(old_providers,base,old_config,P)
    fixed=old_selection["targets"][index]
    need(fixed["module"]==module and fixed["source"]==descriptor["source"] and
         fixed["events"]==events and fixed["queue_dependencies"]==[],
         "Original queued source contract differs")
    spec=doc("target")
    need(fixed["spec"]==spec and spec["module"]==module and spec["source_git_sha1"]==source and
         [len(spec[k+"_queries"]) for k in ("source","imported_axiom","audit")]==[events[0],events[2],events[3]] and
         spec["literal_declarations"]==declarations and spec["required_leaf_stage_count"]==4 and
         spec["required_leaf_stage_order"]==list(POLICY.STAGES),
         "Original queued query/literal contract differs")
    for role in ("source","audit","imported_axiom","plan"):
        got=bound(role,fixed["files"][role]["pin"])
        if role!="plan":
            need(got["git_blob"]==spec[role+"_git_sha1"] and
                 [got["bytes"],got["sha256"]]==spec[role+"_pin"],
                 "Original queued source or full audit changed")
        else:need(got["git_blob"]==spec["source_plan_git_sha1"],"Original mathematical plan changed")
    bound("target",fixed["files"]["spec"]["pin"])
    original_targets=[r for r in doc("plan")["targets"] if r["module"]==module]
    need(len(original_targets)==1 and original_targets[0]["source"]==descriptor["source"] and
         original_targets[0]["audit"]==fixed["full"] and
         original_targets[0]["imported_audit"]==fixed["imported"],
         "Original mathematical target tuple differs")
    report=doc("report");done=doc("completion");marker=doc("source_consumption")
    ready=doc("ready");promotion=doc("promotion")
    POLICY.verify_completed_gate_rows(report,done,source,module)
    bound("report",done["result"]);bound("source_consumption",done["source_consumption"])
    bound("source_consumption",report["source_consumption"]["pin"])
    bound("source_consumption",queue["targets"][source]["consumption"])
    bound("completion",queue["targets"][source]["completion"])
    need(marker["schema"]=="p196.root972.local-source-entry.v1" and
         marker["source"]==source and marker["module"]==module and
         marker["automatic_reentry_allowed"] is False and marker["context"]==base["context"],
         "Original durable queue source entry differs")
    for role in ("config","adapter"):
        bound(role,marker[role]);bound(role,ready[role])
    for field in ("fresh_authority","reservation","current_consumption"):bound("guard",marker[field])
    bound("ready",marker["ready"]);bound("ready",marker["fixed_queue_ready"])
    bound("queue_started",marker["queue_started"])
    bound("ready",report["fixed_queue_context"]["ready"])
    bound("queue_ready",report["fixed_queue_context"]["initial_ready"])
    prior=[p for p in queue["promotions"] if original_order.index(p["source"]["git_blob"])<index]
    need([p["source"]["git_blob"] for p in prior]==[s for s in qualified if original_order.index(s)<index] and
         ready["promoted"]==prior==report["fixed_queue_context"]["prior_promotions"] and
         ready["schema"]=="p196.root972.fixed-queue-leaf-ready.v1" and
         ready["status"]=="PASS_SAME_SHARED_CONTEXT_LEAF_UNENTERED" and
         ready["source"]==source and ready["module"]==module and ready["context"]==base["context"] and
         ready["selected_target"]==spec and ready["runtime_records"]==base["runtime_records"] and
         ready["provider_count"]==len(ready["restored_accepted_objects"])==88+len(prior) and
         len(ready["context_files"])==191+len(prior) and
         report["fixed_queue_context"]["initial_provider_count"]==88 and
         report["fixed_queue_context"]["effective_provider_count"]==88+len(prior),
         "Original per-leaf queued preparation differs")
    expected_pairs={r["module"]:r for r in base["restored_accepted_objects"]}
    for pr in prior:
        old_target=next(r for r in old_selection["targets"] if r["source"]==pr["source"])
        need(pr["module"]==old_target["module"] and pr["status"]=="FOUR_GATE_OBJECT_REUSED_NO_REPLAY" and
             pr["native_provider_calls"]==0 and pr["protected_shared_object"]["permissions"]==0o444,
             "Historical same-queue prior promotion differs")
        expected_pairs[pr["module"]]={"source_git_blob":pr["source"]["git_blob"],
            "source_identity":{"bytes":pr["source"]["bytes"],"sha256":pr["source"]["sha256"],"permissions":0o444},
            "object_git_blob":pr["protected_shared_object"]["git_blob"],
            "bytes":pr["protected_shared_object"]["bytes"],"sha256":pr["protected_shared_object"]["sha256"]}
    need({r["module"] for r in ready["restored_accepted_objects"]}==set(expected_pairs),
         "Original per-leaf provider modules differ")
    for item in ready["restored_accepted_objects"]:
        want=expected_pairs[item["module"]]
        need(all(item[k]==want[k] for k in ("source_git_blob","source_identity","object_git_blob","bytes","sha256")) and
             item["provider_compilation_or_replay"] is False and item["permissions"]==0o444,
             "Original per-leaf provider pair changed")
    queue3_original_leaf_intersection(ready,old_providers,old_selection,P)
    for role in ("source","audit","imported_axiom"):
        records=[r for r in ready["context_files"] if r["path"]=="work/source/"+spec[role+"_path"]]
        need(len(records)==1 and records[0]["bytes"]==pin(raw[role])["bytes"] and
             records[0]["sha256"]==pin(raw[role])["sha256"] and records[0]["permissions"]==0o444,
             "Original per-leaf source/audit preparation differs")
    for i,stage in enumerate(report["stages"]):
        kind=stage["kind"];label="01_"+module+("_default_same_object_replay" if kind=="default_replay" else "_"+kind)
        need(stage["label"]==label and stage["log"]["path"]=="logs/"+label+".log" and stage["started"] is True and
             stage.get("query_outputs",0)==events[i] and stage["effective_limits"]["cpu_count"]==1 and
             stage["effective_limits"]["cpu_seconds"]==600 and
             stage["effective_limits"]["memory_bytes"]==8589934592 and
             0<float(stage["effective_limits"]["wall_seconds"])<=600,
             "Original queued stage event or resource contract differs")
        bound("stage_"+kind,stage["log"])
    objects=[r for r in report["generated_objects_preserved"] if r["module"]==module]
    modules=[r for r in report["modules"] if r["module"]==module]
    need(len(objects)==len(modules)==1 and objects[0]["component_accepted"] is True and
         objects[0]["path"]=="objects/"+spec["object_relative_path"] and modules[0]["accepted"] is True and
         [modules[0]["source_query_count"],modules[0]["imported_axiom_query_count"],
          modules[0]["full_audit_query_count"]]==[events[0],events[2],events[3]],
         "Original queued object was not accepted")
    object_pin=bound("accepted_object",objects[0])
    bound("accepted_object",modules[0]["compiled_object"])
    need(object_pin==descriptor["object"] and objects[0]["logical_git_blob"]==object_pin["git_blob"] and
         promotion in queue["promotions"] and promotion["source"]==descriptor["source"] and
         promotion["module"]==module and promotion["status"]=="FOUR_GATE_OBJECT_REUSED_NO_REPLAY" and
         promotion["native_provider_calls"]==0 and promotion["protected_shared_object"]["permissions"]==0o444 and
         all(all(promotion[field][k]==object_pin[k] for k in object_pin)
             for field in ("original_object","protected_shared_object","archive")),
         "Original queued object promotion/aliases differ")
    for role,field in (("report","report"),("completion","completion"),("source_consumption","source_consumption")):
        bound(role,promotion["authority"][field])
    need(promotion["authority"]["source"]==descriptor["source"] and
         promotion["authority"]["object"]==object_pin and
         promotion["authority"]["provider_replay_allowed"] is False and
         promotion["authority"]["canonical_registry_admission"] is False,
         "Original queued promotion authority differs")
    provider=P["providers"][module];custody=doc("custody_adoption")
    need(provider==doc("qualified_row") and
         provider["status"]=="LEAN_VERIFIED_ORIGINAL_ACCEPTED_OBJECT_COPY_ONLY" and
         provider["source"]==descriptor["source"] and provider["object"]==object_pin and
         provider["authority"]["kind"]=="ORIGINAL_ROOT972_NATIVE_ALL_FOUR_GATES" and
         provider["authority"]["run_id"]==53039924746 and provider["authority"]["job_id"]==164236622218 and
         provider["authority"]["native_report"]==pin(raw["report"]) and
         provider["authority"]["completion"]==pin(raw["completion"]) and
         provider["authority"]["source_consumption"]==pin(raw["source_consumption"]) and
         provider["authority"]["original_promotion"]==pin(raw["promotion"]) and
         provider["authority"]["publication_manifest"]==pin(raw["publication_manifest"]) and
         provider["authority"]["custody_adoption"]==pin(raw["custody_adoption"]) and
         provider["authority"]["provider_replay_allowed"] is False and
         custody["schema"]=="P196_QUEUE3_ORIGINAL_CUSTODY_ADOPTION_V1" and
         custody["status"]=="ORIGINAL_FOUR_ACCEPTED_OBJECTS_CUSTODY_VERIFIED_NO_REPLAY" and
         custody["original_run"]==53039924746 and custody["original_job"]==164236622218 and
         custody["publication_run"]==descriptor["publication_run"]["run_id"] and
         custody["publication_job"]==descriptor["publication_run"]["job_id"] and
         custody["manifest"]==pin(raw["publication_manifest"]) and
         custody["qualified_sources"]==qualified and custody["failed_consumed_source"]==original_order[2] and
         custody["native_calls"]==custody["provider_replays"]==0 and
         {"source":source,"module":module,"object":object_pin} in custody["objects"],
         "Selected literal Root copied-provider row or custody authority differs")
    return {"module":module,"source_git_blob":source,"object_git_blob":object_pin["git_blob"],
        "bytes":object_pin["bytes"],"sha256":object_pin["sha256"],"permissions":0o444,
        "source_identity":{"bytes":descriptor["source"]["bytes"],"sha256":descriptor["source"]["sha256"],"permissions":0o444},
        "provider_compilation_or_replay":False,"copied_from_prepared_ready":pin(raw["ready"])}
