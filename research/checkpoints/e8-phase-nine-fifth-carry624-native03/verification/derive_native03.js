function deriveNative03(input,G){
  const clone=x=>JSON.parse(JSON.stringify(x));
  const serialize=x=>JSON.stringify(x,null,2)+"\n";
  const c=input.config, a=c.actual_source, old=JSON.parse(input.outer_text), next=clone(old), changes=[];
  if(serialize(old)!==input.outer_text)throw Error("baseline outer serialization is not exact");
  const set=(path,value,reason)=>{
    const keys=path.split("."),last=keys.pop();let obj=next;
    for(const k of keys)obj=obj[k];
    const exists=Object.prototype.hasOwnProperty.call(obj,last),before=exists?clone(obj[last]):null;
    if(exists&&JSON.stringify(before)===JSON.stringify(value))return;
    changes.push({path,before_exists:exists,before,after:clone(value),reason});
    obj[last]=clone(value);
  };
  const dir=c.control_directory, cp=c.checkpoint, target=c.target_order[0];
  set("branch",c.branch,"New first native attempt branch for the repaired source.");
  set("workflow_path",c.workflow,"Current workflow identity checked against the actual Actions run.");
  set("wrapper.path",dir+"/run_native.py","Exact existing wrapper alias.");
  for(const [key,file]of [["content_transport","restore_carry624.py"],["delta_parts_reconstruction","reassemble_carry624.py"],["packer","pack_native.py"]])
    set("helpers."+key+".path",dir+"/"+file,"Exact existing helper alias.");
  set("proof.source_commit",a.commit,"Admitted LOCAL source commit; no remote GET.");
  set("proof.source_tree",a.tree,"Admitted LOCAL source tree; no remote GET.");
  set("proof.plan_path",a.source_plan_path,"Actual frozen repaired source plan.");
  set("proof.plan_sha256",a.source_plan.sha256,"Actual frozen repaired source plan.");
  set("proof.plan_bytes",a.source_plan.bytes,"Actual frozen repaired source plan.");
  set("proof.source_bundle",{path:dir+"/assets/phase_nine_fifth_carry624_source.bundle",sha256:a.bundle.sha256,bytes:a.bundle.bytes},"Fresh direct alias to admitted opaque source bundle.");
  set("scope.mathematical_sources",[{...clone(input.frozen_plan.modules[target]),git_blob:a.source.git_blob,source_status:"SOURCE_REVIEWED_UNCOMPILED"}],"Exact frozen repaired target record; unchanged imports and endpoints.");
  set("scope.complete_required_accepted_records",{...clone(old.scope.complete_required_accepted_records),path:cp+"/input/REQUIRED_104_RECORDS.json"},"Historical complete104 container retained byte-exact.");
  set("scope.current_required_accepted_records",{path:cp+"/input/CURRENT_REQUIRED_104.json",...c.required104},"Current Fifth-specific closure retained byte-exact.");
  set("scope.historical_required_container_qualification",c.historical_required_container_qualification,"Distinguish historical Sixth annotation from exact current Fifth closure.");
  set("scope.actual_source_semantic_review",c.actual_source_admission,"Root admitted actual repaired source freeze.");
  set("scope.original_freeze_receipt",a.freeze,"Actual source03 original freeze.");
  set("scope.actual_source_original_receipt",c.original_source.publication,"Complete source03 original publication.");
  set("scope.complete_original_source_subtree",{path:c.original_source.subtree.path,tree:c.original_source.subtree.sha,files:c.original_source.subtree.files,audit:c.original_source.whole},"Exact381-file original subtree; reused root audit.");
  set("scope.prepared_source_plan",a.source_plan,"Actual prepared source03 plan.");
  set("scope.source_bundle_only",{git_blob:a.bundle.git_blob,sha256:a.bundle.sha256,bytes:a.bundle.bytes,path:a.bundle.path,source_commit:a.commit,source_tree:a.tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false},"Metadata-only source bundle authority.");
  set("scope.original_preparation",{head:c.original_source.producer.head,run:c.original_source.producer.run,job:c.original_source.producer.job,attempt:1,conclusion:"success",own_log:c.original_source.producer.ownlog},"Actual successful source03 preparation; producer ownlog is unrequested and unnecessary.");
  set("scope.original_source_archives",Object.fromEntries(c.original_source.producer.artifacts.map(x=>[String(x.id),"CONSUMED_FOREVER"])),"Consumed original source03 archives; producer ownlog is not included.");
  set("scope.source_review_roles",[{module:target,review:a.source_genuine,source_API:a.source_api,status:"SOURCE_REVIEWED_UNCOMPILED"}],"Reuse current source repair genuine; no mathematical re-review.");
  set("scope.source_staging",{changed_files:a.changed_files,staging:a.staging,source_validation:a.validation},"Exact current staging records.");
  set("scope.inherited_executed_baseline",{head:c.baseline.commit,tree:c.baseline.tree,run:c.baseline.run,job:c.baseline.job,attempt:1,conclusion:"failure",restore_succeeded:true,strict_source02_failed:true,qualification:c.baseline.qualification,packet:c.baseline.packet,wrapper:c.baseline.wrapper,outer_plan:c.baseline.outer_plan,workflow:c.baseline.workflow,source_strict_failure:c.baseline.source_strict_failure,saved_original_raw:c.baseline.saved_original_raw,terminal:c.baseline.terminal,genuine:c.baseline.genuine,root_adoption:c.baseline.root_adoption,activation_provenance:c.baseline.activation_provenance,all_original_helper_and_gate_algorithms_retained:true},"Executed Fifth native02 controls; restoration succeeded and source02 strict proof failed at redundant omega.");
  set("scope.dispatch",{branch:c.branch,workflow:c.workflow,attempt:1,activation_owner:"ROOT"},"Root-exclusive first native03 activation.");
  set("scope.runtime_source_materialization",{
    aliases:[
      {path:dir+"/assets/phase_nine_fifth_carry624_source.bundle",pin:{git_blob:a.bundle.git_blob,sha256:a.bundle.sha256,bytes:a.bundle.bytes},origin_path:a.bundle.path,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},
      {path:dir+"/assets/FREEZE_RECEIPT.json",pin:a.freeze,origin_path:c.original_source.subtree.path+"/original_output/freeze/FREEZE_RECEIPT.json",mode:"100644",type:"blob",opaque:false,body_read_by_author:true}
    ],original_subtree_preserved:true,all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false
  },"Exact direct source aliases; no bundle body read.");
  set("scope.source_root_binding",c.actual_source_admission,"Current actual source admission.");
  const outer_text=serialize(next),outer_pin=G.textPin(outer_text);
  let workflow_text=input.workflow_text;
  const workflow_changes=[];
  for(const [before,after,reason]of [
    ["e8-hosted-phase-nine-fifth-carry624-02","e8-hosted-phase-nine-fifth-carry624-03","Native03 branch, workflow, job-root and artifact identity."],
    ["e8_phase_nine_fifth_carry624_native02_v1","e8_phase_nine_fifth_carry624_native03_v1","Native03 control and direct alias paths."],
    [c.baseline.outer_plan.sha256,outer_pin.sha256,"Exact new wrapper-plan hash binding."]
  ]){
    const offsets=[];let p=workflow_text.indexOf(before);
    while(p>=0){offsets.push(p);p=workflow_text.indexOf(before,p+before.length);}
    if(!offsets.length)throw Error("missing workflow literal "+before);
    const before_pin=G.textPin(workflow_text);
    workflow_text=workflow_text.split(before).join(after);
    workflow_changes.push({before,after,reason,occurrences:offsets.length,offsets_utf16:offsets,before_pin,after_pin:G.textPin(workflow_text)});
  }
  return {outer:next,outer_text,outer_pin,workflow_text,workflow_pin:G.textPin(workflow_text),
    inverse:{schema:"p196.e8.fifth-carry624-native03.exact-control-inverses.v1",
      old_outer:c.baseline.outer_plan,new_outer:outer_pin,
      outer_serialization:"JSON.stringify(value,null,2) plus newline, preserving parsed key insertion order.",
      outer_groups:changes,
      old_workflow:c.baseline.workflow,new_workflow:G.textPin(workflow_text),workflow_groups:workflow_changes,
      unchanged_wrapper:c.baseline.wrapper,all_executable_function_bodies_unchanged:true}
  };
}
