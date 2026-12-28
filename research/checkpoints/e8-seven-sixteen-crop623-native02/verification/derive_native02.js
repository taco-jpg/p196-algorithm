function deriveLeading716Native02(input,G){
 const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
 const c=input.config,a=c.actual_source,old=JSON.parse(input.outer_text),next=clone(old),groups=[];
 if(!a||!c.actual_source_admission||!c.original_source)throw Error("Actual SOURCE02 admission is mandatory before derivation.");
 if(json(old)!==input.outer_text)throw Error("Exact baseline outer serialization required.");
 if(c.baseline.commit!=="31f4cdb944d73af0bb29b4f591ee3da1becff8f6"||c.baseline.run!==52225799175||c.baseline.job!==161502014900)throw Error("Executed Leading716 native01 baseline required.");
 if(a.source.git_blob!=="33ef4d12451c2064fc0b31e7c9c15c88109afb9d")throw Error("Exact reviewed SOURCE02 only.");
 if(c.target_order.length!==1||c.target_order[0]!=="P196.NeutralNineCap.EightBulkSevenSixteenSecondCover")throw Error("Exact one-target cohort required.");
 const set=(path,value,reason)=>{
  const keys=path.split("."),last=keys.pop();let at=next;
  for(const k of keys){if(!Object.prototype.hasOwnProperty.call(at,k))throw Error("Missing enclosing field "+path);at=at[k];}
  const exists=Object.prototype.hasOwnProperty.call(at,last),before=exists?clone(at[last]):null;
  if(exists&&JSON.stringify(before)===JSON.stringify(value))return;
  groups.push({path,before_exists:exists,before,after:clone(value),reason});at[last]=clone(value);
 };
 const dir=c.control_directory,cp=c.checkpoint,target=c.target_order[0];
 set("branch",c.branch,"First native02 branch for the repaired SOURCE02.");
 set("workflow_path",c.workflow,"Current branch-specific workflow identity.");
 set("cohort_id",c.cohort_id,"Fresh native02 result directory identity.");
 set("wrapper.path",dir+"/run_native.py","Exact executed wrapper body under the new control path.");
 for(const [key,file]of [["content_transport","restore_crop623.py"],["delta_parts_reconstruction","reassemble_crop623.py"],["packer","pack_native.py"]])
  set("helpers."+key+".path",dir+"/"+file,"Exact executed helper alias; algorithm and limits unchanged.");
 set("proof.source_commit",a.commit,"Admitted LOCAL source commit; remote source-object fetch prohibited.");
 set("proof.source_tree",a.tree,"Admitted LOCAL source tree; remote source-object fetch prohibited.");
 set("proof.plan_path",a.source_plan_path,"Exact actually frozen SOURCE02 proof plan.");
 set("proof.plan_sha256",a.source_plan.sha256,"Exact actually frozen SOURCE02 proof plan.");
 set("proof.plan_bytes",a.source_plan.bytes,"Exact actually frozen SOURCE02 proof plan.");
 set("proof.source_bundle",{path:dir+"/assets/seven_sixteen_crop623_source.bundle",bytes:a.bundle.bytes,sha256:a.bundle.sha256},"Direct alias to the already-collected opaque source bundle.");
 set("scope.mathematical_sources",[{module:target,path:input.frozen_plan.modules[target].path,git_blob:a.source.git_blob,sha256:a.source.sha256,bytes:a.source.bytes,endpoints:clone(input.frozen_plan.modules[target].endpoints),source_status:"SOURCE_REVIEWED_UNCOMPILED"}],"Exact SOURCE02 bytes and unchanged two endpoint names.");
 set("scope.complete_required_accepted_records",{...clone(old.scope.complete_required_accepted_records),path:cp+"/input/REQUIRED_101_RECORDS.json"},"Exact complete101 accepted-record container unchanged.");
 set("scope.native_prefix","e8-native-fixed-crop623-"+c.cohort_id+"-","Matches the unchanged wrapper's cohort-specific native history prefix.");
 set("scope.actual_source_root_acceptance",c.actual_source_admission,"Root-admitted actual SOURCE02 freeze.");
 set("scope.original_freeze_receipt",a.freeze,"Actual SOURCE02 freeze receipt.");
 set("scope.actual_source_original_receipt",c.original_source.publication,"Complete SOURCE02 original output publication.");
 set("scope.original_preparation",{head:c.original_source.producer.head,run:c.original_source.producer.run,job:c.original_source.producer.job,source_freeze:a.freeze,attempt:1,own_log:c.original_source.producer.ownlog},"Actual successful SOURCE02 preparer; exact ownlog disposition.");
 set("scope.original_source_collector",clone(c.original_source.collector),"Actual first SOURCE02 collector and exact consumed-original custody.");
 set("scope.original_source_archives",Object.fromEntries(c.original_source.artifacts.map(x=>[String(x.id),"CONSUMED_FOREVER"])),"Consumed source originals remain root-owned; no second request.");
 set("scope.complete_original_source_subtree",{path:c.original_source.subtree.path,tree:c.original_source.subtree.tree,ordinary_files:c.original_source.subtree.files,audit:c.original_source.whole,semantic_admission:c.actual_source_admission,original_publication:c.original_source.publication},"Complete audited original SOURCE02 subtree explicitly grafted onto fixed ROOT159.");
 set("scope.prepared_source_plan",a.source_plan,"Actual SOURCE02 frozen plan.");
 set("scope.source_bundle_only",{git_blob:a.bundle.git_blob,sha256:a.bundle.sha256,bytes:a.bundle.bytes,bundle_base:input.frozen_plan.base_commit,path:a.bundle.path,source_commit:a.commit,source_tree:a.tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false},"Retained original opaque bundle authority; metadata-only author binding.");
 set("scope.source_author_packet",c.source_packet,"Current reviewed SOURCE02 author packet.");
 set("scope.source_review_roles",[{module:target,source:a.source,review:a.source_genuine,source_API:a.source_api,status:"SOURCE_REVIEWED_UNCOMPILED",source_review_custody:c.source_genuine_custody,actual_frozen_source_admission:c.actual_source_admission}],"Current source repair review and actual freeze authority; no proof re-review.");
 set("scope.source_staging",clone(a.staging_bindings),"Exact current original staging, validation and commit-record bindings.");
 set("scope.dispatch",{branch:c.branch,workflow:c.workflow,attempt:1,activation_owner:"ROOT"},"Root-exclusive first native02 activation.");
 set("scope.inherited_executed_baseline",clone(c.baseline),"Actually executed native01: restoration succeeded, SOURCE01 strict gate failed; no acceptance inferred.");
 set("scope.runtime_source_materialization",{status:"DIRECT_BLOB_LEAVES_SELECTED_NO_RUNTIME_CLAIM",aliases:[
  {path:dir+"/assets/seven_sixteen_crop623_source.bundle",pin:{git_blob:a.bundle.git_blob,sha256:a.bundle.sha256,bytes:a.bundle.bytes},origin_path:a.bundle.path,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},
  {path:dir+"/assets/FREEZE_RECEIPT.json",pin:a.freeze,origin_path:c.original_source.subtree.path+"/original_output/freeze/FREEZE_RECEIPT.json",mode:"100644",type:"blob",opaque:false,body_read_by_author:true}
 ],original_subtree_preserved:true,reason:"Fresh direct source aliases and complete audited SOURCE02 graft; original byte and length guards remain unchanged.",all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false},"Current direct aliases avoid dependence on implicit original-subtree checkout.");
 const outer_text=json(next),outer_pin=G.textPin(outer_text),workflow_groups=[];let workflow_text=input.workflow_text;
 for(const [before,after,reason]of [
  ["e8-hosted-seven-sixteen-crop623-01","e8-hosted-seven-sixteen-crop623-02","New branch, workflow, job-root, concurrency and artifact identity."],
  ["e8_seven_sixteen_crop623_native01_v1","e8_seven_sixteen_crop623_native02_v1","Current control and direct source-alias paths."],
  [c.baseline.outer_plan.sha256,outer_pin.sha256,"Exact current outer plan digest."]
 ]){
  const offsets=[];let at=workflow_text.indexOf(before);
  while(at>=0){offsets.push(at);at=workflow_text.indexOf(before,at+before.length);}
  if(!offsets.length)throw Error("Missing workflow group "+before);
  const before_pin=G.textPin(workflow_text);workflow_text=workflow_text.split(before).join(after);
  workflow_groups.push({before,after,reason,occurrences:offsets.length,offsets_utf16:offsets,before_pin,after_pin:G.textPin(workflow_text)});
 }
 return{outer:next,outer_text,outer_pin,workflow_text,workflow_pin:G.textPin(workflow_text),wrapper_text:input.wrapper_text,wrapper_pin:G.textPin(input.wrapper_text),inverse:{
  schema:"p196.e8.leading716-native02.exact-control-inverses.v1",old_outer:c.baseline.outer_plan,new_outer:outer_pin,outer_serialization:"JSON.stringify(value,null,2) plus one LF, preserving insertion order.",outer_groups:groups,
  old_workflow:c.baseline.workflow,new_workflow:G.textPin(workflow_text),workflow_groups,unchanged_wrapper:c.baseline.wrapper,all_executable_function_bodies_unchanged:true
 }};
}
