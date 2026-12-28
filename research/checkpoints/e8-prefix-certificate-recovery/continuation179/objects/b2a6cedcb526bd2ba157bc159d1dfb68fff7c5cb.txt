function buildHeadsNative03(x,H,G){
 const c=x.config,old=JSON.parse(x.baseline_outer),ad=JSON.parse(x.actual_admission),fr=JSON.parse(x.freeze),fp=JSON.parse(x.frozen_plan),api=JSON.parse(x.source_API),req=JSON.parse(x.required102);
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),need=(v,s)=>{if(!v)throw Error(s);};
 need(ad.status==="ACTUAL_SOURCE03_ADMITTED_UNCOMPILED"&&ad.compiled===false&&ad.native_acceptance===null,"actual source admission");
 for(const [k,t]of[["source",x.source],["source_API",x.source_API],["actual_source_plan",x.frozen_plan],["actual_freeze",x.freeze],["actual_source_admission",x.actual_admission],["required102",x.required102]])need(eq(G.textPin(t),c[k]),"exact config "+k);
 need(eq(fp.native_input,old.accepted_input)&&eq(fr.actual_input,old.accepted_input),"same actual Seam625");
 need(fp.intake_sha256===old.proof.intake_sha256&&fp.required_result_intake.sha256===old.proof.intake_sha256&&fp.required_result_intake.bytes===100759,"exact10d result validator");
 need(fp.runner_sha256===old.proof.controller_sha256&&fp.utility_sha256===old.proof.utility_sha256,"unchanged strict helpers");
 need(eq(fp.target_order,old.proof.target_order)&&fp.target_order.length===1&&eq(api.printed_endpoints,ad.public_endpoints)&&ad.public_endpoints.length===3,"single Heads target/three endpoints");
 const mod=fp.modules[fp.target_order[0]];
 need(mod.sha256===c.source.sha256&&mod.bytes===c.source.bytes&&eq(mod.imports,api.imports)&&eq(mod.options,api.options),"exact repaired source");
 need(fr.source_commit===ad.actual_local_source.source_commit&&fr.source_tree===ad.actual_local_source.source_tree&&fr.bundle_base===old.proof.base_commit,"actual LOCAL and bundle base");
 need(fr.source_plan.sha256===c.actual_source_plan.sha256&&fr.source_plan.bytes===c.actual_source_plan.bytes&&fr.bundle.sha256===ad.actual_source_bundle.sha256&&fr.bundle.bytes===ad.actual_source_bundle.bytes,"actual freeze tuple");
 need(req.record_count===102&&req.topological_order.length===102&&eq(req.topological_order,old.scope.required_project_dependency_names),"same102 record order");
 const oldci=old.wrapper.path.slice(0,old.wrapper.path.lastIndexOf("/")),ci=c.control_directory,cp=c.checkpoint,oldtag=old.branch.slice(9),tag=c.branch.slice(9);
 const groups={wrapper:[],workflow:[],outer:[]};
 function replace(s,name,before,after,list,expected){
  if(before===after)return s;
  const n=s.split(before).length-1;need(before&&n>0&&(expected===undefined||n===expected),"literal "+name+" "+n);
  const offsets=[];let at=0;for(let i=0;i<n;i++){const z=s.indexOf(before,at);offsets.push(z);at=z+before.length;}
  list.push({name,before,after,occurrences:n,offsets_utf16:offsets});return s.split(before).join(after);
 }
 let wrapper=x.baseline_wrapper;
 wrapper=replace(wrapper,"current_source_description","Heads SOURCE02, three endpoints","Heads SOURCE03, three endpoints",groups.wrapper,1);
 wrapper=replace(wrapper,"current_fixed_schema",old.schema,c.wrapper_schema,groups.wrapper,1);
 const wrapperPin=G.textPin(wrapper),o=JSON.parse(x.baseline_outer);
 o.schema=c.wrapper_schema;o.branch=c.branch;o.workflow_path=c.workflow;o.cohort_id=c.cohort_id;
 o.wrapper={path:ci+"/run_native.py",sha256:wrapperPin.sha256,bytes:wrapperPin.bytes};
 for(const k of ["content_transport","delta_parts_reconstruction","packer"])o.helpers[k].path=o.helpers[k].path.replace(oldci,ci);
 o.proof.plan_path=fr.source_plan.path;o.proof.plan_sha256=c.actual_source_plan.sha256;o.proof.plan_bytes=c.actual_source_plan.bytes;
 o.proof.source_bundle={path:ci+"/assets/"+fr.bundle.path,sha256:ad.actual_source_bundle.sha256,bytes:ad.actual_source_bundle.bytes};
 o.proof.source_commit=fr.source_commit;o.proof.source_tree=fr.source_tree;
 const sourceInfo={...mod,git_blob:c.source.git_blob,source_status:"SOURCE03_REVIEWED_UNCOMPILED"};
 const s=o.scope;
 s.matching_transport_executed_source_preparation=ad.producer;
 s.mathematical_sources=[sourceInfo];s.source_options=[{module:mod.module,options:mod.options}];
 s.complete_required_accepted_records={path:cp+"/input/REQUIRED_102_RECORDS.json",...c.required102};
 s.native_prefix="e8-native-fixed-carry624-"+c.cohort_id+"-";
 s.actual_source_semantic_review=c.actual_source_admission;s.original_freeze_receipt=c.actual_freeze;s.actual_source_original_receipt=ad.original_publication;
 s.complete_original_source_subtree=ad.original_graft;s.prepared_source_plan=c.actual_source_plan;
 s.source_bundle_only={...ad.actual_source_bundle,source_commit:fr.source_commit,source_tree:fr.source_tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false};
 s.source_identity_distinctions={historical_plan_base:fp.base_commit,LOCAL_parent:fr.parent_commit,bundle_prerequisite:fr.bundle_base,wrapper_BASE:o.proof.base_commit,no_LOCAL_remote_GET:true};
 s.original_preparation={...ad.producer,own_log:ad.both_ownlogs};
 s.original_source_archives={status:"CONSUMED_FOREVER",artifacts:ad.originals};
 s.both_producer_collector_ownlogs=ad.both_ownlogs;s.current_original_guard=c.original_guard;
 s.current_source_genuine=c.source_genuine;s.current_source_API=c.source_API;s.current_source_root_adoption=c.source_root_adoption;s.current_source_genuine_handoff=c.source_genuine_handoff;
 s.source_staging={changed_files:ad.actual_changed_files,staging:ad.actual_staging_review,source_validation:ad.actual_source_validation};

 s.historical_failed_Heads_source02={source:JSON.parse(x.native02_terminal).source,source_genuine:old.scope.current_source_genuine,control_genuine:c.baseline.genuine,actual_source_admission:old.scope.actual_source_semantic_review,execution:c.baseline,terminal:c.baseline.terminal,guard:c.baseline.guard,restoration_succeeded:true,strict_build_failed:true,native_acceptance:null,qualification:"Executed native02 restored exact Seam625; its old SOURCE02 failed the strict build. No accepted Heads result is inherited."};
 s.historical_native02_result_packer_binding=old.scope.result_packer_binding;
 s.result_packer_binding={before:c.baseline.controls.packer,after:c.baseline.controls.packer,changed_globals:[],required_result_intake:fp.required_result_intake,all20_function_bodies_unchanged:true,complete_source_unchanged:true};
 s.historical_native01_control_baseline=old.scope.executed_native_control_baseline;
 s.executed_native_control_baseline={...c.baseline,all_generic_gate_algorithms_retained:true,qualification:"Actual compatible native02 with successful restoration and preserved failed strict source result; current SOURCE03 is separately admitted and remains uncompiled."};
 s.dispatch={branch:c.branch,workflow:c.workflow,attempt:1,activation_owner:"ROOT"};
 s.inherited_CROP_INPUT_and_fixed_carry624_internal_labels="Historical identifiers only; exact admitted Seam625 contract and current SOURCE03 bindings govern this run.";
 s.runtime_source_materialization={aliases:[
 {path:o.proof.source_bundle.path,pin:{git_blob:ad.actual_source_bundle.git_blob,sha256:ad.actual_source_bundle.sha256,bytes:ad.actual_source_bundle.bytes},origin_path:ad.actual_source_bundle.path,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},
 {path:ci+"/assets/FREEZE_RECEIPT.json",pin:c.actual_freeze,origin_path:ad.original_graft.path+"/original_output/freeze/FREEZE_RECEIPT.json",mode:"100644",type:"blob",opaque:false,body_read_by_author:true}],
 original_subtree_preserved:true,all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false};
 s.source_root_binding=c.actual_source_admission;
 s.source_preparation_author=c.source_preparation_author;s.source_preparation_genuine=c.source_preparation_peer;
 s.source03_repairs={source:c.source,source_API:c.source_API,genuine:c.source_genuine_handoff,root_adoption:c.source_root_adoption,public_types_unchanged:3,accepted_record_changes:0,mathematical_review_repeated:false};
 need(eq(o.accepted_input,old.accepted_input)&&eq(o.limits,old.limits)&&eq(o.runtime_artifact,old.runtime_artifact)&&eq(o.intake_transport,old.intake_transport),"unaltered input transport/runtime/limits");
 const roots=["schema","branch","workflow_path","cohort_id","wrapper","scope",...Object.keys(o.helpers).map(k=>"helpers."+k),...Object.keys(o.proof).map(k=>"proof."+k)];
 const at=(v,path)=>path.split(".").reduce((a,k)=>a?.[k],v);
 for(const path of roots){const before=at(old,path),after=at(o,path);if(JSON.stringify(before)!==JSON.stringify(after))groups.outer.push({path,before_exists:before!==undefined,before:before??null,after});}
 const outer=JSON.stringify(o,null,2)+"\n",outerPin=G.textPin(outer);
 let workflow=x.baseline_workflow;
 const W=(n,a,z,k)=>{workflow=replace(workflow,n,a,z,groups.workflow,k);};
 W("current_branch_workflow_artifact_and_root_namespace",oldtag,tag);
 W("current_control_directory",oldci,ci);
 W("current_source_bundle_filename",old.proof.source_bundle.path.split("/").pop(),fr.bundle.path,1);
 W("current_outer_plan_digest",c.baseline.controls.outer.sha256,outerPin.sha256,1);
 W("current_wrapper_digest",c.baseline.controls.wrapper.sha256,wrapperPin.sha256,1);
 W("current_wrapper_size","plan['wrapper']['bytes']=="+c.baseline.controls.wrapper.bytes,"plan['wrapper']['bytes']=="+wrapperPin.bytes,1);
 W("current_source_description","Heads SOURCE02","Heads SOURCE03",2);
 const pins={wrapper:wrapperPin,outer:outerPin,workflow:G.textPin(workflow),packer:G.textPin(x.baseline_packer),assembler:G.textPin(x.baseline_assembler),transport:G.textPin(x.baseline_transport),diagnostic:G.textPin(x.baseline_diagnostic)};
 for(const k of ["packer","assembler","transport"])need(eq(pins[k],c.baseline.controls[k]),"unchanged complete "+k);
 return {wrapper,outer,workflow,packer:x.baseline_packer,assembler:x.baseline_assembler,transport:x.baseline_transport,diagnostic:x.baseline_diagnostic,groups,pins,runtime_paths:[...workflow.matchAll(/^            \/(.+)$/gm)].map(m=>m[1])};
}
