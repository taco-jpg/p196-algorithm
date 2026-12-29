function deriveQ14Native03Core(I,G){
 const C=I.configuration,N=C.names,S=C.actual_source,old=I.baseline;
 const clone=x=>JSON.parse(JSON.stringify(x)),j=x=>JSON.stringify(x,null,2)+"\n",pin=t=>G.textPin(t),need=(v,m)=>{if(!v)throw Error(m);};
 need(C.status==="FROZEN_ACTUAL_SOURCE04_NATIVE03_DERIVATION","configuration");
 need(S.admission&&S.freeze&&S.plan&&S.bundle&&S.graft&&S.guard,"actual authority");
 need(pin(I.sourceText).git_blob==="06a0f9fb7954f1f1b03811fb87705e12b25f170b","SOURCE04");
 need(pin(I.planText).git_blob===S.plan.git_blob&&pin(I.freezeText).git_blob===S.freeze.git_blob,"actual plan/freeze");
 const F=JSON.parse(I.freezeText),AP=JSON.parse(I.planText),SA=JSON.parse(I.sourceAPIText),target=AP.target_order[0];
 need(AP.target_order.length===1&&target==="P196.NeutralNineCap.EightBulkFourteenSeventhBoundary","one target");
 for(const k of Object.keys(old.outer.accepted_input))need(AP.native_input[k]===old.outer.accepted_input[k],"Sixth625 "+k);
 need(AP.intake_sha256===old.outer.proof.intake_sha256&&AP.required_result_intake.sha256===AP.intake_sha256,"279f equality");
 need(AP.runner_sha256===old.outer.proof.controller_sha256&&AP.utility_sha256===old.outer.proof.utility_sha256,"gate utility");
 for(const k of Object.keys(AP.limits))need(AP.limits[k]===old.outer.limits.original_proof_stage_limits[k],"resource "+k);
 const oldCI="research/ci/e8_fourteen_seventh_boundary_carry625_native02_v1",oldCP="research/checkpoints/e8-fourteen-seventh-boundary-carry625-native02";
 const repath=x=>typeof x==="string"?x.split(oldCI).join(N.ci).split(oldCP).join(N.checkpoint):Array.isArray(x)?x.map(repath):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,repath(v)])):x;
 const aliases=[{path:N.ci+"/assets/"+F.bundle.path,pin:S.bundle,origin_path:S.bundle_origin,mode:"100644",type:"blob",opaque:true,body_read_by_author:false},{path:N.ci+"/assets/FREEZE_RECEIPT.json",pin:S.freeze,origin_path:S.freeze_origin,mode:"100644",type:"blob",opaque:false,body_read_by_author:true}];
 const types=SA.public_endpoints.map((e,i)=>{const at=I.sourceText.indexOf(e.header);need(at>=0&&I.sourceText.indexOf(e.header,at+1)<0,"unique public header");need(e.header===old.source_contract.public_types[i].header,"unchanged public type");return{name:e.name,header:e.header,pin:pin(e.header),start_utf16:at,type_end_utf16:at+e.header.length,statement:e.header,statement_pin:pin(e.header)};});
 need(types.length===2,"two types");
 const orderQualification="The exact frozen e83a required105 body is preserved in its verified dependency-before-consumer DFS order (159 project edges). All 105 complete records remain identical to actual Sixth625. Its retained UpperTail target label is historical metadata; the selected module and endpoints are q14 SOURCE04.";
 const outer=repath(old.outer);
 outer.branch=N.branch;outer.workflow_path=N.workflow;outer.cohort_id=N.cohort;
 Object.assign(outer.proof,{plan_bytes:S.plan.bytes,plan_path:F.source_plan.path,plan_sha256:S.plan.sha256,source_bundle:{path:aliases[0].path,sha256:S.bundle.sha256,bytes:S.bundle.bytes},source_commit:F.source_commit,source_tree:F.source_tree});
 const s=outer.scope;
 s.mathematical_sources=[{...clone(AP.modules[target]),git_blob:S.source.git_blob,source_status:"SOURCE04_REVIEWED_UNCOMPILED"}];
 s.required_pending_predecessors={[target]:[]};s.required_project_dependency_names=clone(I.required.ordered_required_modules);
 s.complete_required_accepted_records={path:N.checkpoint+"/input/REQUIRED_105_RECORDS.json",...C.required};
 s.current_required_accepted_records=clone(s.complete_required_accepted_records);s.required_record_order_qualification=orderQualification;
 s.native_prefix="e8-native-fixed-carry625-"+N.cohort+"-";s.actual_source_semantic_review=S.admission;s.source_root_binding=S.admission;
 s.original_freeze_receipt=S.freeze;s.actual_source_original_receipt=S.publication;s.complete_original_source_subtree=clone(S.graft);s.prepared_source_plan=S.plan;
 s.source_bundle_only={...S.bundle,path:S.bundle_origin,source_commit:F.source_commit,source_tree:F.source_tree,remote_source_object_fetch_permitted:false,opaque_body_read_by_author:false};
 s.original_preparation={...clone(S.producer),root_source_admission:S.admission,preparation_number:4,source_number:4};
 s.original_source_archives=Object.fromEntries(S.original_ids.map(x=>[String(x),"CONSUMED_FOREVER"]));
 s.source_collector={...clone(S.collector),own_log:S.collector_log_status};s.source_producer_ownlog=S.producer_log_status;
 s.source_review_roles=[{module:target,review:S.peer,source_API:S.api,root_adoption:S.root_source,status:"SOURCE04_REVIEWED_UNCOMPILED"}];
 s.source_staging={changed_files:S.changed,staging:S.staging,source_validation:S.validation,original_commit_record:S.commit_record};
 s.inherited_executed_baseline=clone(C.executed_baseline);
 s.runtime_source_materialization={aliases,original_subtree_preserved:true,all_existing_hash_and_length_checks_preserved:true,algorithm_changed:false};
 s.historical_source_dependency_qualification=orderQualification;s.source_original_guard=S.guard;s.source_actual_review=S.admission;
 s.fixed_author_parent=clone(N.parent);s.current_source_number=4;s.current_preparation_number=4;s.current_native_number=3;
 s.dispatch={branch:N.branch,workflow:N.workflow,attempt:1,activation_owner:"ROOT"};
 s.current_native_run=null;s.current_native_originals="NOT_CREATED_ROOT_EXCLUSIVE";s.current_native_ownlog="NOT_CREATED_ROOT_EXCLUSIVE";
 s.native_context=null;s.actual_native_result=null;s.independent_current_control_review=null;s.new_targets_verified=0;s.new_gate_invoked=false;s.new_mathematical_acceptance=false;
 const outerText=j(outer),outerPin=pin(outerText);let workflow=old.workflowText;const workflowGroups=[];
 for(const [before,after,label]of [[oldCI,N.ci,"native03 control namespace"],["e8-hosted-fourteen-seventh-boundary-carry625-02","e8-hosted-fourteen-seventh-boundary-carry625-03","native03 branch/workflow/artifact identity"],[pin(old.outerText).sha256,outerPin.sha256,"complete current outer digest"]]){
  const positions=[];let p=0;while((p=workflow.indexOf(before,p))>=0){positions.push(p);p+=before.length;}
  need(positions.length>0,"missing text group "+label);const prior=workflow;
  for(const z of [...positions].reverse())workflow=workflow.slice(0,z)+after+workflow.slice(z+before.length);
  let shift=0;const afterPositions=positions.map(z=>{const a=z+shift;shift+=after.length-before.length;return a;});
  workflowGroups.push({label,before,after,count:positions.length,before_positions_utf16:positions,after_positions_utf16:afterPositions,before_stage:pin(prior),after_stage:pin(workflow)});
 }
 return{outer:outerText,workflow,pins:{outer:outerPin,workflow:pin(workflow)},workflowGroups,aliases,type_bindings:types,orderQualification};
}