async function buildRemaining28Plans(){
 const clone=x=>JSON.parse(JSON.stringify(x)),cfg=load("r28:CONFIG"),pkg=cfg.package,C=load("r29z:CALLER"),R=load("r29z:RUNTIME"),P=load("r28:INPUT_PROGRAMS"),root=load("r28:ROOT_ADMISSION_pin"),ctx=load("r28:SELECTED426_pin"),canonical=load("r28:CANONICAL423_pin"),doc=eval("("+load("remaining29:PUBLISH_DOCUMENT_SOURCE")+")"),D=eval("("+load("r29z:JSON_DELTA_SOURCE")+")");
 const counts={...R.counts,canonical_actual_modules:423,canonical_actual_files:1026,prior_selected_modules:425,prior_selected_files:1030,accepted_modules:426,accepted_files:1032,hosted_accepted_modules:424,hosted_accepted_files:1028,staged_files:1060,accepted_imports:239,targets:28,audits:41,original_hosted_copy_groups:39,old_public_pins:Object.keys(C.public_files).length};
 store("r28:COUNTS",counts);
 const scope="Exactly28 remaining targets and41 imported endpoint audits, in the prior29 suffix order. Only the first target uses independently reviewed GenericSeventeenObstruction SOURCE02; the other27 source/audit/import/endpoint records remain literal. Restore the admitted426 selected context copy-only, preserving every historical qualification. The newly accepted GenericSeventeenZeroExcluded and every earlier accepted proof are never compiled, replayed or audited again. All prior original latches are permanently closed.";
 store("r28:SCOPE",scope);
 const closed={schema:"p196.closed-remaining29-generic17zero-prefix1.v1",status:"ROOT_ADMITTED_ONE_PREFIX_MODULE_THREE_AUDITS",run:52314932903,job:161794638413,attempt:1,original_candidate:"cc37ac37a5d5bb5018bb927fdedf3a1ef7c0818a",receipt:cfg.parent,receipt_tree:cfg.parent_tree,full:load("r29z:FULL_INTAKE_pin"),byte:load("r29z:BYTE_INTAKE_pin"),group:load("r29z:COPY_GROUP_pin"),handoff:load("r29z:CLOSED_HANDOFF_pin"),seal:load("r29z:CLOSURE_FINAL_SEAL_pin"),state:load("r29z:ACTIVE_STATE_pin"),archive:"efac9fe2002db84dab2f9f23526813794e3ffa76",original_master_status:"failed",publication_exit_code:0,accepted_targets:[C.target_order[0]],accepted_endpoint_audits:3,failed_target:C.target_order[1],failed_target_index:1,blocked_targets:C.target_order.slice(2),counts:{job_log:1,carriers:1,decodes:1},all_slots_closed:true,original_authority:"PERMANENTLY_CLOSED_NO_REACQUISITION",root_admission:root,selected_context:ctx,canonical_context:canonical};
 await doc("r28:CLOSED_PREVIOUS29",closed,pkg+"/previous_attempt/CLOSED_PREVIOUS29.json");
 for(const [key,baseKey,role,op,leaf]of [
 ["r28:DUAL_PLAN","r28:BASE_DUAL_PLAN","selected_hosted_helper",cfg.copy_operation_id,"SELECTED_HOSTED_DUAL2_PLAN.json"],
 ["r28:ADJACENT_PLAN","r28:BASE_ADJACENT_PLAN","selected_adjacent_helper",cfg.adjacent_copy_operation_id,"SELECTED_HOSTED_ADJACENT_PLAN.json"]]){
  const before=load(baseKey),after=clone(before);after.copy_operation_id=op;after.native_guard=cfg.guard;after.helper=P[role].current.pin;after.outer_context=ctx;
  if(after.binding_rule)after.binding_rule=after.binding_rule.replace("outer425","outer426");
  if(after.qualification)after.qualification=after.qualification.replaceAll("outer425","outer426").replace("all425 records","all426 records");
  const pin=await doc(key,after,pkg+"/"+leaf),delta=D(key,before,after,load(baseKey+"_pin"),pin);
  await doc(key+"_DELTA",delta,pkg+"/deltas/"+(role==="selected_hosted_helper"?"DUAL_PLAN":"ADJACENT_PLAN")+".json");
 }
 const dual={...clone(C.selected_hosted_dual_copy),helper:P.selected_hosted_helper.current.pin,helper_delta:P.selected_hosted_helper.delta.pin,plan:load("r28:DUAL_PLAN_pin"),plan_delta:load("r28:DUAL_PLAN_DELTA_pin"),outer_context:ctx};
 const adjacent={...clone(C.selected_hosted_adjacent_copy),helper:P.selected_adjacent_helper.current.pin,helper_delta:P.selected_adjacent_helper.delta.pin,plan:load("r28:ADJACENT_PLAN_pin"),plan_delta:load("r28:ADJACENT_PLAN_DELTA_pin"),outer_context:ctx};
 store("r28:SELECTED_DUAL",dual);store("r28:SELECTED_ADJACENT",adjacent);
 const B=load("r28:BASE_COPY_PLAN"),cp=clone(B),group=load("r29z:COPY_GROUP");
 cp.schema="p196.remaining28-obstruction-source02-copy-plan.v1";cp.status="ROOT_ADMITTED426_COPY_ONLY_NEW28_PENDING_NATIVE";
 cp.context=ctx;cp.actual_basis=canonical;cp.baseline_copy_plan=R.copy_plan;
 cp.accepted_after322_groups=[...clone(C.accepted_after322_groups),clone(group)];
 cp.additional_modules=[...B.additional_modules,...group.modules];
 cp.selected_hosted_dual_copy=dual;cp.selected_hosted_adjacent_copy=adjacent;cp.counts=counts;cp.native_targets=load("r28:ORDER");
 cp.previous_selected_modules=clone(B.selected_modules);cp.selected_modules=Object.keys(load("r28:SELECTED426").modules);
 cp.previous_remaining29_original_hosted_custody=clone(B.original_hosted_custody);
 cp.previous_remaining29_newly_added_hosted_prefix=clone(B.newly_added_hosted_prefix);
 cp.newly_added_hosted_prefix=group.modules;cp.original_hosted_custody=closed;
 cp.previous_complete_runtime_context=clone(B.complete_previous_runtime_context);cp.complete_previous_runtime_context=clone(C.accepted_context);
 cp.previous_remaining29_copy_plan=R.copy_plan;cp.previous_remaining29_qualification=B.qualification;
 cp.original_remaining29_inputs_dispatch=load("r28:HISTORICAL29_DISPATCH");
 cp.all425_prior_selected_records_preserved=true;cp.root_remaining29_prefix1_admission=root;
 cp.remaining28_source_records=load("r28:SOURCE_RECORDS_pin");
 cp.current_selected_modules_authority=ctx;
 cp.qualification=scope+" Historical selected_modules421 is preserved separately as previous_selected_modules; the current selected_modules field exactly enumerates426. Historical Dual384-to386 and Adjacent404-to405 projections retain their original identities and APIs.";
 const cpPin=await doc("r28:COPY_PLAN",cp,pkg+"/COPY_PLAN.json");
 await doc("r28:COPY_PLAN_DELTA",D("remaining29-to-remaining28-copy-plan",B,cp,R.copy_plan,cpPin),pkg+"/deltas/COPY_PLAN.json");
 const spec={schema:"p196.remaining28-obstruction-source02-target-spec.v1",status:"FROZEN_TARGET_SPEC_NATIVE_PENDING",source_order:load("r28:ORDER"),target_count:28,audit_count:41,targets:load("r28:TARGETS"),source_records:load("r28:SOURCE_RECORDS_pin"),selected_context:ctx,root_admission:root,source_changes:1,audit_changes:0,operations:{proof:0,original:0,ref:0}};
 await doc("r28:TARGET_SPEC",spec,pkg+"/TARGET_SPEC.json");
 await doc("r28:SOURCE_RECIPE",{schema:"p196.remaining28-obstruction-source02-source-recipe.v1",status:"EXACT_OLD29_SUFFIX_ONE_REVIEWED_SOURCE_REPLACEMENT",baseline_runtime:load("r29z:RUNTIME_identity"),baseline_source_records:R.source_records,baseline_caller:R.caller,source_order:load("r28:ORDER"),target_count:28,audit_count:41,original_indices:load("r28:ORDER").map((_,i)=>i+1),records:load("r28:SOURCE_RECORDS_pin"),inventory:load("r28:SOURCE_INVENTORY_pin"),source_repair:load("r28:REPAIR"),first_target:load("r28:ORDER")[0],later27_literal:true,all41_audit_selectors_literal:true,selected_context:ctx,canonical_registry:canonical,root_admission:root,accepted_predecessor_recompiled:false,unrelated_sources:[],scope},pkg+"/SOURCE_RECIPE.json");
 return{counts,copy_plan:cpPin,copy_plan_delta:load("r28:COPY_PLAN_DELTA_pin"),dual_plan:load("r28:DUAL_PLAN_pin"),adjacent_plan:load("r28:ADJACENT_PLAN_pin"),target_spec:load("r28:TARGET_SPEC_pin"),recipe:load("r28:SOURCE_RECIPE_pin"),closed:load("r28:CLOSED_PREVIOUS29_pin")};
}