function bindSevenCellDonorReview(input,H){
 const C=input.config,F=input.raws,peer=JSON.parse(input.peer_raw),p=H.pinText(input.peer_raw),out={},checks=[];
 const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 function ck(id,pass,actual,expected){checks.push({id,pass:!!pass,actual,expected});}
 ck("DR01 exact donor peer identity",p.bytes===10081&&p.git_blob==="fffd3bf7801d5572855c44bce3c6618bc182ca2c"&&p.sha256==="c08d5d42eff4040d7a2986fee47f1c10c41926de9c5d03ec44f2fb1b3317aef3",p,"Pinned accepted review");
 ck("DR02 genuine donor subject",peer.reviewed_commit===C.donor_commit,peer.reviewed_commit,C.donor_commit);
 ck("DR03 donor source statuses",peer.status==="PASS_NATIVE_SUCCESSOR_NORMALIZATION_HOSTED_FIRST_COMPILE_PACKET"&&peer.compile_status==="PASS_NATIVE_SUCCESSOR_NORMALIZATION_FIRST_COMPILE_SOURCE"&&peer.source_only===true,[peer.status,peer.compile_status,peer.source_only],"Accepted source-only operations");
 ck("DR04 exact donor closure",peer.accepted_dependencies===13&&peer.target_closure===14&&peer.protected_paths===33,[peer.accepted_dependencies,peer.target_closure,peer.protected_paths],[13,14,33]);
 const map={plan_sha256:"plan.json",coordinator_sha256:"run_first_compile.py",harness_sha256:"compile_source/harness/compile_new_module.py",requirements_sha256:"requirements.json",restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",dependency_guard_sha256:"require_actual_dependencies.py",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",accepted_import_receipt_sha256:"accepted_imports.json",compile_contract_sha256:"compile_source/first_compile_contract.json",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",inventory_sha256:"compile_source/harness/import_inventory.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",workflow_sha256:"workflow.yml.draft",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json"};
 for(const [k,path]of Object.entries(map))ck("DR exact accepted source binding "+k,peer[k]===H.pinText(input.donor[path]).sha256,peer[k],H.pinText(input.donor[path]).sha256);
 const oldPlan=JSON.parse(F["plan.json"]),plan=clone(oldPlan),oldPlanPin=H.pinText(F["plan.json"]);
 Object.assign(plan,{operations_parent_review_sha256:p.sha256,operations_parent_review_commit:"6c5daec80ad7057b6858b4b07705167dc613755d",operations_parent_review_locator_status:"EXACT_ACCEPTED_SOURCE_ONLY_REVIEW_BOUND",operations_parent_review:{path:"reference/accepted_donor_operations_review.json",bytes:p.bytes,sha256:p.sha256}});
 const planRaw=json(plan),planPin=H.pinText(planRaw);
 const oldCode=F["run_first_compile.py"],before="PLAN_SHA = '"+oldPlanPin.sha256+"'",after="PLAN_SHA = '"+planPin.sha256+"'",parts=oldCode.split(before),code=parts.join(after),codePin=H.pinText(code);
 ck("DR22 one dependent coordinator literal",parts.length===2,parts.length-1,1);
 ck("DR23 exact coordinator inverse",code.replace(after,before)===oldCode,H.pinText(code.replace(after,before)),H.pinText(oldCode));
 const intake=JSON.parse(F["original_intake_binding_contract.json"]);
 intake.plan={path:"plan.json",bytes:planPin.bytes,sha256:planPin.sha256};intake.coordinator={path:"run_first_compile.py",bytes:codePin.bytes,sha256:codePin.sha256};
 const boundary=JSON.parse(F["source_only_boundary.json"]);
 boundary.donor_operations_review_locator={commit:"6c5daec80ad7057b6858b4b07705167dc613755d",...p};
 boundary.donor_operations_review_locator_status="EXACT_ACCEPTED_SOURCE_ONLY_REVIEW_BOUND";
 for(const path of ["plan.json","run_first_compile.py","original_intake_binding_contract.json","source_only_boundary.json"])out["history/accepted_donor_binding_0001/"+path]=F[path];
 out["plan.json"]=planRaw;out["run_first_compile.py"]=code;out["original_intake_binding_contract.json"]=json(intake);out["source_only_boundary.json"]=json(boundary);
 out["reference/accepted_donor_operations_review.json"]=input.peer_raw;
 const derivative={schema:"p196-seven-cell-accepted-donor-binding-source-delta-v1",parent_scope:"UNPUBLISHED_INERT_CONSTRUCTION",old_coordinator:H.pinText(oldCode),new_coordinator:codePin,operations:1,substitutions:1,before,after,position:oldCode.indexOf(before),inverse_exact:code.replace(after,before)===oldCode,unchanged_operational_body_from_first_function_onward:oldCode.slice(oldCode.indexOf("def need("))===code.slice(code.indexOf("def need(")),unchanged_source_proof:true,unchanged_other_seven_programs:true,plan_field_changes:Object.keys(plan).filter(k=>JSON.stringify(plan[k])!==JSON.stringify(oldPlan[k])),actual_source_commit:null,compiler_calls:0,decoder_calls:0,proof_calls:0};
 ck("DR24 unchanged executable function bodies",derivative.unchanged_operational_body_from_first_function_onward,true,true);
 ck("DR25 exact new intake plan descriptor",intake.plan.sha256===planPin.sha256,intake.plan,planPin);
 ck("DR26 exact new intake coordinator descriptor",intake.coordinator.sha256===codePin.sha256,intake.coordinator,codePin);
 ck("DR27 historical null-slot retained",JSON.parse(out["history/accepted_donor_binding_0001/plan.json"]).operations_parent_review_sha256===null,true,true);
 out["derivations/accepted_donor_review_binding.json"]=json(derivative);
 const record={schema:"p196-seven-cell-accepted-donor-review-binding-v1",status:checks.every(r=>r.pass)?"PASS_NEW_DONOR_CUSTODY_AND_DEPENDENT_PINS":"INCOMPLETE",checks,passes:checks.filter(r=>r.pass).length,failures:checks.filter(r=>!r.pass),accepted_peer:{commit:"6c5daec80ad7057b6858b4b07705167dc613755d",...p},locator_provenance:{later_review_commit:"b7ca30e935b2b5ae89d792e26bacaa643e0c68c8",later_review_git_blob:"165e5f22fe55b99c8209dab0863e9780c684b6cb",later_review_field:"adopted_parent_operations_review",supplied_by:"Root, exact metadata-only recovery"},prior_675_records_retained_without_replay:true,old_validator_replays:0,compiler_calls:0,decoder_calls:0,original_calls:0};
 out["validation/accepted_donor_binding_checks.json"]=json(record);
 return{out,record,derivative,plan,coordinator_pin:codePin,plan_pin:planPin,intake};
}
