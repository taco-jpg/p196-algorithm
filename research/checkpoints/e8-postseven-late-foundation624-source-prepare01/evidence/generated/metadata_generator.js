(function(F,C,H,G) {
const clone=x=>JSON.parse(JSON.stringify(x)), pin=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
const j=(v)=>JSON.stringify(v,null,2)+"\n";
const mk=(v)=>{const text=typeof v==="string"?v:j(v);return {text,value:typeof v==="string"?undefined:v,pin:G.textPin(text)}};
const order=F.pairAPI.value.ordered_modules, names=Object.keys(F.required.value.records).sort();
if(order.length!==2||names.length!==102)throw Error("scope");
const targetRows=F.pairAPI.value.targets.map((a,i)=>({
 module:a.module,path:C.source_prefix+"/"+a.module.replaceAll(".","/")+".lean",...pin(a.source),
 imports:a.imports,endpoints:a.public_types.map(d=>a.namespace+"."+d.name),
 print_order:a.public_types.map(d=>d.name),namespace:a.namespace,
 classification:"NEW_SOURCE_ONLY_PENDING_STRICT_KERNEL_GATE",definition_only:false,
 options:a.options,new_mathematical_credit:true,object_path:"lib/"+a.module.replaceAll(".","/")+".olean",
 actual_acceptance:false,required_project_dependency_names:names,required_project_dependency_count:102,
 pending_same_cohort:i===0?[]:[order[0]],
 intended_types:a.public_types.map(d=>({endpoint:a.namespace+"."+d.name,name:d.name,
 source_header:d.header,statement:d.header,statement_pin:d.header_pin,
 start_utf16:d.start_utf16,type_end_utf16:d.type_end_utf16}))
}));
const edges=[{module:order[1],imports:[order[0]]}];
const accepted={intake_receipt_sha256:F.actualreceipt.pin.sha256,modules_sha256:F.actualmap.pin.sha256,pairs:624,source_plan_sha256:F.actualplan.pin.sha256};
const foundation=F.admission.value.actual.added_module;
const descriptor=mk({
 schema:"e8-postseven-late-foundation624-closed-source-descriptor-v1",
 status:"EXACT_SOURCE_AND_GENUINE_REVIEW_CLOSED_UNCOMPILED",target_order:order,targets:targetRows,
 scope:{target_count:2,endpoint_count:4,endpoint_counts:[2,2],same_cohort_imports:edges,
 union_dependency_count:102,original_dependency_count:100,accepted_crop_count:1,accepted_foundation_count:1,
 pending_external_source_dependencies:[],all_original_hypotheses_preserved:true,
 accepted_foundation_is_not_target:true},
 source_packet:F.pairpacket.pin,source_api:F.pairAPI.pin,source_dependencies:F.pairdeps.pin,
 current_source_review:F.pairgenuine.pin,root_admission:F.admission.pin,
 actual_source_freeze:null,native_result:null
});
const inputcontract=mk({
 schema:"e8-postseven-late-actual-foundation624-input-contract-v1",
 status:"EXACT_ACTUAL_ADMITTED_FOUNDATION624_INPUT_ONLY",
 input:accepted,actual_admission:F.admission.pin,actual_map:F.actualmap.pin,
 actual_receipt:F.actualreceipt.pin,actual_plan:F.actualplan.pin,required102:F.required.pin,
 parent_map:F.parentmap.pin,accepted_foundation_module:foundation,accepted_foundation_root:F.foundationroot.pin,
 accepted_foundation_record:F.foundationrecord.pin,accepted_foundation_source:F.pairpacket.value.accepted_foundation_source,
 accepted_foundation_object:F.pairpacket.value.accepted_foundation_object,
 input_validator:F.df79.pin,restore:F.foundationrestore.pin,
 no_input_union:true,no_accepted_proof_repetition:true,
 actual_original_subtree:C.original_subtree,actual_original_prefix:C.original_prefix,
 original_tree_review:F.actualwhole.pin,all_original623_records_exact:true,
 required_accepted_count:102,required_original_count:100,target_order:order,
 pending_same_cohort_edges:edges,actual_new_source_freeze:null
});
const bindings={};
function add(role,path,file){bindings[role]={path,...pin(file.pin)};return {role,path,file};}
const bundle=[
 add("post_source","source/"+order[0].replaceAll(".","/")+".lean",F.postsource),
 add("late_source","source/"+order[1].replaceAll(".","/")+".lean",F.latesource),
 add("source_packet","history/CURRENT_SOURCE_PAIR_PACKET.json",F.pairpacket),
 add("source_api","specification/CURRENT_SOURCE_PAIR_API.json",F.pairAPI),
 add("source_dependencies","dependencies/SOURCE_PAIR_DEPENDENCIES.json",F.pairdeps),
 add("source_review","reviews/CURRENT_PAIR_ROOT_REVIEW.json",F.pairgenuine),
 add("source_author_manifest","reviews/SOURCE_AUTHOR_MANIFEST.json",F.pairAuthorManifest),
 add("source_author_custody","reviews/SOURCE_AUTHOR_CUSTODY.json",F.pairAuthorCustody),
 add("post_source_inverse","history/POSTSEVEN_PROJECTION_INVERSE.json",F.postinverse),
 add("late_source_inverse","history/LATE_NORMALIZATION_INVERSE.json",F.lateinverse),
 add("prior_pair_review","reviews/PRIOR_PAIR_GENUINE_REUSE.json",F.priorpairgenuine),
 add("post_projection_review","reviews/POSTSEVEN_PROJECTION_GENUINE.json",F.postgenuine),
 add("normalization_review","reviews/NUMERIC_NORMALIZATION_GENUINE.json",F.normalizationgenuine),
 add("root_admission","reviews/ACTUAL_FOUNDATION624_ROOT_ADMISSION.json",F.admission),
 add("foundation_root","reviews/FOUNDATION_NATIVE_ACCEPTANCE.json",F.foundationroot),
 add("foundation_record","dependencies/ORIGINAL_FOUNDATION_PASSED_RECORD.json",F.foundationrecord),
 add("complete102_binding","dependencies/CURRENT_REQUIRED102.json",F.required),
 add("parent623_authority","dependencies/ORIGINAL_CROP623_MODULES.json",F.parentmap),
 add("input_bindings","component/CURRENT_INPUT_CONTRACT.json",inputcontract),
 add("closed_source_descriptor","specification/POSTSEVEN_LATE_TARGET_DESCRIPTOR.json",descriptor)
];
const evidenceCopies=bundle.filter(r=>!r.role.endsWith("_source")).map(r=>({
 bundle_path:r.path,path:C.evidence_prefix+"/"+r.path.replaceAll("/","__"),sha256:r.file.pin.sha256,bytes:r.file.pin.bytes
}));
const actualmeta=[["source_pins.json",F.actualplan],["intake_receipt.json",F.actualreceipt],["modules.json",F.actualmap]].map(([n,f])=>({
 filename:n,path:C.evidence_prefix+"/actual_input__"+n,sha256:f.pin.sha256,bytes:f.pin.bytes
}));
const old=F.oldouter.value, sourceControls=clone(old.staging.source_control_bindings);
sourceControls[6]={role:"current_foundation624_input_and_future_result_intake",path:sourceControls[6].path,
 sha256:F.df79.pin.sha256,bytes:F.df79.pin.bytes,control_path:C.controls+"/fixed_input/intake_after_scalar_moving622_v1.py"};
const resultIntake={path:sourceControls[6].path,sha256:F.df79.pin.sha256,bytes:F.df79.pin.bytes};
const targets=Object.fromEntries(targetRows.map(r=>[r.module,Object.fromEntries(
 ["module","path","sha256","bytes","imports","endpoints","classification","definition_only","options","new_mathematical_credit"].map(k=>[k,r[k]])
)]));
const scope={...clone(F.oldproofplan.value.scope),reused_pairs:624,proof_modules:2,printed_endpoints:4,endpoint_counts:[2,2],
 accepted_dependency_count:102,per_source_dependency_counts:Object.fromEntries(order.map(n=>[n,102])),
 same_cohort_imports:edges,accepted_Foundation_dependency_count:1,requires_accepted_Foundation:true,
 actual_foundation624_bound:true};
delete scope.actual_crop623_bound;
const counts={modules:2,restoration_modules:0,new_proof_modules:2,literal_data_modules:0,printed_endpoints:4,restored_endpoints:0,new_endpoints:4};
const plan=clone(F.oldproofplan.value);
delete plan.prefix_clock_crop623_staging;
plan.source_restoration_policy={...clone(plan.source_restoration_policy),reused_input_pairs:624,distinct_Foundation624_only:true,accepted_Foundation_never_target:true}; delete plan.source_restoration_policy.distinct_Crop623_only;
plan.status="SOURCE_READY_NOT_RUN";plan.branch=C.local_branch;plan.proposal_parent_commit=old.source.commit;
plan.target_order=order;plan.modules=targets;plan.target_counts=counts;plan.scope=scope;plan.native_input=accepted;
plan.intake_sha256=F.df79.pin.sha256;plan.intake_path=resultIntake.path;plan.required_result_intake=resultIntake;
plan.actual_intake_control={status:"EXACT_AFTER_FIXED_SCALAR_MOVING622_NATIVE_RESULTS_RESTORED_NO_PROOF_EXECUTION",
 pairs:624,intake_source_sha256:F.df79.pin.sha256,source_plan_sha256:accepted.source_plan_sha256,
 intake_receipt_sha256:accepted.intake_receipt_sha256,modules_sha256:accepted.modules_sha256,
 compiler_calls:0,checker_calls:0,graph_queries:0};
plan.evidence=plan.evidence.slice(0,465).concat([...evidenceCopies,...actualmeta].map(r=>({path:r.path,sha256:r.sha256,bytes:r.bytes})));
plan.support_files=plan.support_files.slice(0,21).concat(sourceControls.map(r=>({path:r.path,sha256:r.sha256,bytes:r.bytes})));
plan.postseven_late_foundation624_staging={
 status:"SOURCE_ONLY_REVIEWED_UNCOMPILED_ACTUAL_FOUNDATION624_BOUND",
 original_source_commit:old.source.commit,original_source_tree:old.source.tree,original_source_plan_sha256:old.source.proof_plan_sha256,
 accepted_dependency_modules_sha256:accepted.modules_sha256,accepted_dependency_count:102,accepted_dependency_names:names,
 original_dependency_count:100,accepted_crop_count:1,accepted_foundation_count:1,actual_metadata:actualmeta,
 pending_external_source_dependencies:[],same_cohort_imports:edges,endpoint_counts:[2,2],
 source_control_installations:sourceControls,all102_required_imports_must_equal_actual_restored_map:true,
 no_accepted_proof_repetition:true,all_public_types_preserved:true,current_source_review:bindings.source_review,
 current_source_API:bindings.source_api,actual_input_admission:bindings.root_admission
};
const proofplan=mk(plan);
bundle.push(add("proof_plan","proof_plan.json",proofplan));
const bundlebindings=bundle.map(r=>({path:"bundle/"+r.path,sha256:r.file.pin.sha256,bytes:r.file.pin.bytes}));
const staticfile=mk({schema:"e8-postseven-late-foundation624-hosted-static-input-files-v1",
 status:"EXACT_PINNED_SOURCE_INPUTS_NOT_INVOKED",input_checkpoint_prefix:C.cp,
 bundle_file_count:bundle.length,bundle_bytes:bundle.reduce((s,r)=>s+r.file.pin.bytes,0),bundle_files:bundlebindings,
 maintenance_files:clone(F.oldstatic.value.maintenance_files),helper_invocations:0,proof_invocations:0});
const stage={
 input_checkpoint_prefix:C.cp,static_inputs:{path:C.controls+"/STATIC_FILES.json",sha256:staticfile.pin.sha256,bytes:staticfile.pin.bytes},
 source_branch:C.local_branch,source_plan_path:C.source_plan,
 proof_plan:{path:C.cp+"/bundle/proof_plan.json",sha256:proofplan.pin.sha256,bytes:proofplan.pin.bytes},
 evidence_copies:evidenceCopies,actual_metadata:actualmeta,
 required_project_dependency_count:102,required_project_dependency_names:names,
 accepted_parent_module:old.staging.accepted_parent_module,accepted_parent_source_sha256:old.staging.accepted_parent_source_sha256,
 accepted_foundation_module:foundation,accepted_foundation_input_only:true,
 target_count:2,printed_endpoints:4,original_bundle_members:bundle.length,
 fresh_data_write_count:2+1+evidenceCopies.length+3,
 fresh_write_count:2+1+evidenceCopies.length+3+7,original_intake_main_invocations:0,
 tools_tree:old.staging.tools_tree,maintenance_tests:old.staging.maintenance_tests,
 source_modules:order,target_order:order,endpoint_counts:[2,2],same_cohort_imports:edges,
 same_batch_predecessors_require_successful_strict_gates:true,
 per_source_project_dependency_counts:Object.fromEntries(order.map(n=>[n,102])),
 source_control_bindings:sourceControls,native_result_intake:resultIntake,...Object.fromEntries(Object.entries(bindings).filter(([k])=>k!=="proof_plan"))
};
return {descriptor,inputcontract,bundle,bindings,accepted,sourceControls,resultIntake,targets,scope,counts,proofplan,staticfile,stage};
})