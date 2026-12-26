
function finishPacket(raw,cfg,review,core,guard,coordinatorSource,H,sourceText,reviewText,parentSourceInventory,binding,contracts,sourceRows) {
 const j=x=>JSON.stringify(x,null,2)+'\n',files={...core.files},derivations={...core.derivations};
 const currentContracts=JSON.parse(JSON.stringify(contracts));
 currentContracts.source_API_review={git_blob:review.git_blob,sha256:review.sha256,bytes:review.bytes,commit:review.commit,status:review.status};
 files['acceptance_contracts.json']=j(currentContracts);
 files['dependency_binding.json']=j(binding);
 files['require_actual_dependencies.py']=guard.source;
 derivations['require_actual_dependencies.py']=guard.derivation;
 files['history/parent_source_inventory.json']=j(parentSourceInventory);
 files['compile_source/ProfileCompactNativeWitness.lean.txt']=sourceText;
 const compileRows=[
  {path:'ProfileCompactNativeWitness.lean.txt',...H(sourceText)},
  {path:'first_compile_contract.json',...H(files['compile_source/first_compile_contract.json'])},
  {path:'harness/compile_new_module.py',...H(files['compile_source/harness/compile_new_module.py'])},
  {path:'harness/endpoint_plan.json',...H(files['compile_source/harness/endpoint_plan.json'])},
  {path:'harness/execution_inputs.json',...H(files['compile_source/harness/execution_inputs.json'])},
  {path:'harness/import_inventory.json',...H(files['compile_source/harness/import_inventory.json'])},
  {path:'independent_source_API_review.json',sha256:review.sha256,bytes:review.bytes}
 ];
 const plan=JSON.parse(raw['plan.json']);
 Object.assign(plan,{
  schema:'p196-profile-compact-native-witness-hosted-first-compile-plan-v1',
  branch:'research/41ada-profile-compact-native-witness-first-compile',
  workflow_path:'.github/workflows/research-41ada-profile-compact-native-witness-first-compile.yml',
  workflow_sha256:H(files['workflow.yml.draft']).sha256,
  package:cfg.prefix,parent_source_prefix:cfg.source_prefix,compile_preparation_commit:cfg.source_commit,
  parent_source_inventory_sha256:H(files['history/parent_source_inventory.json']).sha256,parent_source_files:20,
  module:cfg.module,endpoints:[cfg.qualified],source_sha256:cfg.source_sha256,source_bytes:4111,
  source_api_review_sha256:review.sha256,source_preparation_review_sha256:review.sha256,
  harness_sha256:core.harnessSHA,execution_inputs_sha256:core.inputSHA,inventory_sha256:core.inventorySHA,
  endpoint_plan_sha256:H(files['compile_source/harness/endpoint_plan.json']).sha256,
  compile_contract_sha256:H(files['compile_source/first_compile_contract.json']).sha256,
  dependency_guard_sha256:H(guard.source).sha256,
  dependency_binding_sha256:H(files['dependency_binding.json']).sha256,
  acceptance_contracts_sha256:H(files['acceptance_contracts.json']).sha256,
  requirements_sha256:core.requirementsSHA,restorer_sha256:H(files['restore_inputs.py']).sha256,
  installer_sha256:H(files['install_new_source.py']).sha256,compile_source_files:compileRows,
  accepted_dependencies:90,target_closure:91,protected_paths:core.protectedCount,
  distinct_payloads:core.payloadCount,prospective_compile_protection_entries:core.protectedCount+1,
  compiler_command:['python3','-B',cfg.snake+'/first_compile/harness/compile_new_module.py',cfg.module,'--group',cfg.group,'--seconds','60','--stack-kib','262144'],
  required_review_status:'PASS_PROFILE_COMPACT_NATIVE_WITNESS_HOSTED_FIRST_COMPILE_PACKET',
  dispatch_schema:'p196-profile-compact-native-witness-hosted-first-compile-dispatch-v1',
  inherited_parent_normalized_union:2788,
  accepted_parent_evidence:{image_primary_sha256:contracts.groups.image.primary_sha256,image_root_review_sha256:contracts.groups.image.independent_review_sha256,compact_primary_sha256:contracts.groups.compact.primary_sha256,compact_root_review_sha256:contracts.groups.compact.independent_review_sha256},
  mathematical_source_commit:cfg.source_commit,mathematical_source_review_commit:review.commit,
  reused_operational_source_commit:cfg.parent_commit,
  new_target_actual_object:null,new_target_actual_compile_receipt:null,
  source_review_accepted_import_count:90,pending_mathematical_dependencies:0,
  symbolic_witness_extension_only:true,full_native_CNF_equivalence_claimed:false,
  invariant_existence_asserted:false,numeric_variable_allocation_claimed:false
 });
 delete plan.original_missing_member_custody;
 plan.stdout_diagnostic={...plan.stdout_diagnostic,schema:'p196-profile-compact-native-witness-owned-original-stage-stdout-v1',sha256:H(files['print_retained_diagnostics.py']).sha256};
 files['plan.json']=j(plan);
 const deriveCoordinator=new Function(coordinatorSource+'return deriveCoordinator;')();
 const c=deriveCoordinator(raw['run_first_compile.py'],cfg,H,{planSHA:H(files['plan.json']).sha256,protectedCount:core.protectedCount});
 files['run_first_compile.py']=c.source;derivations['run_first_compile.py']=c.derivation;
 for(const[path,d]of Object.entries(derivations)){files['derivations/'+path.replaceAll('/','__')+'.json']=j(d);}
 return {files,derivations,plan,contracts:currentContracts,binding,protection:core.protection,protectedCount:core.protectedCount,payloadCount:core.payloadCount,sourceRows,actual_source_review:review,subject_calls:0};
}
