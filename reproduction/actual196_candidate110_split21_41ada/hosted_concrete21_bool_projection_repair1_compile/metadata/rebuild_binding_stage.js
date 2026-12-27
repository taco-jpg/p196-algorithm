function buildConcrete21Repair1Bindings(C,O,I,S,H) {
  const F=S.files,R=S.raw,pin=s=>H.pinText(s),json=v=>JSON.stringify(v,null,2)+'\n';
  const desc=p=>({path:p,bytes:F[p].bytes,sha256:F[p].sha256,git_blob:F[p].git_blob});
  const put=(p,s)=>{R[p]=s;F[p]={path:p,mode:'100644',...pin(s)};};
  const rewrite=v=>{
    if(typeof v==='string')return v.split(C.donor_prefix).join(C.prefix).split(C.old_runtime).join(C.runtime)
      .split(C.old_staging).join(C.staging).split('candidate110-concrete21-first-compile').join('candidate110-concrete21-bool-projection-repair1-compile')
      .split('p196-candidate110-concrete21-checkpoint-owned-original-compile-official-stdout-v1').join(C.protocol);
    if(Array.isArray(v))return v.map(rewrite);
    if(v&&typeof v==='object')return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,rewrite(x)]));
    return v;
  };
  const oldPlan=JSON.parse(O['plan.json']),failure=JSON.parse(I.failure.raw),n=S.counts;
  const closed={verification_commit:C.failure_verification_commit,verification:pin(I.failure.raw),
    actual:failure.actual,custody_commit:C.failure_custody_commit,compiler_status:'COMPILER_ERROR',object:null,
    original_requests:1,decoder_invocations:1,archive_requests:0,closed:true,accepted_mathematical_endpoints:0};
  const decoder=rewrite(JSON.parse(O['owned_decoder/binding_contract.json']));
  Object.assign(decoder,{function_name:C.decoder_function,decoder:desc('owned_decoder/decode_owned_original.js'),
    producer:desc('print_retained_diagnostics.py'),protocol:C.protocol});
  decoder.scope.source=S.target;
  decoder.accepted_donor={commit:C.donor_commit,source:pin(O['owned_decoder/decode_owned_original.js']),
    source_review_commit:C.donor_independent_review_commit,source_review:pin(I.donor_decoder_review.raw),
    Root_adoption_commit:C.donor_Root_adoption_commit,Root_adoption:pin(I.donor_Root_adoption.raw)};
  decoder.prior_failed_scope=closed;
  put('owned_decoder/binding_contract.json',json(decoder));
  const intake=rewrite(JSON.parse(O['original_intake_contract.json']));
  Object.assign(intake,{decoder:desc('owned_decoder/decode_owned_original.js'),producer:desc('print_retained_diagnostics.py'),
    protocol:C.protocol,source:S.target,prior_failed_scope:closed});
  put('original_intake_contract.json',json(intake));
  const stdout=rewrite(JSON.parse(O['stdout_export_contract.json']));
  Object.assign(stdout,{producer:desc('print_retained_diagnostics.py'),protocol:C.protocol,
    source:{module:C.module,...S.target}});
  put('stdout_export_contract.json',json(stdout));
  const shape=rewrite(JSON.parse(O['expected_official_protection_shape.json']));
  shape.original_fixed_files=S.fixture.protected_files;shape.original_fixed_count=n.protected_paths;
  shape.expected_complete_count=n.official_protections;
  put('expected_official_protection_shape.json',json(shape));
  const scope=rewrite(JSON.parse(O['scope_and_acceptance_contract.json']));
  Object.assign(scope,{source:S.target,source_commit:C.source_commit,
    source_API:{commit:C.independent_API_commit,...pin(I.source_API.raw)},
    source_Root_API:{commit:C.Root_API_commit,...pin(I.current_Root_API.raw)},
    restored_paths:n.protected_paths,payload_locators:n.distinct_payloads,compile_protections:n.compile_protections,
    official_protections:n.official_protections,prior_failed_scope:closed,
    original_protected_paths_preserved:51,original_payload_locators_preserved:51,new_current_evidence_paths:16,
    material_source_changed_from_failed_source:true,current_accepted_source_unmodified_in_operations:true,
    unpublished_draft_support_loss_disclosed:true,unavailable_717_comparison_bodies_not_replayed:true});
  scope.mathematical_scope='The reviewed Bool-projection repair preserves the concrete 21-state table, sample and physical checks and all five public statements. It is intended to establish finite safety/sample/new-physical-edge facts, original-196 seed acceptance, and a concrete failure of Closed. The repaired target is uncompiled. No global invariant, 21-state upper bound, capture authenticity or P196 resolution is claimed.';
  put('scope_and_acceptance_contract.json',json(scope));
  const plan=rewrite(oldPlan);
  Object.assign(plan,{status:C.plan_status,package:C.prefix,branch:C.branch,workflow_path:C.workflow,
    source_sha256:S.target.sha256,source_git_blob:S.target.git_blob,source_bytes:S.target.bytes,
    compile_preparation_commit:C.source_commit,parent_source_prefix:C.source_prefix,parent_source_files:5,
    parent_source_inventory_sha256:F['history/parent_source_inventory.json'].sha256,
    protected_paths:n.protected_paths,distinct_payloads:n.distinct_payloads,
    prospective_compile_protection_entries:n.compile_protections,prospective_official_protection_entries:n.official_protections,
    checkout_payload_count:n.checkout_payloads,checkout_payload_bytes:n.checkout_bytes,
    checkout_maximum_payload_bytes:n.checkout_maximum,checkout_payload_tree:S.index.git_tree,
    source_api_review_commit:C.independent_API_commit,source_Root_API_commit:C.Root_API_commit,
    source_api_review_sha256:I.source_API.sha256,source_preparation_review_sha256:I.source_API.sha256,
    source_Root_API_adoption_sha256:I.current_Root_API.sha256,source_API_roles_alias_one_exact_Root_record:false,
    required_review_status:C.required_ops_status,required_compile_status:C.required_compile_status,
    required_decoder_status:C.required_decoder_status,
    dispatch_schema:'p196-candidate110-concrete21-checkpoint-bool-repair1-compile-official-dispatch-v1',
    prior_failed_scope:closed,prior_failure_verification_sha256:I.failure.sha256,material_source_repair_sha256:I.source_delta.sha256,
    original_protected_paths_preserved:51,original_payload_locators_preserved:51,new_current_evidence_paths:16,
    material_source_changed_from_failed_source:true,
    support_loss_record:desc('history/unpublished_draft_support_loss.json'),
    unpublished_reported_comparison_bodies_available:false,unavailable_comparisons_replayed:0});
  const hashPaths={
    restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',requirements_sha256:'requirements.json',
    harness_sha256:'compile_source/harness/compile_new_module.py',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',
    workflow_sha256:'workflow.yml.draft',dependency_guard_sha256:'require_actual_dependencies.py',
    compile_contract_sha256:'compile_source/first_compile_contract.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',
    inventory_sha256:'compile_source/harness/import_inventory.json',accepted_import_receipt_sha256:'accepted_imports.json',
    checkout_payload_index_sha256:'checkout_payload_index.json',checkout_transport_contract_sha256:'checkout_transport_contract.json',
    dependency_projection_sha256:'accepted_dependency_projection.json',
    official_wrapper_sha256:'official/run_same_object.py',official_helper_sha256:'official/replay_owned_module.py',
    stdout_producer_sha256:'print_retained_diagnostics.py',owned_decoder_source_sha256:'owned_decoder/decode_owned_original.js',
    owned_decoder_contract_sha256:'owned_decoder/binding_contract.json',
    expected_official_protection_shape_sha256:'expected_official_protection_shape.json'};
  for(const [key,p]of Object.entries(hashPaths))plan[key]=F[p].sha256;
  plan.compile_source_files=oldPlan.compile_source_files.map(x=>({path:x.path,...pin(R['compile_source/'+x.path])}));
  plan.donor_operations={commit:C.donor_commit,Root_adoption:C.donor_Root_adoption_commit,
    independent_peer:C.donor_independent_review_commit,Root_record:pin(I.donor_Root_adoption.raw),
    operations_peer:pin(I.donor_operations_review.raw),decoder_peer:pin(I.donor_decoder_review.raw),accepted_checks_replayed:0};
  put('plan.json',json(plan));
  let value=O['run_first_compile.py'];const operations=[];
  function edit(before,after,label,required=true){
    const count=value.split(before).length-1;
    if(!count){if(required)throw Error('Coordinator missing literal '+label);return;}
    value=value.split(before).join(after);operations.push({label,before,after,occurrences:count});
  }
  edit(C.donor_prefix,C.prefix,'current package',false);edit(C.old_runtime,C.runtime,'fresh runtime');
  edit(C.old_staging,C.staging,'fresh staging');
  edit(oldPlan.source_sha256,S.target.sha256,'current source digest');
  edit(oldPlan.source_api_review_sha256,I.source_API.sha256,'current independent source API digest');
  edit("PROTECTED_COUNT = int('51')","PROTECTED_COUNT = int('"+n.protected_paths+"')",'current protection count');
  edit("len(parent_inventory['files']) == 3","len(parent_inventory['files']) == 5",'all five current source-preparation files');
  edit('Three exact published mathematical-source custody inputs','Five exact published mathematical-source custody inputs','source custody count caption');
  edit(oldPlan.status,C.plan_status,'current plan status');
  edit("plan['source_sha256'], 21139)","plan['source_sha256'], "+S.target.bytes+")",'current source length checks');
  edit("plan['source_bytes'] == 21139","plan['source_bytes'] == "+S.target.bytes,'current plan source length');
  edit("official['source_bytes'] == 21139","official['source_bytes'] == "+S.target.bytes,'current official source length');
  edit(pin(O['plan.json']).sha256,F['plan.json'].sha256,'current final plan digest');
  let inverse=value;for(const op of operations.slice().reverse()){
    if(inverse.split(op.after).length-1!==op.occurrences)throw Error('Coordinator inverse ambiguity '+op.label);
    inverse=inverse.split(op.after).join(op.before);
  }
  if(inverse!==O['run_first_compile.py'])throw Error('Coordinator exact inverse mismatch');
  put('run_first_compile.py',value);
  S.program_derivations.push({path:'run_first_compile.py',parent:pin(O['run_first_compile.py']),current:pin(value),
    operations,operation_count:operations.length,substitutions:operations.reduce((n,x)=>n+x.occurrences,0),
    exact_forward:true,exact_inverse:true,subject_evaluations:0});
  S.plan=plan;S.decoder_contract=decoder;S.intake_contract=intake;S.stdout_contract=stdout;S.scope_contract=scope;S.closed_failure=closed;
  return S;
}
return buildConcrete21Repair1Bindings;
