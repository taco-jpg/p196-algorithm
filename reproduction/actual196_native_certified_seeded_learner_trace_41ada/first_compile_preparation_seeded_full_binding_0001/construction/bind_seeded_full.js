function bindCertifiedSeededFull(inputs, pinText) {
  const clone = value => JSON.parse(JSON.stringify(value));
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const records = [];
  const check = (id,condition,actual,expected) => {
    records.push({id,pass:!!condition,actual,expected});
    if (!condition) throw Error('New Seeded binding comparison failed: '+id);
  };
  const f = JSON.parse(inputs.seededFullRaw), fp = pinText(inputs.seededFullRaw);
  check('SB01_exact_new_FULL_bytes', equal(fp,inputs.expectedFullPin), fp,inputs.expectedFullPin);
  const old = inputs.oldBinding.extra_FULLs.find(x=>x.module.endsWith('.NativeSeededEdgeTrace'));
  const module = old.module, identity = old.module_identity;
  const expected = {
    schema:'p196.root.native_seeded_edge_trace.actual_FULL_acceptance.v1',
    status:'FULL_ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_KERNEL_FRESH_TWO_ENDPOINT_AXIOMS',
    acceptance_status:'FULL',
    module, module_count:1, endpoint_count:2,
    source_sha256:identity.source_sha256,source_bytes:identity.source_bytes,
    object_sha256:identity.object_sha256,object_bytes:identity.object_bytes,
    full_kernel_acceptance:true,root_full_acceptance:true,
    accepted_dependencies:40,required_dependencies:40,complete_target_closure:41,
    accepted_imports_unchanged:true,protected_inputs_unchanged:true,
    new_target_compilations:0,historical_target_compilations:1,
    official_replays:1,fresh_imported_axiom_audits:1,fresh_endpoint_audits:2,
    accepted_import_compiles:0,accepted_import_replays:0,source_recompile:false,
    original_log_requests:1,decoder_invocations:1,archive_requests:0,
    original_and_decoder_permanently_closed:true,
    prior_CNF_satisfaction_removed:true,
    same_M_rc_x_pool_label_and_assignment:true,
    actual_capture_authenticity_proved:false,allocator_authenticity_proved:false,
    whole_native_CNF_equivalence_claimed:false,invariant_or_DFA_existence_claimed:false,
    native_enablement:false,P196:'UNRESOLVED'
  };
  let next=2;
  for (const [key,value] of Object.entries(expected))
    check('SB'+String(next++).padStart(2,'0')+'_'+key,equal(f[key],value),f[key],value);
  check('SB_source_git',f.source.git_blob===identity.source_git_blob,f.source.git_blob,identity.source_git_blob);
  check('SB_object_git',f.object.git_blob===identity.object_git_blob,f.object.git_blob,identity.object_git_blob);
  check('SB_source_preparation',f.source.commit==='af257013317a063b5baa009f350709bf979754bd',f.source.commit,'af257013317a063b5baa009f350709bf979754bd');
  check('SB_compile_tuple',f.compile_actual.source_commit==='f730928bbec6205e6a793250647e95a30679e5ce' &&
    f.compile_actual.run_id===52051090231 && f.compile_actual.job_id===160942058639 &&
    f.compile_actual.run_attempt===1 && f.compile_actual.conclusion==='failure',
    f.compile_actual,'Original successful target compile in preserved failed workflow');
  check('SB_official_tuple',f.official_actual.source_commit==='59e6a94e200724b188e2f55d4c11af7a74e4b98e' &&
    f.official_actual.run_id===52058856385 && f.official_actual.job_id===160966941238 &&
    f.official_actual.run_attempt===1 && f.official_actual.conclusion==='success',
    f.official_actual,'Distinct successful same-object official run');
  check('SB_legacy_actual_scope',equal(f.actual,f.compile_actual)&&f.source_commit===f.compile_actual.source_commit&&
    f.run_id===f.compile_actual.run_id&&f.job_id===f.compile_actual.job_id,f.actual,f.compile_actual);
  check('SB_compile_success',f.compile.status==='COMPILER_SUCCESS'&&f.compile.returncode===0,
    {status:f.compile.status,returncode:f.compile.returncode},{status:'COMPILER_SUCCESS',returncode:0});
  check('SB_official_success',f.official_kernel.returncode===0&&f.official_kernel.same_object===true&&
    f.official_kernel.source_recompile===false&&f.imported_axiom_audit.returncode===0&&
    f.imported_axiom_audit.query_invocations===1,
    {kernel:f.official_kernel.returncode,audit:f.imported_axiom_audit.returncode,same_object:f.official_kernel.same_object},
    {kernel:0,audit:0,same_object:true});
  const endpoints=['Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_constructor_labels',
    'Agent104.DFASafety.NativeCNF.NativeSeededEdgeTrace.checked_seeded_edge_trace'];
  const axioms=[{endpoint:endpoints[0],axioms:['propext','Quot.sound']},
    {endpoint:endpoints[1],axioms:['propext','Classical.choice','Quot.sound']}];
  check('SB_ordered_endpoints',equal(f.endpoints,endpoints),f.endpoints,endpoints);
  check('SB_ordered_axioms',equal(f.ordered_axioms,axioms)&&equal(f.imported_axiom_audit.ordered_axioms,axioms),f.ordered_axioms,axioms);
  check('SB_closed_compile_intake',equal(f.original_compile_intake,
    {original_requests:1,decoder_invocations:1,archive_requests:0,permanently_closed:true}),
    f.original_compile_intake,{original_requests:1,decoder_invocations:1,archive_requests:0,permanently_closed:true});
  const selectorPaths=Object.keys(expected).map(k=>[k]).concat([
    ['source'],['object'],['endpoints'],['compile_actual'],['official_actual'],
    ['compile','status'],['compile','returncode'],['compile','receipt_sha256'],
    ['compile','Root_strict_acceptance'],['official_kernel','status'],['official_kernel','returncode'],
    ['official_kernel','same_object'],['official_kernel','source_recompile'],
    ['imported_axiom_audit','status'],['imported_axiom_audit','returncode'],
    ['imported_axiom_audit','query_invocations'],['ordered_axioms'],
    ['original_compile_intake'],['independent_review','commit']]);
  const descriptor={...clone(old),commit:inputs.fullCommit,...fp,genuine_full:true,
    required_fields:selectorPaths.map(field=>({field,value:field.reduce((v,k)=>v[k],f)})),
    status:'ACCEPTED_GENUINE_ROOT_FULL_COMPILE_AND_DISTINCT_OFFICIAL',
    full_record_scope:'Compile and official tuples are separate and exact; workflow failure of the strict run is retained.'};
  const binding=clone(inputs.oldBinding);
  binding.status='INERT_FOUR_EXTRA_FULL_BOUND_ONE_PENDING';
  binding.extra_FULLs=binding.extra_FULLs.map(x=>x.module===module?descriptor:x);
  const inv=clone(inputs.oldInventory);
  inv.status='INERT_43_FULL_ONE_PENDING_GENUINE_FULL';
  inv.accepted_dependency_modules=43;inv.pending_full_dependency_modules=1;
  inv.pending_modules=inv.pending_modules.filter(x=>x!==module);
  inv.availability[module]={status:'ACCEPTED_FULL',commit:inputs.fullCommit,record:fp};
  inv.modules=inv.modules.map(row=>row.module===module?{...row,full_acceptance_commit:inputs.fullCommit,
    full_acceptance:fp,full_kernel_acceptance:true,known_strict_object_only:false,
    source_recompile:false,object_recompiled:false,old_proof_replay:false}:row);
  const plan=clone(inputs.oldPlan);
  plan.status='INERT_43_FULL_ONE_PENDING_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PREPARATION';
  plan.accepted_dependencies=43;plan.pending_full_dependencies=1;
  plan.pending_full_modules=plan.pending_full_modules.filter(x=>x!==module);
  plan.native_seeded_edge_full_acceptance_sha256=fp.sha256;
  plan.unresolved_pin_slots=4;
  const layout=clone(inputs.oldLayout);
  const slot=layout.additions.find(x=>x.path.endsWith('/accepted_dependencies/native_seeded_edge_full_acceptance.json'));
  check('SB_pending_restoration_slot',slot?.pin===null,slot?.pin,null);
  slot.pin=fp;slot.status='EXACT_IMMUTABLE_INPUT';slot.pending_reason=null;
  layout.unresolved_pin_slots=layout.unresolved_pin_slots.filter(x=>x!==slot.path);
  layout.unresolved_pin_slot_count=layout.unresolved_pin_slots.length;
  const obligations=clone(inputs.oldFinalization);
  obligations.status='SOURCE_PREPARATION_ONLY_SEEDED_FULL_BOUND_MIXED_PENDING';
  obligations.pending_modules=inv.pending_modules;
  obligations.unresolved_restoration_slots=layout.unresolved_pin_slots;
  obligations.requirements[0]='Bind the remaining genuine Mixed Root FULL record and its exact source/object/ordered endpoint evidence. Seeded FULL is now bound from the genuine two-run Root receipt. Retain all current 43 accepted rows and every inherited donor input.';
  check('SB_only_one_row_metadata_changed',
    equal(inputs.oldInventory.modules.filter(x=>x.module!==module),inv.modules.filter(x=>x.module!==module)),
    {unchanged_rows:43}, {unchanged_rows:43});
  check('SB_only_one_extra_descriptor_changed',
    equal(inputs.oldBinding.extra_FULLs.filter(x=>x.module!==module),binding.extra_FULLs.filter(x=>x.module!==module)),
    {unchanged_descriptors:4},{unchanged_descriptors:4});
  check('SB_historical_source_API_counts_preserved',
    equal(binding.source_API_required_fields,inputs.oldBinding.source_API_required_fields)&&
    equal(binding.Root_source_API_required_fields,inputs.oldBinding.Root_source_API_required_fields)&&
    equal(binding.source_freeze_counts,inputs.oldBinding.source_freeze_counts),
    'Exact historical source/API selectors retained','Exact historical source/API selectors retained');
  check('SB_Mixed_remains_pending',inv.pending_modules.length===1&&inv.pending_modules[0].endsWith('.NativeSeededLearnerTrace')&&
    binding.extra_FULLs.find(x=>x.module.endsWith('.NativeSeededLearnerTrace')).genuine_full===false,
    inv.pending_modules,['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSeededLearnerTrace']);
  check('SB_no_actual_or_final_counts_invented',plan.actual_source_commit===null&&plan.actual_object===null&&
    plan.protected_paths===null&&plan.checkout_payload_tree===null&&plan.execution_authorized===false&&
    layout.final_bound_requirements===null&&layout.unresolved_pin_slot_count===4,
    {actual:plan.actual_source_commit,object:plan.actual_object,requirements:layout.final_bound_requirements,pending_slots:layout.unresolved_pin_slot_count},
    {actual:null,object:null,requirements:null,pending_slots:4});
  return {binding,inventory:inv,plan,layout,obligations,descriptor,
    comparisons:{schema:'p196-certified-seeded-FULL-new-binding-comparisons-v1',
      status:'PASS_NEW_SEEDED_BINDING_ONLY',passed:records.length,failed:0,records,
      old_validators_replayed:0,subject_calls:0,decoder_calls:0,original_calls:0,proof_calls:0,
      operations_finalized:false,Mixed_FULL_pending:true}};
}
return bindCertifiedSeededFull;