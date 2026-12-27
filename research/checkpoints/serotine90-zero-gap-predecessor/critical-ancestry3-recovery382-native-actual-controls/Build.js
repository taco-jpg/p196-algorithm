/* Pure source construction. Does not invoke a native actual reader or any decoder. */
function buildRecovery382NativeActualControls(input,U){
  const require=(x,m)=>{if(!x)throw Error(m);};
  const rec=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  for(const[name,w]of Object.entries(input.inputs)){
    require(w&&typeof w.body==="string"&&w.record,"Missing complete source wrapper "+name);
    U.assertIdentity(rec(w.body),norm(w.record),"complete construction input "+name);
  }
  const W=input.inputs,oldT=JSON.parse(W.donor_template.body),spec=JSON.parse(W.producer_spec.body);
  const authority=JSON.parse(W.recovery_authority.body),scope=JSON.parse(oldT.fixed_scope.body);
  const exact=(w,sha,label)=>require(norm(w.record).computed_git_blob===sha,"Unexpected "+label);
  exact(W.donor_verifier,"dcdcfc102917176e3b22eea17efac0a24e820350","reviewed native donor");
  exact(W.donor_template,"bab8c5782820ea039b83d0f27a0df644ca271116","reviewed template donor");
  exact(W.native_controller,"23171a2b62bc9615f18fd5247d7c6cab1a32bf49","literal native controller");
  require(spec.schema==="p196-critical-ancestry3-recovery382-host-spec-v1","Current recovery producer schema");
  require(spec.root_authority_source_pending===false,"No final construction from a pending recovery authority");
  require(eq(norm(spec.component.controller),norm(W.native_controller.record))&&
    eq(norm(spec.component.scope),norm(oldT.fixed_scope.record))&&
    eq(norm(spec.component.inactive_binding),norm(oldT.fixed_binding_template.record)),"Frozen component selection");
  require(eq(spec.native_prior_debits,{attempts:1,wall_seconds:154,cpu_seconds:141})&&
    eq(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&
    eq(spec.native_limits,scope.limits)&&eq(spec.runtime,scope.runtime),"Literal native controls");
  U.assertIdentity(norm(W.recovery_authority.record),norm(spec.parent.root_recovery_authority_record),"final382 recovery authority");
  require(authority.schema==="p196-critical-ancestry3-recovery382-root-authority-v1"&&
    authority.state==="ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT","Genuine fixed382 custody authority");
  require(spec.parent.artifact.id===17985147567&&spec.parent.artifact.bytes===1225176904&&
    spec.parent.artifact.sha256==="c200f58bee53364567f26693a80199392397671993f1790c490cf248671d3819","Exact newly retained382 artifact");
  require(authority.new_native_attempts===0&&
    authority.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"&&
    eq(authority.prior_native_costs,spec.native_prior_debits),"No measured-zero or prior-cost reset");
  const selected={host:norm(W.producer_host.record),spec:norm(W.producer_spec.record),
    authority:norm(W.recovery_authority.record),native_controller:norm(W.native_controller.record)};
  let body=W.donor_verifier.body;
  const verifierStages=[];
  const edit=(before,after,label)=>{
    const positions=[];let at=0;
    while((at=body.indexOf(before,at))!==-1){positions.push(at);at+=before.length;}
    require(before.length>0&&positions.length===1,"Unique bounded change "+label+": "+positions.length);
    const old=body,pos=positions[0];body=body.slice(0,pos)+after+body.slice(pos+before.length);
    verifierStages.push({label,before_record:rec(old),after_record:rec(body),
      positions:[{offset_utf16:pos,removed:before,inserted:after}]});
  };
  edit("function verifyCriticalAncestry3Recovery378Actual(input, U) {",
    "function verifyCriticalAncestry3Recovery382Actual(input, U) {","new pure entry");
  edit('input.schema === "p196-critical-ancestry3-recovery378-actual-input-v1"',
    'input.schema === "p196-critical-ancestry3-recovery382-actual-input-v1"',"new input schema");
  const authorityBlock=[
    '  const recoverySpec=authored(input.fixed_recovery382_host_spec,'+JSON.stringify(selected.spec)+',"fixed recovery382 host spec");',
    '  const recoveryAuthority=authored(input.fixed_recovery382_authority,'+JSON.stringify(selected.authority)+',"fixed failed382 custody authority");',
    '  require(recoverySpec.schema==="p196-critical-ancestry3-recovery382-host-spec-v1"&&recoverySpec.root_authority_source_pending===false,"Bound literal recovery382 producer");',
    '  const custodyParent=recoverySpec.parent,virtual378=recoverySpec.retained378,virtual376=recoverySpec.retained_companion;',
    '  pinned(recoverySpec.component.controller,'+JSON.stringify(selected.native_controller)+',"Unchanged native source through recovery382");',
    '  pinned(recoverySpec.component.scope,input.fixed_scope.record,"Unchanged native scope through recovery382");',
    '  pinned(recoverySpec.component.inactive_binding,input.fixed_binding_template.record,"Unchanged native binding through recovery382");',
    '  same(recoverySpec.native_limits,scope.limits,"Same native limit table");',
    '  same(recoverySpec.native_group_caps,budget,"Same cumulative group after pre-native382 failure");',
    '  same(recoverySpec.native_prior_debits,prior,"Same charged378 native prior");',
    '  same(recoverySpec.runtime,scope.runtime,"Same R95 runtime");',
    '  require(recoveryAuthority.schema==="p196-critical-ancestry3-recovery382-root-authority-v1"&&recoveryAuthority.state==="ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT","Fixed382 is custody-only authority");',
    '  pinned(input.fixed_recovery382_authority.record,custodyParent.root_recovery_authority_record,"Producer selects the whole382 custody authority");',
    '  const failed382Execution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,custodyParent[k]]));',
    '  failed382Execution.terminal_outcome="FAILURE";',
    '  same(recoveryAuthority.execution,failed382Execution,"Exact original382 failure execution");',
    '  same(recoveryAuthority.artifact,{...custodyParent.artifact,name:custodyParent.artifact_name},"Exact physical382 archive authority");',
    '  pinned(recoveryAuthority.primary_binding_record,custodyParent.primary_binding_record,"Exact original382 primary binding authority");',
    '  pinned(recoveryAuthority.root_failure_review_record,custodyParent.root_failure_review_record,"Exact Root382 diagnostic authority");',
    '  pinned(recoveryAuthority.independent_failure_review_record,custodyParent.independent_failure_review_record,"Exact peer382 diagnostic authority");',
    '  same(recoveryAuthority.retained378_artifact,virtual378.artifact,"Virtual378 custody descriptor");',
    '  pinned(recoveryAuthority.retained378_binding_record,virtual378.primary_binding_record,"Virtual378 original binding authority");',
    '  same(recoveryAuthority.retained378_member,recoverySpec.current_parent_producer.whole_retained378_member,"Exact retained378 member role");',
    '  same(recoveryAuthority.prior_native_costs,prior,"No extra charge or reset from pre-native382");',
    '  require(recoveryAuthority.new_native_attempts===0&&recoveryAuthority.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"&&recoveryAuthority.native_admission===false,"Pre-native382 is a source-order deduction, not a measured zero or proof admission");',
    '  require(recoveryAuthority.archive_body_held===false&&recoveryAuthority.binding_body_held===false&&recoveryAuthority.host_result_body_held===false,"Historical source authority does not invent original body custody");',
    '  pass("Genuine failed382 custody is distinct from charged failed378 native history");',
    ''
  ].join("\n");
  edit('  const e=input.external_expected;',authorityBlock+'  const e=input.external_expected;',"fixed custody-only382 authority");
  edit('  for(const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])require(hex40(e[k]),"Unbound external "+k);',
    '  pinned(e.host_controller_record,'+JSON.stringify(selected.host)+',"Exact reviewed recovery382 outer producer");\n'+
    '  for(const k of ["host_source_review","host_actual_output_review","source_commit","base_commit"])require(hex40(e[k]),"Unbound external "+k);',"exact new outer source pin");
  edit('  safeAbs(e.runner_temp,"runner_temp");',
    '  require(e.source_commit!==custodyParent.source_commit&&e.run_id!==custodyParent.run_id&&e.job_id!==custodyParent.job_id,"Original failed382 cannot be the new native execution");\n'+
    '  same(e.workflow_name,recoverySpec.workflow.name,"Recovery382 current workflow");\n'+
    '  same(e.job_name,recoverySpec.workflow.job_key,"Recovery382 current native job key");\n'+
    '  safeAbs(e.runner_temp,"runner_temp");',"separate new execution from failed382");
  edit('  pinned(binding.current_carrier_record,e.current_carrier_expected,"Externally authenticated whole new recovery378 primary");',
    '  pinned(binding.current_carrier_record,e.current_carrier_expected,"Externally authenticated physical whole382 primary");\n'+
    '  require(e.current_carrier_expected.bytes===custodyParent.artifact.bytes&&e.current_carrier_expected.sha256===custodyParent.artifact.sha256,"Current copy consumes only the new382 primary descriptor");\n'+
    '  same(binding.whole_current_carrier_custody,e.runner_temp+"/"+recoverySpec.paths.output_directory+"/"+recoverySpec.paths.archive,"Exact physical whole382 custody path");',"new physical current carrier");
  const copyFields=["schema","status","source_commit","base_commit","run_id","job_id","attempt",
    "root_input_review","current_host_source_review","current_carrier_record","compact_record","foundation_authority",
    "copied_files","runtime_manifest_sha256","runtime_manifest_record","runtime_archive_record","runtime_companion_authority_record",
    "current_recovery_authority_record","current_primary_binding_record","retained378_record","retained378_primary_binding_record",
    "retained378_recovery_authority_record","retained378_virtual","retained_companion_record","retained_companion_virtual",
    "companion_manifest_record","original_producer_primary_binding_record","current_carrier_fully_authenticated","compact_fully_authenticated",
    "project_objects_installed","project_files_installed","other_parent_project_objects_installed","accepted_dependency_compiles",
    "accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests",
    "current_native_prior_attempts","native_acceptance_claimed"];
  const copyBlock=[
    '  keys(copy,'+JSON.stringify(copyFields)+',"Literal recovery382 Foundation-copy fields");',
    '  pinned(copy.current_recovery_authority_record,input.fixed_recovery382_authority.record,"Copy binds current382 custody authority");',
    '  pinned(copy.current_primary_binding_record,custodyParent.primary_binding_record,"Copy binds original382 primary inventory");',
    '  pin(copy.retained378_record);',
    '  require(copy.retained378_record.bytes===virtual378.artifact.bytes&&copy.retained378_record.sha256===virtual378.artifact.sha256&&copy.retained378_virtual===true,"Authenticated retained378 is virtual provenance");',
    '  pinned(copy.retained378_primary_binding_record,virtual378.primary_binding_record,"Exact virtual378 primary binding");',
    '  pinned(copy.retained378_recovery_authority_record,input.fixed_prior_failure_authority.record,"Charged native378 authority remains fixed");',
    '  pinned(copy.retained_companion_record,recoverySpec.retained378_producer.whole_companion_record,"Exact retained376 companion identity");',
    '  require(copy.retained_companion_virtual===true,"Closed376 remains virtual");',
    '  pinned(copy.runtime_companion_authority_record,virtual376.root_runtime_authority_record,"Literal376 runtime authority");',
    '  pinned(copy.companion_manifest_record,virtual376.manifest_record,"Literal376 companion manifest");',
    '  pinned(copy.original_producer_primary_binding_record,virtual376.primary_binding_record,"Literal376 original primary binding");',
    '  pinned(copy.runtime_archive_record,recoverySpec.retained378_producer.runtime_archive_record,"Exact retained R95 ZIP");',
    '  pin(copy.runtime_manifest_record);',
    '  require(copy.runtime_manifest_record.sha256===scope.runtime.manifest_sha256,"Reported exact R95 manifest identity");',
    '  pass("Copy joins physical382 and virtual378/376 originals without new native debit or old endpoint credit");',
    ''
  ].join("\n");
  edit('  pass("Mandatory external host provenance, one materialized component binding and exact separate Foundation copy original");',
    copyBlock+'  pass("Mandatory external host provenance, one materialized component binding and exact separate Foundation copy original");',"complete current-copy provenance");
  edit('    schema:"p196-critical-ancestry3-original-data-verification-v1",',
    '    schema:"p196-critical-ancestry3-recovery382-original-data-verification-v1",',"recovery382 result schema");
  edit('    old_proof_suites_executed:0,native_processes_executed_by_verifier:0,',
    '    recovery382_host_spec_record:pin(input.fixed_recovery382_host_spec.record),recovery382_authority_record:pin(input.fixed_recovery382_authority.record),\n'+
    '    custody_only_failed382_execution:failed382Execution,current_physical_carrier_artifact:custodyParent.artifact,\n'+
    '    failed382_native_attempts_basis:"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER",failed382_native_process_count_measured:null,\n'+
    '    failed382_extra_native_charge_applied:false,retained378_record:pin(copy.retained378_record),retained378_virtual:true,\n'+
    '    retained376_companion_record:pin(copy.retained_companion_record),retained376_virtual:true,\n'+
    '    old_proof_suites_executed:0,native_processes_executed_by_verifier:0,',"honest physical/virtual result provenance");
  new Function(body); // Parse the declaration only. The actual verifier is not invoked.
  const verifier={body,record:rec(body)};
  const t=JSON.parse(W.donor_template.body);
  t.schema="p196-critical-ancestry3-recovery382-actual-input-v1";
  t.status="SOURCE_ONLY_CURRENT_RECOVERY382_NATIVE67_AND_SEPARATE_BINDING_COPY_UNBOUND";
  t.fixed_recovery382_host_spec={record:selected.spec,body:W.producer_spec.body};
  t.fixed_recovery382_authority={record:selected.authority,body:W.recovery_authority.body};
  t.source_verifier=verifier.record;
  t.source_entry="verifyCriticalAncestry3Recovery382Actual";
  t.qualification={...t.qualification,original_native_verifier_reused:norm(W.donor_verifier.record).computed_git_blob,
    recovery382_host_spec:selected.spec,recovery382_authority:selected.authority,
    new_current_carrier_role:"PHYSICAL_WHOLE382_PRIMARY",
    virtual_ancestors:["RETAINED378_PRIMARY","RETAINED376_RUNTIME_COMPANION"],
    failed382_attempts_basis:"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER",
    failed382_native_process_count_measured:null,failed382_native_charge_added:false,
    recovery_qualification:"Only the outer physical carrier/copy provenance changes. The current native3/6/27, nine stages,67 originals,22 NULL external fields, three repaired sources, six full audits and charged378 prior1/154/141 are unchanged. Failed382 grants custody only and supplies no measured-zero counter or native acceptance."};
  require(Object.keys(t.external_expected).length===22&&Object.values(t.external_expected).every(v=>v===null)&&
    Object.keys(t.raw_files).length===0,"Current native input must remain wholly unbound");
  const template={body:JSON.stringify(t,null,2)+"\n",value:t};template.record=rec(template.body);
  const oldC=JSON.parse(W.donor_contract.body),oldR=JSON.parse(W.donor_recipe.body);
  const c={...oldC,schema:"p196-critical-ancestry3-recovery382-native-actual-output-contract-v1",
    verifier:verifier.record,input_template:template.record,entry:"verifyCriticalAncestry3Recovery382Actual(input,U)",
    unchanged_donor:norm(W.donor_verifier.record),reviewed_donor_source_peer:W.donor_peer_index.record,
    recovery_outer_producer:selected.host,recovery_host_spec:selected.spec,recovery382_authority:selected.authority,
    current_carrier:"Physical whole382 primary17985147567; prior378 primary and376 companion remain virtual provenance.",
    copy_original_fields:copyFields,copy_original_field_count:copyFields.length,
    fixed_custody_parent:{execution:authority.execution,artifact:authority.artifact,primary_binding_record:authority.primary_binding_record,
      root_failure_review_record:authority.root_failure_review_record,independent_failure_review_record:authority.independent_failure_review_record},
    failed382_qualification:{native_attempts:0,basis:"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER",measured_native_process_count:null,
      new_native_charge_applied:false,native_admission:false},
    separate_export:{prefix:"ANCESTRY3_HOST_BINDING",schema:"p196-critical-ancestry3-host-original-binding-copy-export-v1",
      transfer_ids:[9100000000,9100000001],members:["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],
      native_raw_members_added:0},
    preserved_native_semantics:["All native process/lossless-token/context/axiom/replay checks remain literal outside the bounded provenance changes.",
      "Current native evidence is absent. Fixed authority bodies concern already observed failed382 custody and prior failed378 native costs."],
    independent_source_review:null,actual_output_review:null};
  const contract={body:JSON.stringify(c,null,2)+"\n",value:c};contract.record=rec(contract.body);
  const r={...oldR,schema:"p196-critical-ancestry3-recovery382-native-actual-input-recipe-v1",
    input_template:template.record,verifier:verifier.record,entry:"verifyCriticalAncestry3Recovery382Actual(input,U)",
    fixed_outer_custody:[selected.spec,selected.authority],
    steps:[
      "Use only Root-supplied genuine current terminal metadata and saved original LOG. This reader has no I/O or acquisition.",
      "Use the unchanged generic native decoder and ANCESTRY3_HOST_BINDING decoder on that saved LOG under their separate reviewed contracts. Keep67 native originals separate from the two complete binding/copy originals.",
      "Require the independently reviewed current recovery382 outer boundary. It must authenticate the physical whole382 carrier, both virtual ancestors and the two exact current originals.",
      "Copy this exact NULL template; fill only the22 declared external_expected slots and raw_files. Preserve every fixed body, including the charged378 authority and custody-only382 authority.",
      "Set current_carrier_expected to the actual whole382 record observed by the outer verifier. The new current execution differs from failed382 and the old admitted25 execution. Supply the three actual materialization paths and the exact saved outer-review identity.",
      "Only after genuine current output exists may Root invoke the new entry once. Complete native acceptance requires all nine passing stages, both compiler observations,67 complete native originals and exact1/2→1/8→4/11 epochs. Partial failure supplies diagnostics only."
    ],
    qualification:"Complete before/after donor sources and bounded positioned changes are preserved. No old source gate, actual reader, decoder, native process, fixture or provider original was invoked during this construction."};
  const recipe={body:JSON.stringify(r,null,2)+"\n",value:r};recipe.record=rec(recipe.body);
  const wholeStage=(before,after,label)=>({label,before_record:before.record,after_record:after.record,
    positions:[{offset_utf16:0,removed:before.body,inserted:after.body}]});
  const pairs=[
    {role:"verifier",before:{record:W.donor_verifier.record,body:W.donor_verifier.body},after:verifier,stages:verifierStages},
    ...[["template",W.donor_template,template],["contract",W.donor_contract,contract],["recipe",W.donor_recipe,recipe]].map(([role,before,after])=>
      ({role,before:{record:before.record,body:before.body},after:{record:after.record,body:after.body},stages:[wholeStage(before,after,"complete "+role+" delta")]}))
  ];
  return {schema:"p196-critical-ancestry3-recovery382-native-actual-construction-v1",selected,
    verifier,template,contract,recipe,pairs,
    counts:{whole_pairs:pairs.length,stages:pairs.reduce((n,p)=>n+p.stages.length,0),
      positions:pairs.reduce((n,p)=>n+p.stages.reduce((a,s)=>a+s.positions.length,0),0),
      current_external_nulls:22,native_originals:67,separate_originals:2,copy_original_fields:copyFields.length},
    source_only:true,builder_invocations:1,actual_reader_invocations:0,old_actual_reader_invocations:0,
    decoder_invocations:0,native_processes:0,provider_original_requests:0};
}
