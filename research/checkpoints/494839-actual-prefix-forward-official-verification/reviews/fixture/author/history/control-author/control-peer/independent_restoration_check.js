function reviewForwardRestoration(p,H){
  const checks=[],ck=(id,pass,details={})=>checks.push({id,pass:!!pass,...details});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pinEq=(a,b)=>["git_blob","bytes","sha256"].every(k=>a?.[k]===b?.[k]);
  const B=p.baseline.value,R=p.current.value,I=p.inverse.value,K=p.contract.value;
  ck("baseline_pin",pinEq(H.pin(p.baseline.text),p.baseline.pin));ck("current_pin",pinEq(H.pin(p.current.text),p.current.pin));
  ck("inverse_baseline_pin",pinEq(I.baseline,p.baseline.pin));ck("inverse_current_pin",pinEq(I.current,p.current.pin));
  let forward=JSON.parse(p.baseline.text);
  for(const [n,o] of I.operations.entries()){
    ck("forward_presence_"+n,Object.prototype.hasOwnProperty.call(forward,o.field)===o.before_present,{field:o.field});
    ck("forward_value_"+n,!o.before_present||equal(forward[o.field],o.before),{field:o.field});
    if(o.after_present)forward[o.field]=o.after;else delete forward[o.field];
  }
  ck("whole_forward_value",equal(forward,R));ck("whole_forward_bytes",JSON.stringify(forward,null,2)+"\n"===p.current.text);
  let reverse=JSON.parse(p.current.text);
  for(const [n,o] of [...I.operations].reverse().entries()){
    ck("reverse_presence_"+n,Object.prototype.hasOwnProperty.call(reverse,o.field)===o.after_present,{field:o.field});
    ck("reverse_value_"+n,!o.after_present||equal(reverse[o.field],o.after),{field:o.field});
    if(o.before_present)reverse[o.field]=o.before;else delete reverse[o.field];
  }
  ck("whole_inverse_value",equal(reverse,B));ck("whole_inverse_bytes",JSON.stringify(reverse,null,2)+"\n"===p.baseline.text);
  const changed=Object.keys({...B,...R}).filter(k=>!equal(B[k],R[k])).sort();
  ck("exact_18_changed_fields",changed.length===18&&equal(changed,I.operations.map(o=>o.field).sort()));
  ck("scope_contract",equal(R.scope,K.scope));ck("schema_contract",R.schema===K.restoration_schema);ck("status_contract",R.status===K.restoration_status);
  ck("ready_false",R.ready===false);ck("required35",R.required_synthetic_cases===35&&K.required_synthetic_cases===35);
  ck("original_objects_empty",equal(R.original_objects,[]));ck("official_selector_empty",equal(R.selected_official_modules,[]));
  for(const field of ["foundation_bundle","prior_official","limits","official_success_authentication_basis","qualified_forward_original","external","required_synthetic_cases","source_checkpoint_role","repository"])ck("complete_unchanged_"+field,equal(R[field],B[field]));
  ck("full23_foundation_records_contract",equal(R.foundation_bundle.selected,K.foundation_selected)&&K.foundation_selected.length===23);
  const baseBy=Object.fromEntries(B.foundation_bundle.selected.map(x=>[x.module,x]));
  for(const row of R.foundation_bundle.selected){
    ck("original_complete_record_"+row.module,equal(row,baseBy[row.module]));
    ck("original_imports_"+row.module,equal(R.imports[row.module],B.imports[row.module]));
    ck("original_qualification_"+row.module,row.qualification===baseBy[row.module].qualification);
  }
  ck("all_imports_contract",equal(R.imports,K.imports));ck("24_import_records",Object.keys(R.imports).length===24);
  const s=R.subjects[0],ks=K.subjects[0];
  ck("one_subject",R.subjects.length===1);
  for(const field of Object.keys(ks))ck("subject_contract_"+field,equal(s[field],ks[field]));
  ck("source_peer_binding",pinEq(s.source_peer,p.source_review.pin));
  ck("source_handoff_binding",pinEq(s.source_handoff,p.source_handoff.pin));
  ck("flat_source_review",R.source_reviews.length===1&&Object.keys(R.source_reviews[0]).sort().join(",")==="bytes,git_blob,sha256"&&pinEq(R.source_reviews[0],p.source_review.pin));
  ck("full_old_process",equal(R.prior_forward_diagnostic.execution,p.process.value));
  ck("full_old_stdout",R.prior_forward_diagnostic.stdout===p.stdout.text);
  ck("full_history_contract",equal(R.prior_forward_diagnostic,K.prior_forward_diagnostic));
  ck("old_original_history_preserved",equal(R.history.previous_original_objects,B.original_objects));
  ck("old_subject_history_preserved",equal(R.history.previous_subjects,B.subjects));
  ck("all_nested_old_history_preserved",equal(R.history.complete_previous_history,B.history));
  ck("old_qualifications_preserved",equal(R.history.previous_qualification,B.qualification));
  ck("old_source_packet_preserved",equal(R.history.previous_source_packet,B.source_packet));
  ck("old_checkpoint_provenance_preserved",equal(R.history.previous_source_checkpoint_provenance,B.source_checkpoint_provenance));
  ck("current_base_checkpoint",R.source_checkpoint===K.source_checkpoint&&R.source_checkpoint_provenance.base_checkpoint===K.source_checkpoint);
  ck("base_only",R.source_checkpoint_role==="BASE_ONLY"&&R.source_checkpoint_provenance.role==="BASE_ONLY");
  ck("source_presence_not_claimed",R.source_checkpoint_provenance.source_presence_at_base==="NOT_ASSERTED");
  for(const [field,pin] of [["controller",p.controller.pin],["controller_inverse",p.controller_inverse.pin],["controller_api",p.controller_api.pin],["runtime_contract",p.contract.pin],["source",s.source],["source_handoff",p.source_handoff.pin]])ck("packet_"+field,pinEq(R.source_packet[field],pin));
  ck("staged_metadata_contract",equal(R.stage_needs.diagnostic_metadata,K.required_gate_metadata));
  ck("exact_gate_metadata_names",equal(R.stage_needs.required_gate_metadata,["RESTORATION.json","OFFICIAL_AUTHENTICATION_BASIS.json","FORWARD_DIAGNOSTIC_EXECUTION.json","FORWARD_DIAGNOSTIC_STDOUT.txt"]));
  for(const field of ["branch","workflow","owned_prefix"])ck("stage_"+field,R.stage_needs[field]===K[field]);
  ck("single_shared_23_plus1",equal(R.stage_needs.single_shared_import_root,{originals:23,new_destinations:1,total:24}));
  ck("subject_only_order",equal(R.stage_needs.compile_order,[s.module]));
  ck("three_current_prints",R.stage_needs.new_source_axiom_commands===3);
  ck("historical_forward_not_installed",R.stage_needs.qualified_forward_original_role==="HISTORICAL_ONLY_NOT_INSTALLED");
  ck("no_activation",R.stage_needs.candidate_readiness_and_root_activation==="PENDING");
  ck("no_reclassification",R.qualification.previous_qualifications_reclassified===false&&R.qualification.canonical_acceptance===false&&R.qualification.ledger_changed===false);
  for(const field of ["compiler_invocations","subject_invocations","controller_invocations","fixture_invocations","original_object_payload_reads","original_archive_opens","original_artifact_requests","transition_or_census_evaluations","host_probes","ref_actions","selected_diagnostic_subject_reverifications","accepted_dependency_recompiles"])ck("zero_execution_"+field,R.execution[field]===0);
  return {schema:"p196-forward-restoration-independent-comparison-v1",status:checks.every(x=>x.pass)?"METADATA_SOURCE_CHECKS_PASS_EXECUTION_PENDING":"METADATA_BLOCKER",baseline:p.baseline.pin,current:p.current.pin,inverse:p.inverse.pin,contract:p.contract.pin,checks,summary:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},qualification:{payload_or_archive_access:0,compiler_or_host_calls:0,local2_unchanged:true}};
}
