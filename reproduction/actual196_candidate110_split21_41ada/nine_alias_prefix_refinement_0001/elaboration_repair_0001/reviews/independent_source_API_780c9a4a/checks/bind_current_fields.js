function bindNineAliasRepairCurrentFields(K){
 const I=load(K+"_inputs"), A=load(K+"_json:sourceAPI"), D=load(K+"_json:delta"), F=load(K+"_json:diagnosis"), O=load(K+"_observed"), B=load(K+"_subjectReadbackResult"), S=load(K+"_sourceChecks"), Z=load(K+"_selectorResolution"), V=load(K+"_json:reference/accepted_import_inventory.json");
 const passed=id=>S.checks.find(x=>x.id===id)?.pass===true;
 const p=load(K+"_pin:source"),old=load(K+"_pin:oldSource");
 if(S.passed!==329||Z.passed!==5||Z.failed!==0||Z.source_findings!==0)throw Error("retained current comparison boundary");
 const current={
 status:"PASS_NINE_ALIAS_PREFIX_REFINEMENT_FIN_NORMALIZATION_REPAIR1_SOURCE_API",
 module:A.module,namespace:A.namespace,source_bytes:p.bytes,source_sha256:p.sha256,source_git_blob:p.git_blob,
 old_source_bytes:old.bytes,old_source_sha256:old.sha256,source_status:"UNCOMPILED",
 declaration_count:O.declarations.length,definition_count:O.definitions.length,theorem_statement_count:O.theorems.length,
 endpoint_count:load(K+"_qualifiedEndpoints").length,endpoints:load(K+"_qualifiedEndpoints"),
 changed_proof_bodies:O.changed_bodies,normalization_sites:D.edits.length,added_bytes:p.bytes-old.bytes,
 all_declaration_headers_unchanged:O.all_headers_unchanged,all_definitions_unchanged:O.all_definitions_unchanged,
 all_theorem_statements_unchanged:O.all_headers_unchanged,other_theorem_bodies_unchanged:O.other_theorem_bodies_unchanged,
 all_existing_prints_unchanged:passed("five print commands preserved"),imports_unchanged:passed("imports unchanged"),
 exact_forward_inverse:O.forward_exact&&O.inverse_exact,new_sorry_admit_axioms:!passed("no sorry/admit/axiom/native_decide added"),
 accepted_dependencies:V.modules.length,target_closure:V.modules.length+1,pending_FULL_dependencies:V.pending_full_dependency_modules.length,
 actual_old_compiler_status:F.compiler.status,actual_old_compiler_returncode:F.compiler.returncode,actual_old_error_sites:O.actual_error_lines.length,
 actual_old_original_closed:F.scope_counters.original===1&&F.scope_counters.old_attempt_permanently_closed,
 actual_old_decoder_closed:F.scope_counters.decoder===1&&F.scope_counters.old_attempt_permanently_closed,
 actual_old_observer_closed:F.scope_counters.observer===1&&F.scope_counters.old_attempt_permanently_closed,
 current_compiler_calls:0,current_kernel_calls:0,current_finite_evaluations:0,current_original_calls:0,current_decoder_calls:0,current_archive_calls:0,prior_proof_replays:0,
 source_proof_success_claimed:false,full_kernel_acceptance:false,execution_authorized:false,P196:"UNRESOLVED",
 reviewed_commit:B.commit,reviewed_tree:B.root_tree,reviewed_owned_tree:B.owned_tree,source_manifest_sha256:load(K+"_pin:manifest").sha256,publication_paths_exact:B.paths};
 const expected=load(K+"_json:currentRequest").required_review_fields;
 const checks=Object.entries(expected).map(([field,value])=>({field,pass:JSON.stringify(current[field])===JSON.stringify(value),actual:current[field],expected:value}));
 return {schema:"p196.nine_alias.independent.current_required_fields.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",current,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,prior_current_successes_adopted:334,old_check_replays:0,subject_calls:0};
}