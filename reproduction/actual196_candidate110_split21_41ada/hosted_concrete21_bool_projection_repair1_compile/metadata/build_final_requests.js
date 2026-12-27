function buildConcrete21Repair1FinalRequest(C,O,I,S,H,critical) {
 const F=S.files,R=S.raw,json=v=>JSON.stringify(v,null,2)+'\n',pin=s=>H.pinText(s);
 const desc=p=>({path:p,bytes:F[p].bytes,sha256:F[p].sha256,git_blob:F[p].git_blob});
 function put(p,v){const raw=typeof v==='string'?v:json(v);R[p]=raw;F[p]={path:p,mode:'100644',...pin(raw)};}
 put('validation/current_summary.json',{schema:'p196-concrete21-repair1-rebuilt-source-summary-v1',
   status:'PASS_32_CURRENT_COMPILATION_BINDINGS_INDEPENDENT_REVIEW_PENDING',
   current_critical_binding_checks:critical.total,current_critical_binding_passed:critical.passed,
   current_critical_binding_failed:critical.failed,program_derivatives:S.program_derivations.length,
   exact_source_operations:S.program_derivations.reduce((n,x)=>n+x.operation_count,0),
   exact_source_substitutions:S.program_derivations.reduce((n,x)=>n+x.substitutions,0),
   old_717_comparison_bodies:'UNAVAILABLE_UNPUBLISHED',old_717_comparisons_replayed:0,
   accepted_parent_validators_replayed:0,source_only:true,subject_calls:0,original_requests:0,execution_authorized:false});
 const controls=['source_manifest.json','review_request.json','owned_decoder/review_request.json'];
 const rows=Object.values(F).filter(x=>!controls.includes(x.path)).map(({path,bytes,sha256,git_blob})=>({path,bytes,sha256,git_blob})).sort((a,b)=>a.path.localeCompare(b.path));
 const m={schema:'p196-hosted-candidate110-concrete21-checkpoint-source-manifest-v1',
   status:'REBUILT_MATERIAL_BOOL_REPAIR1_CURRENT_SOURCE_PENDING_INDEPENDENT_REVIEW',
   module:C.module,module_count:1,endpoint_count:5,endpoints:C.endpoints,source_commit:C.source_commit,
   source_sha256:S.target.sha256,source_bytes:S.target.bytes,source_API_commit:C.independent_API_commit,
   source_API_sha256:I.source_API.sha256,source_Root_API_commit:C.Root_API_commit,
   source_Root_API_sha256:I.current_Root_API.sha256,source_API_recovery_disclosure_preserved:true,
   accepted_dependencies:19,required_dependencies:19,pending_full_dependencies:0,target_closure:20,
   protected_paths:S.counts.protected_paths,distinct_payloads:S.counts.distinct_payloads,
   prospective_compile_protection_entries:S.counts.compile_protections,
   prospective_official_protection_entries:S.counts.official_protections,
   checkout_payload_count:S.counts.checkout_payloads,checkout_payload_tree:S.index.git_tree,
   checkout_payload_bytes:S.counts.checkout_bytes,checkout_maximum_payload_bytes:S.counts.checkout_maximum,
   exact_program_derivatives:S.program_derivations.length,
   exact_source_operations:S.program_derivations.reduce((n,x)=>n+x.operation_count,0),
   exact_source_substitutions:S.program_derivations.reduce((n,x)=>n+x.substitutions,0),
   completed_author_critical_binding_checks:critical.total,
   completed_author_critical_binding_passes:critical.passed,unavailable_old_717_bodies_not_reconstructed:true,
   unavailable_old_comparisons_replayed:0,accepted_validator_replays:0,
   files:rows,control_files_excluded:controls,all_control_files_bound_by_immutable_publication:true,
   source_only:true,execution_authorized:false,compiler_calls:0,kernel_calls:0,decoder_calls:0,
   producer_calls:0,original_requests:0,artifact_reads:0,workflow_activations:0,ref_mutations:0,
   actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_compile_receipt:null,actual_object:null,
   actual_kernel_receipt:null,actual_axiom_receipt:null,full_kernel_acceptance:false,P196:'UNRESOLVED'};
 put('source_manifest.json',m);
 const req=JSON.parse(O['review_request.json']),oldFields=req.required_review_fields,P=S.plan;
 const fields={...oldFields};
 for(const k of Object.keys(fields))if(Object.prototype.hasOwnProperty.call(P,k))fields[k]=P[k];
 Object.assign(fields,{status:C.required_ops_status,compile_status:C.required_compile_status,decoder_status:C.required_decoder_status,
   source_proof_unchanged:true,decoder_function_name:C.decoder_function,source_Root_API_commit:C.Root_API_commit,
   prior_failed_original_run_id:C.failed_run,prior_failed_original_closed:true,
   original_protected_paths_preserved:51,original_payload_locators_preserved:51,new_current_evidence_paths:16,
   material_source_repair_sha256:I.source_delta.sha256,prior_failure_verification_sha256:I.failure.sha256,
   material_source_changed:true});
 for(const b of JSON.parse(R['metadata/named_dispatch_fields.json']).bindings)fields[b.field]=F[b.path].sha256;
 const topPaths={source_manifest:'source_manifest.json',plan:'plan.json',coordinator:'run_first_compile.py',
   requirements:'requirements.json',dependency_guard:'require_actual_dependencies.py',
   official_wrapper:'official/run_same_object.py',decoder:'owned_decoder/decode_owned_original.js',
   decoder_contract:'owned_decoder/binding_contract.json',exact_derivation:'metadata/exact_program_derivations.json',
   current_metadata_comparisons:'validation/rebuilt_critical_binding_checks.json'};
 for(const [k,p]of Object.entries(topPaths))req[k]=desc(p);
 Object.assign(req,{schema:'p196-concrete21-bool-repair1-current-operations-review-request-v1',
   package:C.prefix,source:{commit:C.source_commit,prefix:C.source_prefix,...S.target},
   source_API:{commit:C.independent_API_commit,...desc('compile_source/independent_source_API_review.json')},
   source_Root_API:{commit:C.Root_API_commit,...desc('reference/current_source_Root_API_adoption.json')},
   required_status:C.required_ops_status,required_compile_status:C.required_compile_status,
   required_decoder_status:C.required_decoder_status,required_review_fields:fields,
   required_review_fields_count:Object.keys(fields).length,
   accepted_donor_operations:{commit:C.donor_commit,review_commit:C.donor_independent_review_commit,
     operations_review:desc('reference/accepted_Concrete21/independent_operations_review.json'),
     decoder_review:desc('reference/accepted_Concrete21/independent_decoder_review.json'),
     Root_adoption_commit:C.donor_Root_adoption_commit,Root_adoption:desc('reference/accepted_Concrete21/root_operations_adoption.json')},
   current_source_unmodified_rule:'source_proof_unchanged means byte-identical to the accepted current 21,143-byte repair. It does not mean identical to the failed 21,139-byte source.',
   prior_failed_scope:S.closed_failure,support_loss:desc('history/unpublished_draft_support_loss.json'),
   review_scope:[
    'Inspect the new material-repair API and closed prior-failure guards against their exact actual JSON schemas.',
    'Adopt all accepted donor source and proof results without replay. Preserve the 51 original destinations and complete locator objects.',
    'Inspect current executable digest/status/source-size/count/sum/maximum/origin gates; exact current counts are 67/60/68/90, checkout39/921388/218799, imports19/20.',
    'Inspect nine exact program derivatives, the unchanged official helper and same-object kernel plus fresh ordered five-endpoint audit path.',
    'Review the new literal decoder derivative with37 roles and the same bounds, whole-UTF8 gate and byte helpers; no evaluation or fixture.',
    'Retain the explicit unavailable unpublished717-comparison support loss. The new32 critical binding checks are separate and must not be presented as recovery of those records.',
    'Verify all97 operations consumer fields and48 decoder fields against the final current manifest and exact source. Future activation and originals remain Root-owned.']});
 put('review_request.json',req);
 const d=JSON.parse(O['owned_decoder/review_request.json']),df={...d.required_review_fields};
 Object.assign(df,{status:C.required_decoder_status,module:C.module,source_sha256:S.target.sha256,source_bytes:S.target.bytes,
   decoder_function:C.decoder_function,decoder_function_name:C.decoder_function,
   decoder_sha256:F['owned_decoder/decode_owned_original.js'].sha256,
   decoder_git_blob:F['owned_decoder/decode_owned_original.js'].git_blob,decoder_bytes:F['owned_decoder/decode_owned_original.js'].bytes,
   producer_sha256:F['print_retained_diagnostics.py'].sha256,producer_git_blob:F['print_retained_diagnostics.py'].git_blob,producer_bytes:F['print_retained_diagnostics.py'].bytes,
   contract_sha256:F['owned_decoder/binding_contract.json'].sha256,contract_bytes:F['owned_decoder/binding_contract.json'].bytes,
   stdout_export_contract_sha256:F['stdout_export_contract.json'].sha256,original_intake_contract_sha256:F['original_intake_contract.json'].sha256,
   plan_sha256:F['plan.json'].sha256,source_manifest_sha256:F['source_manifest.json'].sha256,
   accepted_donor_operations_commit:C.donor_commit,protocol:C.protocol,prior_failed_original_closed:true});
 for(const [k,p] of Object.entries({source_manifest:'source_manifest.json',plan:'plan.json',decoder:'owned_decoder/decode_owned_original.js',
   producer:'print_retained_diagnostics.py',contract:'owned_decoder/binding_contract.json',stdout_contract:'stdout_export_contract.json',
   intake_contract:'original_intake_contract.json',exact_derivation:'metadata/exact_program_derivations.json',
   unchanged_byte_spans:'metadata/current_decoder_helper_binding.json'}))d[k]=desc(p);
 Object.assign(d,{schema:'p196-concrete21-bool-repair1-current-owned-decoder-source-review-request-v1',
   package:C.prefix,required_status:C.required_decoder_status,required_review_fields:df,required_review_fields_count:Object.keys(df).length,
   accepted_parent:{commit:C.donor_commit,decoder_source:H.pinText(O['owned_decoder/decode_owned_original.js']),
     source_review_commit:C.donor_independent_review_commit,
     decoder_review:desc('reference/accepted_Concrete21/independent_decoder_review.json'),
     Root_adoption_commit:C.donor_Root_adoption_commit,Root_adoption:desc('reference/accepted_Concrete21/root_operations_adoption.json')},
   prior_failed_scope:S.closed_failure,support_loss:desc('history/unpublished_draft_support_loss.json'),
   review_scope:[
    'Inspect the exact current literal path/protocol/function derivative from the accepted37-role Concrete21 decoder; no algorithm or bound change.',
    'Use the retained accepted helper identities and exact source derivative. Do not replay accepted helper validators or unavailable old draft comparisons.',
    'Bind all current producer, decoder, contract, plan and manifest identities; every future actual tuple/raw/workspace remains null before Root-owned intake.',
    'Preserve closed failed run52081296329 and its consumed1log/1decoder/0archive allowances. Current first repaired-source scope is distinct and unbound.']});
 put('owned_decoder/review_request.json',d);
 S.manifest=m;S.review_request=req;S.decoder_review_request=d;
 return S;
}
return buildConcrete21Repair1FinalRequest;
