function buildConcrete21Repair1ReviewMetadata(C,O,I,S,H) {
  const R=S.raw,F=S.files,pin=s=>H.pinText(s),json=v=>JSON.stringify(v,null,2)+'\n';
  const desc=p=>({path:p,bytes:F[p].bytes,sha256:F[p].sha256,git_blob:F[p].git_blob});
  function put(p,v){const raw=typeof v==='string'?v:json(v);R[p]=raw;F[p]={path:p,mode:'100644',...pin(raw)};}
  const named=JSON.parse(O['metadata/named_dispatch_fields.json']);
  named.bindings=named.bindings.map(row=>({...row,identity:row.path==='source_manifest.json'?null:pin(R[row.path])}));
  named.source={path:'run_first_compile.py',...pin(R['run_first_compile.py'])};
  put('metadata/named_dispatch_fields.json',named);
  const dispatch=JSON.parse(O['activation_dispatch_contract.json']);
  Object.assign(dispatch,{expected_dispatch_schema:S.plan.dispatch_schema,package:C.prefix,branch:C.branch,
    workflow_path:C.workflow,bindings:named.bindings,required_review_fields_count:97,
    required_decoder_review_fields_count:48});
  put('activation_dispatch_contract.json',dispatch);
  put('metadata/current_decoder_helper_binding.json',{
    schema:'p196-concrete21-repair1-decoder-helper-derivation-binding-v1',
    status:'ACCEPTED_HELPER_IDENTITIES_PRESERVED_BY_LITERAL_DERIVATIVE',
    accepted_parent_commit:C.donor_commit,accepted_parent_source:pin(O['owned_decoder/decode_owned_original.js']),
    current_source:pin(R['owned_decoder/decode_owned_original.js']),
    accepted_helper_record:desc('history/accepted_parent_packet/validation/current_decoder_spans.json'),
    accepted_helper_identities:JSON.parse(O['validation/current_decoder_spans.json']).checks.map(x=>({name:x.name,...x.current})),
    current_exact_derivation:desc('metadata/exact_program_derivations.json'),
    current_decoder_operations:S.program_derivations.find(x=>x.path==='owned_decoder/decode_owned_original.js').operations,
    accepted_helper_validator_replays:0,lost_draft_comparisons_replayed:0,decoder_invocations:0,fixtures:0,
    scope:'The only current source edits are the published literal path, protocol and function-name operations. Full accepted source and current derivative are both retained for independent inspection.'});
  put('source_only_boundary.json',{
    schema:'p196-concrete21-bool-projection-repair1-source-only-boundary-v1',
    status:'CURRENT_SOURCE_PENDING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW',
    source:S.target,source_commit:C.source_commit,source_API_commit:C.independent_API_commit,
    source_Root_API_commit:C.Root_API_commit,donor_operations_commit:C.donor_commit,
    accepted_dependencies:19,total_closure:20,endpoint_count:5,
    original_protected_paths:51,original_payload_locators:51,new_current_evidence_paths:16,
    current_protected_paths:S.counts.protected_paths,current_payload_locators:S.counts.distinct_payloads,
    prospective_compile_protections:S.counts.compile_protections,prospective_official_protections:S.counts.official_protections,
    checkout_payloads:S.counts.checkout_payloads,checkout_bytes:S.counts.checkout_bytes,
    checkout_maximum_bytes:S.counts.checkout_maximum,checkout_tree:S.index.git_tree,
    prior_failed_scope:S.closed_failure,current_source_materially_changed:true,
    current_source_unmodified_by_operations:true,accepted_dependencies_recompiled:0,
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,
    actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,
    compiler_calls:0,kernel_calls:0,decoder_calls:0,producer_calls:0,original_requests:0,archive_reads:0,
    ref_mutations:0,execution_authorized:false,full_kernel_acceptance:false,P196:'UNRESOLVED',
    unpublished_old_draft_supports_available:false,old_reported_717_comparisons_replayed:0});
  put('README.md',
    '# Concrete21 Bool-projection repair1: inert compile and verification source\n\n'+
    'This packet preserves the exact reviewed 21,143-byte Lean source. It prepares one changed-source compile, one kernel check of that same produced object, and one fresh five-endpoint imported axiom audit. It does not execute any stage or authorize activation.\n\n'+
    'The accepted donor operations are '+C.donor_commit+'. All 51 original restoration destinations and their 51 payload locator records remain intact. Sixteen current source/API/failure evidence paths are added. The exact current totals are 67 restoration paths, 60 distinct payloads, 68 prospective compiler protections and 90 prospective official protections. The immutable checkout has 39 payloads totalling 921,388 bytes, with a 218,799-byte maximum. All 19 accepted imports and the target closure of 20 remain unchanged.\n\n'+
    'The failed original '+C.failed_run+' / '+C.failed_job+' is permanently closed with one original log request and one decoder invocation. It produced no accepted object. Its source, original receipt, compiler log, Root failure verification and exact one-identifier material repair are retained. Current original, decoder and execution identities remain null/zero.\n\n'+
    'The old unpublished repair1 draft lost its 717 reported comparison supports during a V8 reset. Those bodies were not recovered or recreated, and their comparisons were not replayed. The loss record and exact input checkpoint are retained. The present data and program construction is a fresh inert publication, with explicit forward/inverse source derivatives and current binding records for independent review. The first metadata-builder submission had a delimiter syntax error before execution; its correction is retained. One small source-history commit-path readback returned an unspecified provider error; its exact blob plus the complete commit tree subsequently matched, without an original request.\n\n'+
    'The accepted mathematical claims remain finite safety/sample/physical-edge checks, original-196 seed acceptance, and a concrete failure of Closed. This is not a global invariant, a state-count upper bound, actual encoder trace authentication, or a solution of P196. Root exclusively owns future activation and original intake.\n');
  return S;
}
return buildConcrete21Repair1ReviewMetadata;
