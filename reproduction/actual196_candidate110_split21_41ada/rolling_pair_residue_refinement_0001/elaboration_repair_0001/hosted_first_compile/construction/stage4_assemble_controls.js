function assembleGeneric16Repair1Controls(state,d,H,checkpoint){
  const f=state.files,C=state.config,J=x=>JSON.stringify(x,null,2)+'\n',v=p=>d[p].value||JSON.parse(d[p].raw);
  const mapString=x=>state.replacements.reduce((z,[a,b])=>z.split(a).join(b),x);
  function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,val])=>[mapString(k),rename(val)]));return x;}
  const add=(p,raw)=>(f[p]={raw,pin:H.pinText(raw),existing:false}).pin,json=(p,x)=>add(p,J(x));
  const named=rename(v('metadata/named_dispatch_fields.json'));
  for(const row of named.bindings){if(row.path==='source_manifest.json'){row.identity=null;row.binding='RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED';}else{if(!f[row.path])throw Error('Missing named dispatch path '+row.path);row.identity=f[row.path].pin;row.binding='EXACT_CURRENT_SOURCE_BYTES';}}
  named.field_count=named.bindings.length;json('metadata/named_dispatch_fields.json',named);
  const dispatch=rename(v('activation_dispatch_contract.json'));dispatch.bindings=named.bindings;dispatch.expected_parent=null;dispatch.independent_review_sha256=null;dispatch.required_review_fields_count=99;dispatch.required_decoder_review_fields_count=49;json('activation_dispatch_contract.json',dispatch);
  json('metadata/source_only_custody.json',{
    schema:'p196.generic16.repair1.inert_source_custody.v1',source_commit:C.source_commit,source:C.source,source_API_commit:C.peer_commit,Root_source_API_commit:C.Root_commit,
    stages:{planned_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,ordered_endpoint_count:5},
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_receipts:null,
    current_source_compiler_calls:0,subject_calls:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,constructor_calls:0,search_calls:0,original_calls:0,archive_calls:0,ref_calls:0,old_accepted_checks_replayed:0,
    prior_failed_scope:C.prior_failed_scope,prior_original_scope_closed:true,prior_original_requests:1,prior_decoder_invocations:1,prior_archive_requests:0,
    source_only:true,execution_authorized:false,Root_owns_activation_and_original_intake:true,numeric_candidate_compilation_authorized:false,structural32_import_pending_generic16_FULL:true
  });
  json('history/construction_incidents.json',{schema:'p196.generic16.repair1.construction_history.v1',checkpoint,prior_successful_source_and_operations_checks_adopted_without_replay:{prior_source:1507,current_source_peer:137,current_source_Root:33,prior_operations:1696},current_failed_source_and_original_retained:true,current_metadata_findings:[],unknown_external_mutations:[],subject_calls:0});
  add('README.md','# RollingPairResidueMemory0001 — inert single-site repair1 operations\n\n'+
  'This packet binds the reviewed 6,568-byte source from 7f63330a and its genuine peer and Root API records. The only mathematical repair replaces the failed local rfl in acceptance_iff with explicit zero-division normalization. The earlier 6,528-byte source failed and produced no object. Its original and decoder scopes remain permanently closed.\n\n'+
  'A fresh branch and fresh package/runtime/staging namespace propose one compilation of the changed source, one kernel check of exactly that produced object, and one separate imported audit of the same five ordered endpoints. The three steps retain 60/60/60-second limits, 8 GiB, one thread, stack 262144 KiB and fatal warnings. All current actual identifiers, object and receipts are null. Only Root may review, reserve, activate and acquire the new original.\n\n'+
  'The 13 accepted import source/object pairs are unchanged, giving closure 14. Restoration uses 35 exact paths and 35 payload locators; compile and official protection sets contain 36 and 58 paths. Twenty checkout blobs total '+C.checkout.bytes+' bytes, with maximum '+C.checkout.maximum+' bytes. Both top-level and helpers/ bootstrap aliases are present. Sparse checkout and artifact preservation cover the exact eleven-file current source directory.\n\n'+
  'The producer/decoder retain 37 fixed roles, 4 MiB per file, 16 MiB total decoded payload, 3072-byte chunks and a 64 MiB whole-log UTF8 preparse limit. No producer or decoder is invoked by this preparation.\n\n'+
  'For arbitrary DFA M and Nat pair labels, the generic theorem preserves runs and language while tracking the 16-state rolling residue register. Closed M, Safe M and original seed acceptance remain explicit invariant-lifting premises. Copied finals do not repair a non-Closed language. Numeric-to-typed DFA correspondence remains pending; no witness existence or P196 resolution is claimed.\n');
  state.files=f;state.named_bindings=named.bindings;return state;
}