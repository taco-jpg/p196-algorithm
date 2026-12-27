function assembleRollingGeneric16Controls(state,i,H,history) {
 const f=state.files,C=state.config,J=v=>JSON.stringify(v,null,2)+'\n';
 const mapString=x=>state.replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,v])=>[mapString(k),rename(v)]));return x;}
 function add(path,raw){f[path]={raw,pin:H.pinText(raw),existing:false};return f[path].pin;}
 function json(path,o){return add(path,J(o));}
 for(const name of ['operations_review','Root_source_adoption','decoder_review','actual_FULL_peer']){
   const path='reference/accepted_DepthThree_'+name+'.json';f[path]={...i[path],existing:true};
 }
 const named=rename(JSON.parse(i['metadata/named_dispatch_fields.json'].raw));
 for(const row of named.bindings){
   if(row.path==='source_manifest.json'){row.identity=null;row.binding='RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED';}
   else {if(!f[row.path])throw Error('Missing named source binding '+row.path);row.identity=f[row.path].pin;row.binding='EXACT_CURRENT_SOURCE_BYTES';}
 }
 named.field_count=named.bindings.length;
 json('metadata/named_dispatch_fields.json',named);
 const dispatch=rename(JSON.parse(i['activation_dispatch_contract.json'].raw));
 dispatch.bindings=named.bindings;dispatch.expected_parent=null;dispatch.independent_review_sha256=null;
 dispatch.required_review_fields_count=99;dispatch.required_decoder_review_fields_count=49;
 json('activation_dispatch_contract.json',dispatch);
 json('metadata/source_only_custody.json',{
   schema:'p196.rolling_memory.inert_source_custody.v1',source_commit:C.source_commit,source:C.source,
   source_API_commit:C.peer_commit,Root_source_API_commit:C.Root_commit,
   stages:{planned_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,ordered_endpoint_count:5},
   actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_receipts:null,
   subject_calls:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,constructor_calls:0,search_calls:0,
   original_calls:0,archive_calls:0,ref_calls:0,old_accepted_checks_replayed:0,
   source_only:true,execution_authorized:false,Root_owns_activation_and_original_intake:true,
   numeric_candidate_compilation_authorized:false,structural32_import_pending_generic16_FULL:true
 });
 json('history/current_metadata_incidents.json',history);
 add('README.md','# RollingPairResidueMemory0001 — inert first compile preparation\n\n'+
 'The exact 6528-byte generic structural source remains unchanged. This packet proposes one first target compilation, one kernel replay of the same produced object, and one separate fresh imported audit of five ordered endpoints. Each stage is bounded at 60 seconds, 8 GiB, one thread and a 262144 KiB stack; warnings are fatal.\n\n'+
 'The exact Core closure contains 13 accepted source/object pairs. Restoration has 35 paths and 35 payloads; compile and official protection maps contain 36 and 58 paths. The checkout contains 20 exact Git payloads totalling '+C.checkout.bytes+' bytes. Artifact-member and runtime-manifest locators remain unchanged.\n\n'+
 'The generic theorem preserves the full language for arbitrary Nat pair labels and optional centers. Closed M, Safe M and original seed acceptance remain explicit hypotheses for invariant lifting. Copied finals do not repair a non-Closed candidate language. The inherited numeric-to-typed correspondence remains pending.\n\n'+
 'Numeric candidate and constructor source bodies are retained only as canonical parent custody; no numeric constructor, search, trajectory or physical checker is invoked. Structural32 compilation remains blocked until generic16 has a genuine accepted object and FULL receipt.\n\n'+
 'Workflow sparse checkout contains this package and the exact 20-file source_preparation directory. Both top-level bootstrap helper aliases and helpers/ copies are present. The current 37-role producer and decoder preserve accepted byte helpers and fixed bounds. Every future actual identity, object and receipt remains null. Root owns independent review, reservation, activation, original intake and decoder evaluation.\n');
 state.files=f;state.named_bindings=named.bindings;return state;
}