function assemblePersistentPrefixRepair1Controls(state,d,H,incidents) {
 const f=state.files,C=state.config,J=v=>JSON.stringify(v,null,2)+'\n';
 const mapString=x=>state.replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,v])=>[mapString(k),rename(v)]));return x;}
 function add(path,raw){f[path]={raw,pin:H.pinText(raw),existing:false};return f[path].pin;}
 function json(path,v){return add(path,J(v));}
 const named=rename(JSON.parse(d['metadata/named_dispatch_fields.json'].raw));
 for(const row of named.bindings){if(row.path==='source_manifest.json'){row.identity=null;row.binding='RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED';}
  else {if(!f[row.path])throw Error('Missing named current binding '+row.path);row.identity=f[row.path].pin;row.binding='EXACT_CURRENT_SOURCE_BYTES';}}
 named.field_count=named.bindings.length;
 json('metadata/named_dispatch_fields.json',named);
 const dispatch=rename(JSON.parse(d['activation_dispatch_contract.json'].raw));
 dispatch.bindings=named.bindings;dispatch.expected_parent=null;dispatch.independent_review_sha256=null;
 dispatch.required_review_fields_count=Object.keys(JSON.parse(d['review_request.json'].raw).required_review_fields).length;
 dispatch.required_decoder_review_fields_count=Object.keys(JSON.parse(d['owned_decoder/review_request.json'].raw).required_review_fields).length;
 json('activation_dispatch_contract.json',dispatch);
 json('metadata/inert_preparation_custody.json',{
  schema:'p196.persistent_prefix.repair1.inert_source_custody.v1',source_commit:C.source_commit,source:C.source,
  source_API:C.source_API,Root_source_API:C.Root_source_API,
  proposed_stages:{current_source_compiles:1,same_object_kernel_replays:1,fresh_imported_axiom_audits:1,ordered_endpoint_count:5},
  limits:C.limits,closed_prior_attempt:{actual:C.old_actual,counters:C.original_and_decoder_closed,failure_record:C.failure_record},
  future_actual:C.actual,subject_calls:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,
  archive_calls:0,constructor_calls:0,physical_calls:0,ref_calls:0,old_accepted_checks_replayed:0,
  source_only:true,execution_authorized:false,activation_owner:'Root',P196:'UNRESOLVED'
 });
 json('history/current_construction_incidents.json',incidents);
 json('metadata/unchanged_bootstrap_aliases.json',{
  schema:'p196.persistent_prefix.repair1.bootstrap_alias_custody.v1',
  aliases:['download_bootstrap_artifacts.py','restore_runtime_portable.py'].map(path=>({top_level:{path,...f[path].pin},helper:{path:'helpers/'+path,...f['helpers/'+path].pin},donor:d[path].pin})),
  helpers_evaluated:false
 });
 add('README.md','# PersistentPrefixRegister0001 — elaboration repair1 inert operations\n\n'+
  'The exact 7,545-byte source changes two rejected elaboration sites. All declarations, definitions, imports and five ordered public endpoints remain as accepted by the current source/API review. The old failed original and decoder are permanently closed at 1/1/0.\n\n'+
  'This packet proposes one first compilation of the materially repaired source, one kernel replay of the same produced object, and one separate fresh imported five-endpoint axiom audit. Limits are 120/120/60 seconds, 8 GiB, one thread, 262144 KiB stack and fatal warnings. No program, proof, decoder, producer, physical checker or constructor was evaluated during preparation.\n\n'+
  'The thirteen accepted source/object pairs remain exact. Restoration has 35 paths and 35 locators. The compiler protection map adds only the current target source for 36 entries; official verification adds the same-object and current-receipt bindings for 58 entries. The checkout contains 20 exact Git payloads totalling '+C.checkout.bytes+' bytes, maximum '+C.checkout.maximum+' bytes. Artifact-member and runtime-manifest locators remain unchanged.\n\n'+
  'The current dependency guard consumes the direct two-site independent repair review and the actual nested Root adoption schema. It no longer consumes the historical aggregate generic_donor selector. Both exact old records remain in history. The workflow sparse checkout and coordinator agree on all eight files in the current elaboration_repair_0001/source_preparation directory. Both top-level bootstrap helper aliases and helpers/ copies are retained.\n\n'+
  'The generic theorem preserves the supplied DFA language and conditionally lifts the same Closed, Safe and original seed acceptance premises. No invariant existence, concrete numeric correspondence or P196 resolution is asserted. Dependent AdaptiveThirdPrefixRegister0001 and later refinements are outside this packet.\n\n'+
  'The unchanged 37-role format has a stage-specific protocol, function, branch, package and staging binding. All future actual source/run/job/object/receipts remain null. Whole original bytes must be durably saved and hashed before at most two bounded metadata headers; Root owns the separately reviewed one-use decoder, activation and every original request.\n');
 state.files=f;state.named_bindings=named.bindings;return state;
}