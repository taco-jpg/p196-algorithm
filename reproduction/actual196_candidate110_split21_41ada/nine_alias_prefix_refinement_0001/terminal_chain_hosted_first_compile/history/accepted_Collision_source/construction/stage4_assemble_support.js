function assembleRollingCollisionControls(state,i,H,history,checkpoint) {
 const f=state.files,C=state.config,J=v=>JSON.stringify(v,null,2)+'\n';
 const mapString=x=>state.replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 function rename(x){if(typeof x==='string')return mapString(x);if(Array.isArray(x))return x.map(rename);if(x&&typeof x==='object')return Object.fromEntries(Object.entries(x).map(([k,v])=>[mapString(k),rename(v)]));return x;}
 function add(path,raw){f[path]={raw,pin:H.pinText(raw),existing:false};return f[path].pin;}
 function json(path,o){return add(path,J(o));}
 const named=rename(JSON.parse(i['metadata/named_dispatch_fields.json'].raw));
 for(const row of named.bindings){if(row.path==='source_manifest.json'){row.identity=null;row.binding='RUNTIME_HASH_OF_CURRENT_MANIFEST_SELF_HASH_EXCLUDED';}
   else {if(!f[row.path])throw Error('Missing named source binding '+row.path);row.identity=f[row.path].pin;row.binding='EXACT_CURRENT_SOURCE_BYTES';}}
 named.field_count=named.bindings.length;
 json('metadata/named_dispatch_fields.json',named);
 const dispatch=rename(JSON.parse(i['activation_dispatch_contract.json'].raw));
 dispatch.bindings=named.bindings;dispatch.expected_parent=null;dispatch.independent_review_sha256=null;
 dispatch.required_review_fields_count=99;dispatch.required_decoder_review_fields_count=49;
 json('activation_dispatch_contract.json',dispatch);
 json('metadata/source_only_custody.json',{schema:'p196.rolling_collision.inert_source_custody.v1',source_commit:C.source_commit,source:C.source,
   source_API_commit:C.peer_commit,Root_source_API_commit:C.Root_commit,stages:{planned_target_compiles:1,planned_same_object_kernel_replays:1,planned_fresh_imported_axiom_audits:1,ordered_endpoint_count:7},
   actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_receipts:null,
   subject_calls:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,archive_calls:0,ref_calls:0,
   old_accepted_checks_replayed:0,source_only:true,execution_authorized:false,Root_owns_activation_and_original_intake:true});
 json('history/current_metadata_incidents.json',history);
 json('history/data_checkpoint_readback.json',checkpoint);
 add('README.md','# RollingPairResidueCollision0001 — inert first compile preparation\n\n'+
 'The exact 4232-byte accepted source is unchanged. This packet proposes one first target compilation, one kernel replay of that same produced object, and one separate fresh imported audit of all seven printed endpoints. Each stage is bounded at 60 seconds, 8 GiB, one Lean thread and a 262144 KiB stack; warnings are fatal.\n\n'+
 'The exact Core closure has 13 accepted source/object pairs. Restoration contains 35 paths and 35 distinct payloads; compile and official protection maps contain 36 and 58 paths respectively. The checkout carries 20 exact Git payloads totalling '+C.checkout.bytes+' bytes. Existing artifact-member and runtime-manifest locators remain unchanged; no objects are synthesized.\n\n'+
 'The six-row negative checkBadChain is a new uncompiled obligation. Positive anchor acceptance and the ten-row checkForwardChain remain explicit hypotheses. There is no claim of original-196 reachability, invariant existence, exhaustive novelty, or a P196 solution.\n\n'+
 'Independent source/API and Root adoption are genuine, distinct records. The earlier independent record retains its then-pending Root-adoption field as historical source evidence; the current Root record is separately bound. The corrected DepthThree donor, prior source/data histories, and exact reversible program changes are preserved. No accepted validator or proof is replayed.\n\n'+
 'Workflow sparse checkout contains this package and the exact seven-file single_alias_negative_chain_source_0001 directory. Both top-level bootstrap helpers and helpers/ aliases are present. The 37-role producer and decoder preserve fixed limits and byte helpers. All current execution tuples, objects and receipts remain null. Independent operations/decoder source acceptance and Root reservation are required before any activation. Root alone owns any future original intake and decoder evaluation.\n');
 state.files=f;state.named_bindings=named.bindings;return state;
}