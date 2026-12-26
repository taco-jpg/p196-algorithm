import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

// Invoke only three retained pure JSON/source metadata builders for their first actual binding.
// No Python, freezer, wrapper, decoder, proof, runtime, fixture, or old validator is invoked.
const R='/workspace/scratch/41adaf5a294f/cache_checkout_total2_official_preparation',P=R+'/packet';
const raw=p=>fs.readFileSync(P+'/'+p,'utf8'),read=p=>JSON.parse(raw(p));
const pin=x=>{const b=Buffer.isBuffer(x)?x:Buffer.from(x);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const write=(p,x)=>{const s=Buffer.isBuffer(x)?x:typeof x==='string'?x:JSON.stringify(x,null,2)+'\n';fs.mkdirSync(path.dirname(P+'/'+p),{recursive:true});fs.writeFileSync(P+'/'+p,s);return pin(s)};
const C=read('metadata/actual_configuration.json'),prospective=read('metadata/prospective_configuration.json');
const checks=[],derivatives=[],values={};
const eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,observed:a,expected:b});if(!pass)throw Error(id)};
process.on('uncaughtException',e=>{write('validation/final_source_render_failure.json',{checks,derivatives,error:String(e),subject_calls:0});console.error(e);process.exitCode=1});
if(fs.existsSync(P+'/metadata/final_source_render_complete.json'))throw Error('Final source rendering already completed; do not replay');
const files=[];
const walk=(d,p='')=>{for(const x of fs.readdirSync(d,{withFileTypes:true})){const q=p?p+'/'+x.name:x.name;if(x.isDirectory())walk(d+'/'+x.name,q);else if(x.isFile())files.push(q);else throw Error('Nonregular preparation source');}};
walk(P);
const F={},A={},known={};
const remember=(p,b,extra={})=>{const d={...pin(b),...extra};A[p]=d;known[d.sha256]??={...d,packet_path:p};if(!p.endsWith('.olean'))F[p]=Buffer.isBuffer(b)?b.toString('utf8'):b;return d};
for(const p of files)remember(p,fs.readFileSync(P+'/'+p));
for(const row of read('metadata/original_source_aliases_0001.json').files){A[row.path]={...row};known[row.sha256]??={...row,packet_path:row.path};}
for(const row of read('metadata/final_original_raw_aliases.json').files){A[row.packet_path]={...A[row.packet_path],...row};known[row.sha256]??={...row,packet_path:row.packet_path};}
const save=(p,x)=>{const s=typeof x==='string'?x:JSON.stringify(x,null,2)+'\n';write(p,s);return remember(p,s)};
const sourceText={};
for(const p of ['source_scope.py.inc.template','run_first_replay.py.template','freeze_actual_plan.py.template','restore_inputs.py.template','run_first_official.py.template']){
 sourceText[p]=raw(p);write('history/final_actual_binding_0001/templates/'+p,sourceText[p]);
}
Object.assign(values,{
 '__CACHE_OBJECT_SHA256__':C.object_sha256,'__CACHE_OBJECT_BYTES__':C.object_bytes,
 '__CACHE_COMPILE_RECEIPT_SHA256__':C.receipt_sha256,
 '__CACHE_COMPILED_REPORT_SHA256__':A['original_compile_evidence/compiled_only_report.json'].sha256,
 '__CACHE_COMPILE_SOURCE_COMMIT__':C.original_source,'__CACHE_COMPILE_RUN_ID__':C.original_run,
 '__CACHE_COMPILE_JOB_ID__':C.original_job,'__CACHE_COMPILE_ATTEMPT__':1,
 '__CACHE_COMPILE_CUSTODY_COMMIT__':C.custody_commit,
 '__CACHE_ORIGINAL_READY_SHA256__':C.ready_sha256,'__CACHE_ORIGINAL_READY_BYTES__':C.ready_bytes
});
const render=(input,output)=>{
 let s=sourceText[input],edits=[];
 for(const [token,value] of Object.entries(values)){
  const count=s.split(token).length-1;if(!count)continue;
  const to=String(value),before=pin(s),positions=[];
  for(let i=s.indexOf(token);i>=0;i=s.indexOf(token,i+token.length))positions.push(i);
  s=s.split(token).join(to);edits.push({from:token,to,count,positions_before:positions,before,after:pin(s)});
 }
 eq('all_named_slots_bound.'+output,/__CACHE_[A-Z0-9_]+__/.test(s),false);
 let inv=s;for(const e of [...edits].reverse())for(let i=e.positions_before.length-1;i>=0;i--){const at=e.positions_before[i]+i*(e.to.length-e.from.length);if(inv.slice(at,at+e.to.length)!==e.to)throw Error('Exact binding inverse '+output);inv=inv.slice(0,at)+e.from+inv.slice(at+e.to.length);}
 eq('binding_inverse.'+output,inv===sourceText[input],true);
 const descriptor=save(output,s),r={schema:'p196-cache-final-actual-slot-binding-v1',input_path:'history/final_actual_binding_0001/templates/'+input,input:pin(sourceText[input]),output_path:output,output:descriptor,operations:edits.length,substitutions:edits.reduce((n,e)=>n+e.count,0),edits,source_only:true,subject_invocations:0};
 derivatives.push(r);save('derivations/final_binding/'+output.replaceAll('/','__')+'.json',r);return descriptor;
};
const scope=render('source_scope.py.inc.template','source_scope.py.inc');
const template=render('run_first_replay.py.template','run_first_replay.py.template');
eq('bound_scope_occurs_once_in_wrapper',F['run_first_replay.py.template'].split(F['source_scope.py.inc']).length-1,1);
const metadataBuilder=(p,name)=>Function(raw(p)+'\nreturn '+name+';')();
const frozenBuilder=metadataBuilder('metadata/build_frozen_inputs.js.template','buildCacheTraceCheckoutTotal2FrozenInputs');
const frozen=frozenBuilder(F,C,A);
const add=(rel,p,origin)=>{const d={path:rel,sha256:A[p].sha256,bytes:A[p].bytes};if(frozen.map[rel])eq('additional_alias_conflict.'+rel,frozen.map[rel],d);frozen.map[rel]=d;(frozen.provenance[rel]??=[]).push(origin)};
add(C.d+'/actual_strict_compiled_only_peer.json','history/actual_strict_compiled_only_peer.json','genuine_independent_strict_peer');
add(C.d+'/actual_strict_root_adoption.json','history/actual_strict_root_adoption.json','genuine_Root_strict_adoption');
for(const p of files.filter(x=>x.startsWith('history/compiler_invocation_history_0001/')||x.startsWith('history/actual_primary/'))){add(C.d+'/official_evidence/'+p,p,'exact_retained_compiler_history_or_primary_record');}
for(const name of ['download_bootstrap_artifacts.py','restore_runtime_portable.py'])add(C.d+'/'+name,name,'explicit_top_level_bootstrap_alias');
frozen.inventory.files=Object.values(frozen.map).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
save('frozen_inputs.json',frozen.inventory);
save('metadata/final_frozen_input_provenance.json',{schema:'p196-cache-final-frozen-input-provenance-v1',original90_preserved:true,actual91_compile_map_preserved:true,paths:frozen.provenance,metadata_builder_invocations:1,subject_calls:0});
Object.assign(values,{
 '__CACHE_BOUND_SOURCE_SCOPE_SHA256__':scope.sha256,'__CACHE_BOUND_WRAPPER_TEMPLATE_SHA256__':template.sha256,
 '__CACHE_FINAL_FROZEN_INPUTS_SHA256__':A['frozen_inputs.json'].sha256,
 '__CACHE_FINAL_PLAN_SEED_SHA256__':A['plan_seed.json'].sha256,
 '__CACHE_FINAL_STRICT_BINDING_SHA256__':A['actual_compile_acceptance.json'].sha256,
 '__CACHE_FINAL_FROZEN_INPUT_COUNT__':frozen.inventory.files.length
});
const freezer=render('freeze_actual_plan.py.template','freeze_actual_plan.py');
const project=metadataBuilder('metadata/project_expected_plan.js.template','projectCacheTraceCheckoutTotal2ExpectedOfficial');
const projected=project(F,C,frozen,pin);
save('expected_official_plan.json',projected.planRaw);save('expected_wrapper.py',projected.wrapper);
const map=Object.fromEntries(Object.entries(projected.files).map(([p,d])=>[p,{path:p,...d}]));
const restoreBuilder=metadataBuilder('metadata/build_restoration.js.template','buildCacheTraceCheckoutTotal2RestorationMetadata');
const restoration=restoreBuilder(F,C,known,map,pin);
save('requirements.json',restoration.requirements);
const entries=restoration.entries;
const treeBody=Buffer.concat(entries.map(row=>Buffer.concat([Buffer.from('100644 '+row.sha256+'\0'),Buffer.from(row.git_blob,'hex')])));
const tree=crypto.createHash('sha1').update(Buffer.concat([Buffer.from('tree '+treeBody.length+'\0'),treeBody])).digest('hex');
const total=entries.reduce((n,x)=>n+x.bytes,0),maximum=Math.max(...entries.map(x=>x.bytes));
const index={schema:'p196-native-acceptance-cache-trace-checkout-total2-official-checkout-payload-index-v1',repository:'taco-jpg/p196-algorithm',relative_directory:'checkout_payloads',origin_requirements:{commit:C.source_commit,path:prospective.compile_operations_prefix+'/requirements.json',...A['original_hosted_compile_source/requirements.json']},git_tree:tree,entry_count:entries.length,total_payload_bytes:total,maximum_payload_bytes:maximum,entries,actual_restoration_calls:0,actual_network_payload_reads:0};
save('checkout_payload_index.json',index);
Object.assign(values,{
 '__CACHE_FINAL_REQUIREMENTS_SHA256__':A['requirements.json'].sha256,
 '__CACHE_FINAL_CHECKOUT_INDEX_SHA256__':A['checkout_payload_index.json'].sha256,
 '__CACHE_FINAL_CHECKOUT_INDEX_BYTES__':A['checkout_payload_index.json'].bytes,
 '__CACHE_FINAL_CHECKOUT_TREE__':tree,'__CACHE_FINAL_CHECKOUT_COUNT__':entries.length,
 '__CACHE_FINAL_CHECKOUT_TOTAL_BYTES__':total,'__CACHE_FINAL_CHECKOUT_MAXIMUM_BYTES__':maximum,
 '__CACHE_FINAL_RESTORATION_PATHS__':restoration.requirements.destinations.length,
 '__CACHE_FINAL_DISTINCT_PAYLOADS__':Object.keys(restoration.requirements.contents).length
});
const restorer=render('restore_inputs.py.template','restore_inputs.py');
const hosted=read('hosted_plan.prospective.json');
Object.assign(hosted,{status:C.status,
 object_sha256:C.object_sha256,object_bytes:C.object_bytes,compile_receipt_sha256:C.receipt_sha256,
 compiled_report_sha256:A['original_compile_evidence/compiled_only_report.json'].sha256,
 official_plan_sha256:projected.planPin.sha256,wrapper_sha256:projected.wrapperPin.sha256,
 freezer_sha256:freezer.sha256,requirements_sha256:A['requirements.json'].sha256,restorer_sha256:restorer.sha256,
 frozen_input_inventory_sha256:A['frozen_inputs.json'].sha256,protected_paths:restoration.requirements.destinations.length,
 official_plan_files:Object.keys(projected.files).length,actual_official_expected_protection_entries:Object.keys(projected.files).length+68,
 distinct_payloads:Object.keys(restoration.requirements.contents).length,checkout_payload_index_sha256:A['checkout_payload_index.json'].sha256,
 checkout_payload_tree:tree,checkout_payload_count:entries.length,checkout_payload_total_bytes:total,checkout_payload_maximum_bytes:maximum,
 actual_strict_acceptance_bound:true,original_runtime_ready:{path:C.d+'/hosted_runtime/NATIVE_RUNTIME_READY.json',sha256:C.ready_sha256,bytes:C.ready_bytes},
 original_compile_source:C.original_source,original_compile_run:C.original_run,original_compile_job:C.original_job,original_compile_attempt:1,
 original_compile_artifact:null,original_compile_artifact_note:C.original_artifact_metadata_status,
 original_compile_custody_commit:C.custody_commit,original_compile_custody_manifest_sha256:A['original_compile_evidence/published_raw_files_manifest.json'].sha256,
 root_actual_strict_adoption_commit:C.root_adoption.commit,root_actual_strict_adoption_sha256:C.root_adoption.sha256,
 independent_actual_strict_review_commit:C.strict_peer.commit,independent_actual_strict_review_sha256:C.strict_peer.sha256,
 original_closed_log_decoder_primary:[1,1,1],original_artifact_reads:0,
 current_source_compiler_invocations:1,prior_original_compiler_calls:1,global_target_compiler_invocations:2,
 compiler_history:C.compiler_history,original_catalogue_failure_preserved:true,
 independent_current_final_operations_review:null,diagnostic_decoder_peer_commit:null,
 diagnostic_decoder_source_review_pending:true,actual_official_decoder_binding:null,current_actual_source_run_job:null,
 actual_official_receipt:null,actual_official_object_acceptance:null});
save('plan.json',hosted);
values.__CACHE_FINAL_HOSTED_PLAN_SHA256__=A['plan.json'].sha256;
const coordinator=render('run_first_official.py.template','run_first_official.py');
const requirements=restoration.requirements;
const payloadPlan=entries.map(x=>({path:'checkout_payloads/'+x.sha256,...x,existing_local_source:known[x.sha256]?.packet_path??null,git_blob_publication_required_if_not_previously_proven:true}));
save('metadata/checkout_publication_plan.json',{schema:'p196-cache-official-checkout-publication-plan-v1',git_tree:tree,identity_computed_locally_not_yet_remote_verified:true,entry_count:entries.length,total_payload_bytes:total,maximum_payload_bytes:maximum,entries:payloadPlan});
const imports=read('original_hosted_compile_source/compile_source/harness/import_inventory.json');
const protectedMap=Object.fromEntries(Object.entries(projected.files).map(([p,d])=>[p,d.sha256]));
for(const row of imports.modules){for(const kind of ['source','object'])protectedMap[C.root+'/'+row[kind]]=row[kind+'_sha256'];}
save('metadata/expected_full_protection_map.json',{schema:'p196-cache-official-expected-full-protection-map-v1',relative_plan_paths:Object.keys(projected.files).length,absolute_import_aliases:68,expected_key_count:Object.keys(protectedMap).length,protected_files:protectedMap,source_metadata_projection_only:true,actual_proof_observed:false});
const contract=read('decoder/decoder_contract.json');write('history/final_actual_binding_0001/decoder_contract.prospective.json',raw('decoder/decoder_contract.json'));
Object.assign(contract,{status:'NEW_DECODER_SOURCE_ONLY_GENUINE_STRICT_BOUND_OFFICIAL_ACTUAL_PENDING',source_prefix:prospective.future_hosted_prefix,
 original_compiled_evidence:{source_commit:C.original_source,run_id:C.original_run,job_id:C.original_job,attempt:1,source_sha256:C.source_sha256,source_bytes:C.source_bytes,object_sha256:C.object_sha256,object_bytes:C.object_bytes,receipt_sha256:C.receipt_sha256,custody_commit:C.custody_commit},
 genuine_strict_acceptance_bound:true,current_actual_compile_source_run_job:{source_commit:C.original_source,run_id:C.original_run,job_id:C.original_job,attempt:1},
 original_compile_intake_counters:{original_log:1,decoder:1,primary:1,artifact:0,closed:true},
 strict_peer:C.strict_peer,Root_strict_adoption:C.root_adoption,current_operations_plan: A['plan.json'],
 current_final_operations_commit:null,current_final_operations_commit_resolution:'The immutable commit containing this exact plan and decoder; supplied in final publication receipt, never inferred from a local Git hash.',
 independent_decoder_review:null,actual_official_source_commit:null,actual_official_run_id:null,actual_official_job_id:null,actual_official_attempt:null,actual_official_log_sha256:null,actual_official_log_bytes:null,actual_decoder_binding:null,
 capture_or_proof_result_inferred:false,whole_runtime_catalogue_failure_preserved:true});
save('decoder/decoder_contract.json',contract);
save('stdout_export_contract.json',{...contract,schema:'p196-native-acceptance-cache-trace-checkout-total2-owned-first-official-export-contract-v1',decoder_contract:A['decoder/decoder_contract.json']});
const decoderRequest=read('decoder/review_request.json');write('history/final_actual_binding_0001/decoder_request.prospective.json',raw('decoder/review_request.json'));
decoderRequest.source_prefix=prospective.future_hosted_prefix;decoderRequest.contract=A['decoder/decoder_contract.json'];decoderRequest.actual_compile_binding_pending=false;
decoderRequest.required_review_fields.decoder_contract_sha256=A['decoder/decoder_contract.json'].sha256;
decoderRequest.required_review_fields.genuine_original_strict_binding=true;
decoderRequest.required_review_fields.original_compile_source=C.original_source;
decoderRequest.required_review_fields.original_compile_run=C.original_run;
decoderRequest.required_review_fields.original_compile_job=C.original_job;
decoderRequest.required_review_fields.original_compile_attempt=1;
decoderRequest.required_review_fields.original_compile_intake_closed=true;
decoderRequest.required_review_fields.current_operations_plan_sha256=A['plan.json'].sha256;
decoderRequest.current_operations_plan=A['plan.json'];decoderRequest.current_required_fields=Object.keys(decoderRequest.required_review_fields).length;
save('decoder/review_request.json',decoderRequest);
save('metadata/final_binding_tokens.json',{schema:'p196-cache-official-final-bound-token-values-v1',values,source_bindings:derivatives.map(({edits,...x})=>x),operations:derivatives.reduce((n,x)=>n+x.operations,0),substitutions:derivatives.reduce((n,x)=>n+x.substitutions,0),subject_calls:0});
save('metadata/final_source_render_complete.json',{schema:'p196-cache-official-final-source-rendering-v1',status:'SOURCE_AND_DATA_BOUND_INDEPENDENT_REVIEW_PENDING',
 exact_counts:{original_input_paths:90,actual_compile_protections:91,accepted_imports:34,closure:35,frozen_entries:frozen.inventory.files.length,official_plan_files:Object.keys(projected.files).length,restoration_paths:requirements.destinations.length,distinct_payloads:Object.keys(requirements.contents).length,checkout_entries:entries.length,checkout_total_bytes:total,checkout_maximum_bytes:maximum,full_protection_keys:Object.keys(protectedMap).length},
 original_compiler_history:[1,0,1],current_source_compiler_invocations:1,global_target_compiler_invocations:2,
 current_programs:{scope,wrapper_template:template,freezer,restorer,coordinator,expected_plan:projected.planPin,expected_wrapper:projected.wrapperPin,hosted_plan:A['plan.json']},
 checkout_tree:tree,checkout_tree_remote_confirmed:false,pure_metadata_helper_invocations:3,freezer_calls:0,wrapper_calls:0,compiler_calls:0,decoder_calls:0,original_calls:0,proof_calls:0,ref_mutations:0,source_only:true,execution_authorized:false});
save('validation/new_final_slot_binding_checks.json',{schema:'p196-cache-official-new-final-slot-comparisons-v1',checks,passed:checks.length,failed:0,retained_prior_comparisons_not_replayed:true,subject_calls:0});
console.log(JSON.stringify({status:'FINAL_SOURCE_AND_METADATA_RENDERED_NOT_EXECUTED',counts:read('metadata/final_source_render_complete.json').exact_counts,bindings:derivatives.reduce((n,x)=>n+x.substitutions,0),new_comparisons:checks.length,plan:A['plan.json'],checkout_tree:tree,subject_calls:0}));
