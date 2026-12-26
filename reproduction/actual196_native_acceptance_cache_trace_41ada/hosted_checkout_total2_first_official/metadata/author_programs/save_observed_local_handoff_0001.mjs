import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const base='/workspace/scratch/41adaf5a294f/cache_checkout_total2_official_preparation';
const p=b=>({bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')});
const rd=n=>fs.readFileSync(path.join(base,n));
const wr=(n,j)=>{fs.mkdirSync(path.dirname(path.join(base,n)),{recursive:true});fs.writeFileSync(path.join(base,n),JSON.stringify(j,null,2)+'\n',{flag:'wx'});};
const old=JSON.parse(rd('local_delivery_manifest.json'));
const oldRows=new Map(old.files.map(x=>[x.path,x]));
const history='metadata/local_handoff_before_observed_original_0001';
for(const name of ['local_delivery_manifest.json','LOCAL_PREPARATION_HANDOFF.json']){fs.mkdirSync(path.join(base,history),{recursive:true});fs.writeFileSync(path.join(base,history,name),rd(name),{flag:'wx'});}
const observed=JSON.parse(rd('packet/metadata/observed_original_0001/binding_summary.json'));
const handoff={schema:'p196-cache-checkout-total2-official-local-observed-handoff-v1',status:'INERT_SOURCE_AND_OBSERVED_COMPILE_BYTES_READY_STRICT_PEER_PENDING',root_original_custody:observed.custody,source_sha256:'aa5bd3cb33f0d76e14697706fe5b1be9377ad5b063e15b23e34928fc36cd0964',observed_object:observed.actual.object,observed_receipt:observed.actual.compile_receipt,observed_READY:observed.actual.original_runtime_ready,original_map_entries:91,accepted_imports:34,target_closure:35,prior_source_comparisons_retained_without_replay:530,new_observed_data_comparisons:361,new_alias_custody_comparisons:495,original_prepared_paths:203,original_prepared_alias_only_paths:39,original_compiled_data_paths:20,operational_templates_still_unbound:true,independent_strict_review:null,root_strict_adoption:null,actual_official_tuple:null,final_frozen_inventory:null,final_restoration_map:null,final_checkout_index:null,expected_plan:null,expected_wrapper:null,export_budget:null,remote_publication:null,source_only:true,execution_authorized:false,subject_calls:0,original_calls:0,decoder_calls:0,primary_calls:0,old_validator_calls:0,proof_calls:0,ref_mutations:0};
wr('LOCAL_OBSERVED_BINDING_HANDOFF.json',handoff);
const changed=new Set(['packet/metadata/prospective_configuration.json','packet/actual_compile_acceptance.prospective.json','packet/known_original_protections.json','packet/readiness.json','packet/binding_obligations.json','packet/plan_seed.prospective.json']);
const files=[];
function walk(d){for(const name of fs.readdirSync(path.join(base,d)).sort()){const rel=d?d+'/'+name:name;if(rel==='local_delivery_manifest.json')continue;const st=fs.lstatSync(path.join(base,rel));if(st.isSymbolicLink())throw Error('No symlink in packet');if(st.isDirectory())walk(rel);else if(st.isFile()){const prev=oldRows.get(rel);files.push(prev&&!changed.has(rel)?prev:{path:rel,...p(rd(rel)),publication:'LOCAL_ONLY_COMPUTED_IDENTITY_UNLESS_REFERENCE_PIN_STATES_EXISTING'});}}}
walk('');
const manifest={schema:old.schema,status:'LOCAL_INERT_SOURCE_AND_OBSERVED_RAW_DATA_STRICT_ACCEPTANCE_PENDING',files,path_count:files.length,original_observed_custody:observed.custody.commit,actual_strict_acceptance_pending:true,all_future_official_actuals_pending:true,remote_publication:null,source_only:true,execution_authorized:false,unchanged_prior_local_descriptors_reused_without_revalidation:true};
fs.writeFileSync(path.join(base,'local_delivery_manifest.json'),JSON.stringify(manifest,null,2)+'\n');
console.log(JSON.stringify({paths:files.length,handoff:p(rd('LOCAL_OBSERVED_BINDING_HANDOFF.json')),manifest:p(rd('local_delivery_manifest.json'))},null,2));
