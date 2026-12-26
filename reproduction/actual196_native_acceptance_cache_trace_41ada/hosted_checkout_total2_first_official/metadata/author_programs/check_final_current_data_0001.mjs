import fs from 'node:fs';
import crypto from 'node:crypto';
import path from 'node:path';
// New comparisons of final bound data and executable literals, not an old source validator.
const R='/workspace/scratch/41adaf5a294f/cache_checkout_total2_official_preparation',P=R+'/packet';
const raw=p=>fs.readFileSync(P+'/'+p,'utf8'),read=p=>JSON.parse(raw(p));
const pin=x=>{const b=Buffer.isBuffer(x)?x:Buffer.from(x);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const write=(p,v)=>{fs.mkdirSync(path.dirname(P+'/'+p),{recursive:true});fs.writeFileSync(P+'/'+p,JSON.stringify(v,null,2)+'\n')};
const C=read('metadata/actual_configuration.json'),hosted=read('plan.json'),seed=read('plan_seed.json');
const expected=read('expected_official_plan.json'),frozen=read('frozen_inputs.json'),req=read('requirements.json'),index=read('checkout_payload_index.json');
const oldReq=read('original_hosted_compile_source/requirements.json'),oldIndex=read('original_hosted_compile_source/checkout_payload_index.json');
const imports=read('original_hosted_compile_source/compile_source/harness/import_inventory.json');
const endpoints=read('original_hosted_compile_source/compile_source/harness/endpoint_plan.json');
const receipt=read('original_compile_evidence/compiler_stage_receipt.json'),report=read('original_compile_evidence/compiled_only_report.json');
const scope=raw('source_scope.py.inc'),wrapper=raw('run_first_replay.py.template'),freezer=raw('freeze_actual_plan.py'),restorer=raw('restore_inputs.py'),coordinator=raw('run_first_official.py');
const checks=[],literalChecks=[];
const eq=(id,a,b)=>{checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),observed:a,expected:b})};
const has=(id,s,fragment)=>{const count=s.split(fragment).length-1;literalChecks.push({id,fragment,count});eq(id,count>0,true)};
const constant=(s,name)=>{const m=s.match(new RegExp('^'+name+" = (?:'([^']*)'|([0-9]+))$",'m'));if(!m)return null;return m[1]??Number(m[2])};
for(const [name,s] of Object.entries({scope,wrapper,freezer,restorer,coordinator}))eq('no_unresolved_named_slot.'+name,/__CACHE_[A-Z0-9_]+__/.test(s),false);
const pinFields={workflow_sha256:'workflow_draft.yml',helper_sha256:'replay_owned_module.py',freezer_sha256:'freeze_actual_plan.py',requirements_sha256:'requirements.json',restorer_sha256:'restore_inputs.py',frozen_input_inventory_sha256:'frozen_inputs.json',checkout_payload_index_sha256:'checkout_payload_index.json',official_plan_sha256:'expected_official_plan.json',wrapper_sha256:'expected_wrapper.py',diagnostic_printer_sha256:'print_retained_diagnostics.py',diagnostic_decoder_source_sha256:'decoder/decode_owned_official_stdout.js'};
for(const [field,p]of Object.entries(pinFields))eq('hosted_current_pin.'+field,hosted[field],pin(raw(p)).sha256);
for(const [field,p]of Object.entries({harness_sha256:'compile_new_module.py',execution_inputs_sha256:'execution_inputs.json',inventory_sha256:'import_inventory.json',endpoint_plan_sha256:'endpoint_plan.json'}))eq('original_harness_pin.'+field,hosted[field],pin(raw('original_hosted_compile_source/compile_source/harness/'+p)).sha256);
eq('coordinator_plan_literal',constant(coordinator,'PLAN_SHA'),pin(raw('plan.json')).sha256);
eq('expected_wrapper_one_exact_source_replacement',raw('expected_wrapper.py'),wrapper.replace('__ACTUAL_PLAN_SHA__',pin(raw('expected_official_plan.json')).sha256));
eq('expected_plan_seed_projection',{...expected,files:{}},seed);
const finalMap=Object.fromEntries(frozen.files.map(x=>[x.path,{sha256:x.sha256,bytes:x.bytes}]));
for(const p of ['frozen_inputs.json','freeze_actual_plan.py'])finalMap[C.d+'/checkout_total2_official_gate/'+p]={sha256:pin(raw(p)).sha256,bytes:pin(raw(p)).bytes};
eq('all_final_plan_rows',expected.files,Object.fromEntries(Object.entries(finalMap).sort(([a],[b])=>a<b?-1:1)));
eq('two_self_inputs_exact',Object.keys(expected.files).length,frozen.files.length+2);
const reqBy=Object.fromEntries(req.destinations.map(x=>[x.path,x]));
eq('requirements_unique_paths',Object.keys(reqBy).length,req.destinations.length);
eq('requirements_plan_count',req.destinations.length,Object.keys(expected.files).length);
for(const [p,x]of Object.entries(expected.files))eq('plan_to_restoration.'+p,reqBy[C.root+'/'+p],{path:C.root+'/'+p,sha256:x.sha256,bytes:x.bytes,content_key:x.sha256});
for(const old of oldReq.destinations)eq('original_destination_unchanged.'+old.path,reqBy[old.path],old);
for(const [sha,old]of Object.entries(oldReq.contents))eq('original_payload_locator_unchanged.'+sha,req.contents[sha],old);
for(const [p,sha]of Object.entries(receipt.protected_inputs_before)){const rel=p.slice(C.root.length+1);eq('original_actual_protection_present.'+rel,expected.files[rel]?.sha256,sha);}
eq('actual_original_compile_map_before_after',receipt.protected_inputs_before,receipt.protected_inputs_after);
const contentCheckout={};
const include=row=>{const x={sha256:row.sha256,git_blob:row.blob,bytes:row.bytes};eq('repository_payload_origin.'+row.sha256,row.repository,'taco-jpg/p196-algorithm');if(contentCheckout[row.sha256])eq('same_sha_same_locator.'+row.sha256,contentCheckout[row.sha256],x);contentCheckout[row.sha256]=x};
for(const x of Object.values(req.contents)){if(x.kind==='git_blob')include(x);else if(['gzip_decode','zip_member','base64_zip_member'].includes(x.kind))include(x.carrier);}
const bySha=Object.fromEntries(index.entries.map(x=>[x.sha256,x]));
eq('all_checkout_content_locators',Object.fromEntries(Object.entries(bySha).sort()),Object.fromEntries(Object.entries(contentCheckout).sort()));
for(const x of oldIndex.entries)eq('old_checkout_identity_retained.'+x.sha256,bySha[x.sha256],x);
for(const row of req.destinations){const x=req.contents[row.content_key];eq('destination_payload_identity.'+row.path,{sha256:x?.sha256,bytes:x?.bytes},{sha256:row.sha256,bytes:row.bytes});}
const total=index.entries.reduce((n,x)=>n+x.bytes,0),maximum=Math.max(...index.entries.map(x=>x.bytes));
const numbers={restoration_paths:req.destinations.length,distinct_payloads:Object.keys(req.contents).length,checkout_entries:index.entries.length,checkout_total_bytes:total,checkout_maximum_bytes:maximum,plan_files:Object.keys(expected.files).length,full_protections:Object.keys(expected.files).length+2*imports.modules.length};
for(const [field,n]of Object.entries({required_paths:numbers.restoration_paths,distinct_payloads:numbers.distinct_payloads,required_bytes:req.destinations.reduce((n,x)=>n+x.bytes,0),unique_bytes:Object.values(req.contents).reduce((n,x)=>n+x.bytes,0)}))eq('requirements_count.'+field,req[field],n);
for(const [field,n]of Object.entries({entry_count:numbers.checkout_entries,total_payload_bytes:total,maximum_payload_bytes:maximum}))eq('index_count.'+field,index[field],n);
for(const [field,n]of Object.entries({protected_paths:numbers.restoration_paths,distinct_payloads:numbers.distinct_payloads,official_plan_files:numbers.plan_files,actual_official_expected_protection_entries:numbers.full_protections,checkout_payload_count:numbers.checkout_entries,checkout_payload_total_bytes:total,checkout_payload_maximum_bytes:maximum}))eq('hosted_count.'+field,hosted[field],n);
const treeBody=Buffer.concat(index.entries.map(x=>Buffer.concat([Buffer.from('100644 '+x.sha256+'\0'),Buffer.from(x.git_blob,'hex')])));
const tree=crypto.createHash('sha1').update(Buffer.concat([Buffer.from('tree '+treeBody.length+'\0'),treeBody])).digest('hex');
eq('exact_computed_checkout_tree',index.git_tree,tree);eq('hosted_checkout_tree',hosted.checkout_payload_tree,tree);
eq('checkout_entries_lexicographic',index.entries.map(x=>x.sha256),index.entries.map(x=>x.sha256).sort());
for(const [name,value]of Object.entries({REQUIREMENTS_SHA:pin(raw('requirements.json')).sha256,CHECKOUT_INDEX_SHA:pin(raw('checkout_payload_index.json')).sha256,CHECKOUT_INDEX_BYTES:pin(raw('checkout_payload_index.json')).bytes,CHECKOUT_TREE:tree,ORIGINAL_REQUIREMENTS_SHA:pin(raw('original_hosted_compile_source/requirements.json')).sha256}))eq('restorer_executable_constant.'+name,constant(restorer,name),value);
for(const [id,fragment]of [
 ['restoration_paths',"== int('"+numbers.restoration_paths+"')"],
 ['payload_count',"len(contents) == int('"+numbers.distinct_payloads+"')"],
 ['checkout_count',"len(index['entries']) == "+numbers.checkout_entries],
 ['checkout_sum',"index['total_payload_bytes'] == "+total],
 ['checkout_max',"index['maximum_payload_bytes'] == "+maximum],
 ['payload_max',"row['bytes'] <= "+maximum],
 ['index_schema',"index['schema'] == '"+index.schema+"'"],
 ['requirements_status',"requirements['status'] == '"+req.status+"'"],
 ['provider_repository',"os.environ.get('GITHUB_REPOSITORY') == REPOSITORY"],
 ['original_dependency_count',"requirements['accepted_dependencies'] == 34 and requirements['target_closure'] == 35"]
])has('restorer_gate.'+id,restorer,fragment);
const freezerFields={OBJECT:C.object_sha256,OBJECT_BYTES:C.object_bytes,RECEIPT:C.receipt_sha256,COMPILED_REPORT:pin(raw('original_compile_evidence/compiled_only_report.json')).sha256,TEMPLATE:pin(wrapper).sha256,SCOPE:pin(scope).sha256,INPUT_INVENTORY:pin(raw('frozen_inputs.json')).sha256,PLAN_SEED:pin(raw('plan_seed.json')).sha256,ACCEPTANCE_BINDING:pin(raw('actual_compile_acceptance.json')).sha256,INPUT_COUNT:frozen.files.length,ORIGINAL_READY:C.ready_sha256};
for(const [name,value]of Object.entries(freezerFields))eq('freezer_executable_constant.'+name,constant(freezer,name),value);
for(const [key,v]of Object.entries({schema:'p196-owned-new-module-local-compile-v2',status:'COMPILER_SUCCESS',returncode:0,module:C.module,source_sha256:C.source_sha256,object_sha256:C.object_sha256,object_bytes:C.object_bytes,harness_sha256:hosted.harness_sha256,compiler_sha256:seed.compiler_sha256,compiler_log_sha256:pin(raw('original_compile_evidence/compiler_stage_log.log')).sha256,protected_inputs_unchanged:true,official_replay:false,old_import_build:false,timeout_seconds:60,virtual_memory_limit_bytes:8589934592}))eq('new_freezer_original_receipt_selector.'+key,receipt[key],v);
for(const [key,v]of Object.entries({status:'COMPILED_ONLY_OFFICIAL_PENDING',source_commit:C.original_source,run_id:C.original_run,run_attempt:1,source_sha256:C.source_sha256,object_sha256:C.object_sha256,object_bytes:C.object_bytes,compile_receipt_sha256:C.receipt_sha256,accepted_dependencies:34,original_protected_paths:90,actual_compile_protection_entries:91,old_inputs_unchanged:true,official_replays:0,fresh_imported_axiom_audits:0,old_import_compiles:0,old_proof_replays:0}))eq('new_freezer_report_selector.'+key,report[key],v);
const pairs=Object.fromEntries(imports.modules.map(x=>[x.module,{source:x.source_sha256,object:x.object_sha256}]));
const closure={...pairs,[C.module]:{source:C.source_sha256,object:C.object_sha256}};
eq('current_accepted_dependency_pairs',seed.accepted_module_pins,pairs);eq('current_same_object_closure',seed.closures,{[C.group]:closure});eq('original_report_closure',report.complete_closure,closure);
eq('accepted_import_count',imports.modules.length,34);eq('same_object_closure_count',Object.keys(closure).length,35);
eq('exact_direct_import',imports.direct_p196_imports,['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeEdgeAdmissionBridge']);
const row=seed.modules[0];
eq('four_exact_qualified_endpoint_names',row.endpoints.map(x=>row.namespace+'.'+x),endpoints.endpoints);
eq('helper_imported_module','P196.FoldedDFAMonitor.NativeEncodingCompleteness.'+C.group,C.module);
eq('helper_audit_suffix_names',row.endpoints.map(x=>'Agent104.DFASafety.'+'NativeCNF.NativeAcceptanceCacheTrace'+'.'+x),endpoints.endpoints);
has('helper_targets_current_namespace',wrapper,"helper.TARGETS = {args.name: ('NativeCNF.NativeAcceptanceCacheTrace', row['endpoints'], row['source_sha256'], row['object_sha256'])}");
for(const name of ['download_bootstrap_artifacts.py','restore_runtime_portable.py']){eq('bootstrap_top_alias.'+name,expected.files[C.d+'/'+name],{sha256:pin(raw(name)).sha256,bytes:pin(raw(name)).bytes});eq('bootstrap_package_alias.'+name,raw(name),raw('helpers/'+name));}
eq('future_runtime_excluded',req.destinations.some(x=>x.path.startsWith(C.root+'/'+C.d+'/hosted_checkout_total2_official_runtime/')),false);
eq('no_future_official_outputs_restored',Object.keys(expected.files).some(x=>x===C.d+'/checkout_total2_official_gate/plan.json'||x===C.d+'/checkout_total2_official_gate/run_first_replay.py'||x.includes('/checkout_total2_official_gate/invocations/')||x.includes('/checkout_total2_official_gate/transport_kernel_verification/')),false);
const expectedProtected=read('metadata/expected_full_protection_map.json');eq('full_protection_key_count',Object.keys(expectedProtected.protected_files).length,numbers.full_protections);
for(const x of imports.modules)for(const kind of ['source','object'])eq('absolute_import_alias.'+x.module+'.'+kind,expectedProtected.protected_files[C.root+'/'+x[kind]],x[kind+'_sha256']);
const digestFields=['hosted_plan_sha256','coordinator_sha256','source_manifest_sha256','restorer_sha256','requirements_sha256','harness_sha256','execution_inputs_sha256','workflow_sha256','freezer_sha256','plan_sha256','wrapper_sha256','helper_sha256','object_sha256','compile_receipt_sha256'];
eq('exact_dispatch_fields',hosted.dispatch_digest_fields,digestFields);
for(const key of digestFields)has('actual_dispatch_selector.'+key,coordinator,"'"+key+"':");
has('current_independent_status_guard',wrapper,"review['status'] == '"+hosted.required_review_status+"'");
has('current_hosted_status_guard',coordinator,"review['hosted_status'] == '"+hosted.required_hosted_review_status+"'");
has('final_review_path_count',coordinator,"review['protected_paths'] == "+numbers.restoration_paths);
eq('source_compile_invocations_in_new_source',hosted.source_recompiles,0);eq('accepted_import_recompiles',hosted.old_import_compiles,0);eq('old_proof_replays',hosted.old_proof_replays,0);
eq('global_compiler_history',{prior:hosted.prior_original_compiler_calls,current:hosted.current_source_compiler_invocations,total:hosted.global_target_compiler_invocations},{prior:1,current:1,total:2});
for(const name of ['actual_official_decoder_binding','current_actual_source_run_job','actual_official_receipt','actual_official_object_acceptance','independent_current_final_operations_review','diagnostic_decoder_peer_commit'])eq('pending_future_gate.'+name,hosted[name],null);
const decoder=read('decoder/decoder_contract.json');
for(const [field,value]of Object.entries({maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,maximum_input_utf8_bytes:67108864,decoder_invocations:0,producer_calls:0,original_calls:0,execution_authorized:false,genuine_strict_acceptance_bound:true}))eq('new_decoder_contract_binding.'+field,decoder[field],value);
eq('decoder_role_count',decoder.fixed_roles.length,25);
eq('decoder_current_ops_binding',decoder.current_operations_plan,pin(raw('plan.json')));
eq('decoder_actual_strict_object',decoder.original_compiled_evidence.object_sha256,C.object_sha256);
for(const key of ['actual_official_source_commit','actual_official_run_id','actual_official_job_id','actual_official_attempt','actual_official_log_sha256','actual_official_log_bytes','actual_decoder_binding','independent_decoder_review'])eq('decoder_actual_null.'+key,decoder[key],null);
const result={schema:'p196-cache-checkout-total2-official-new-final-data-comparisons-v1',scope:'Current actual binding, exact final tables and every newly fixed count/size/sum/max/status/origin literal. No accepted validator was replayed.',checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,literalChecks,exact_counts:numbers,original_global_compile_history:[1,0,1],retained_prior_comparisons_not_replayed:true,subject_calls:0,freezer_calls:0,wrapper_calls:0,compiler_calls:0,decoder_calls:0,original_calls:0,proof_calls:0,source_only:true};
write('validation/new_final_current_data_checks.json',result);write('metadata/current_executable_literal_contract.json',{schema:'p196-cache-current-executable-literal-contract-v1',literalChecks,numbers,freezer_constants:freezerFields,dispatch_fields:digestFields,subject_calls:0});
console.log(JSON.stringify({checks:checks.length,passed:result.passed,failed:result.failed,failures:checks.filter(x=>!x.pass).map(x=>({id:x.id,observed:x.observed,expected:x.expected})),numbers,subject_calls:0}));
if(result.failed)process.exitCode=1;
