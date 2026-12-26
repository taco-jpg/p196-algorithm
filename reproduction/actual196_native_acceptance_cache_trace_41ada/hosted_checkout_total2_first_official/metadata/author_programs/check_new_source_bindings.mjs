import fs from 'node:fs';
import crypto from 'node:crypto';
const R='/workspace/scratch/41adaf5a294f/cache_checkout_total2_official_preparation';
const P=R+'/packet',D=R+'/reference/pool_final_official';
const raw=(d,p)=>fs.readFileSync(d+'/'+p,'utf8');
const json=(d,p)=>JSON.parse(raw(d,p));
const pin=s=>{const b=Buffer.from(s);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const records=[];const canon=x=>JSON.stringify(x);
function check(id,condition,observed,expected){records.push({id,pass:!!condition,observed,expected});}
function eq(id,a,b){check(id,canon(a)===canon(b),a,b);}
function has(id,s,t){check(id,s.includes(t),{text:t,occurrences:s.split(t).length-1},'present in current source');}
const c=json(P,'metadata/prospective_configuration.json'),h=json(P,'hosted_plan.prospective.json');
const seed=json(P,'plan_seed.prospective.json'),b=json(P,'binding_obligations.json'),pins=json(P,'metadata/program_pins.json');
const der=json(P,'derivation.json'),dc=json(P,'decoder/decoder_contract.json'),ex=json(P,'stdout_export_contract.json');
const old=json(P,'reference/current_compile/plan.json'),inv=json(P,'reference/current_compile/compile_source/harness/import_inventory.json');
const ep=json(P,'reference/current_compile/compile_source/harness/endpoint_plan.json'),inputs=json(P,'reference/current_compile/compile_source/harness/execution_inputs.json');
const req=json(P,'reference/current_compile/requirements.json'),ci=json(P,'reference/current_compile/checkout_payload_index.json');
const scope=raw(P,'source_scope.py.inc.template'),wrapper=raw(P,'run_first_replay.py.template');
const freezer=raw(P,'freeze_actual_plan.py.template'),coordinator=raw(P,'run_first_official.py.template');
const restorer=raw(P,'restore_inputs.py.template'),producer=raw(P,'print_retained_diagnostics.py');
const decoder=raw(P,'decoder/decode_owned_official_stdout.js'),workflow=raw(P,'workflow_draft.yml');
const guard=raw(P,'reference/current_compile/require_actual_dependencies.py');
eq('scope_module',c.module,ep.module);eq('scope_source_pin',c.source,pin(raw(P,'reference/current_compile/compile_source/NativeAcceptanceCacheTrace.lean.txt')));
eq('scope_source_size',c.source.bytes,19540);eq('ordered_endpoints',c.endpoints,ep.endpoints);
eq('four_short_endpoints',c.short_endpoints.map(x=>c.namespace+'.'+x),c.endpoints);
eq('known_imports',inv.modules.length,34);eq('known_closure',inv.prospective_total_module_closure,35);
eq('source_scope_exact_wrapper_substring',wrapper.split(scope).length-1,1);
eq('known_original_rows',inputs.protected_files.length,90);eq('known_original_payloads',Object.keys(req.contents).length,90);
eq('known_checkout_count',ci.entries.length,60);eq('known_checkout_sum',ci.entries.reduce((s,x)=>s+x.bytes,0),7088505);
eq('known_checkout_max',Math.max(...ci.entries.map(x=>x.bytes)),3154488);
eq('known_checkout_origin',ci.origin_requirements.sha256,pin(raw(P,'reference/current_compile/requirements.json')).sha256);
eq('known_checkout_origin_plan',old.requirements_sha256,ci.origin_requirements.sha256);
eq('known_checkout_tree',old.checkout_payload_tree,ci.git_tree);
const expectedProtection=json(P,'known_original_protections.json');
eq('expected_original_map_length',Object.keys(expectedProtection.expected_map).length,91);
for(let i=0;i<inputs.protected_files.length;i++){
  const row=inputs.protected_files[i];eq('original_map_'+i,expectedProtection.expected_map[row.path],row.sha256);
  eq('original_prospective_row_'+i,expectedProtection.original_inputs.files[i],row);
}
for(let i=0;i<inv.modules.length;i++){
  const row=inv.modules[i];eq('new_seed_import_pair_'+i,seed.accepted_module_pins[row.module],{source:row.source_sha256,object:row.object_sha256});
}
eq('source_direct_import',inv.direct_p196_imports,['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeEdgeAdmissionBridge']);
has('new_scope_direct_import',scope,JSON.stringify(inv.direct_p196_imports[0]).replaceAll('"',"'"));
has('new_freezer_direct_import',freezer,JSON.stringify(inv.direct_p196_imports[0]).replaceAll('"',"'"));
has('new_coordinator_direct_import',coordinator,JSON.stringify(inv.direct_p196_imports[0]).replaceAll('"',"'"));
has('actual_guard_status',guard,"'status': 'PASS_EXACT_CURRENT_CACHE_TRACE_FULL_IMPORT_BINDING'");
has('new_scope_guard_status',scope,"accepted['status'] == 'PASS_EXACT_CURRENT_CACHE_TRACE_FULL_IMPORT_BINDING'");
for(const key of ['four_parent_FULL_objects_bound','original_physical_import_paths']){
  has('actual_guard_field_'+key,guard,"'"+key+"':");has('new_scope_guard_field_'+key,scope,"accepted['"+key+"']");
}
check('no_donor_only_guard_selectors',!scope.includes("accepted['restoration_calls']")&&!scope.includes("accepted['native_enablement']"),{restoration:scope.includes("accepted['restoration_calls']"),native:scope.includes("accepted['native_enablement']")},'only genuine Cache guard fields');
for(const [name,s,needles] of [
  ['scope',scope,["accepted['accepted_dependency_modules'] == 34","accepted['complete_target_closure'] == 35","accepted['protected_paths'] == 90","inventory['source_bytes'] == 19540","len(compiled['protected_inputs_before']) == 91","len(existing) == 68"]],
  ['freezer',freezer,["inventory['original_input_count'] == 90","inventory['original_compile_protection_count'] == 91","source.stat().st_size == 19540","len(old) == 91","len(rows) == len(pairs) == 34","imports_inventory['prospective_total_module_closure'] == 35","compiled['timeout_seconds'] == 60","compiled['virtual_memory_limit_bytes'] == 8589934592"]],
  ['coordinator',coordinator,["review['accepted_dependencies'] == 34","review['original_protected_paths'] == 90","len(parent_inventory['files']) == 203","plan['official_plan_files'] > 91","plan['official_plan_files'] + 68","restored['actual_compile_protected_paths'] == 91","len(closure) == 35"]],
  ['restorer',restorer,["requirements['accepted_dependencies'] == 34","requirements['target_closure'] == 35","'original_protected_paths': 90","'actual_compile_protected_paths': 91","'source_object_import_pairs': 34"]]
])for(const n of needles)has('literal_'+name+'_'+records.length,s,n);
for(const key of ['compiler_sha256','checker_sha256']){
  eq('seed_current_runtime_'+key,seed[key],old.runtime[key]);has('freezer_runtime_'+key,freezer,"'"+old.runtime[key]+"'");
}
eq('workflow_pin',h.workflow_sha256,pin(workflow).sha256);eq('decoder_pin',h.diagnostic_decoder_source_sha256,pin(decoder).sha256);
eq('producer_pin',h.diagnostic_printer_sha256,pin(producer).sha256);eq('helper_pin',h.helper_sha256,pin(raw(P,'replay_owned_module.py')).sha256);
has('workflow_current_package',workflow,'PACKAGE: '+c.future_hosted_prefix);
has('workflow_current_branch',workflow,'branches: ['+h.branch+']');
has('workflow_gate_retention',workflow,c.gate_relative+'\n');
has('workflow_provider_readonly',workflow,'permissions:\n  contents: read\n  actions: read');
has('workflow_no_cancellation',workflow,'cancel-in-progress: false');
has('coordinator_unbound_before_parse',coordinator,"need(isinstance(PLAN_SHA, str) and re.fullmatch('[0-9a-f]{64}', PLAN_SHA) is not None");
has('coordinator_plan_token',coordinator,"PLAN_SHA = '__CACHE_FINAL_HOSTED_PLAN_SHA256__'");
const mainStart=coordinator.indexOf('\ndef main():');
check('unbound_plan_gate_precedes_argument_parser',coordinator.indexOf('need(isinstance(PLAN_SHA',mainStart)<coordinator.indexOf('argparse.ArgumentParser',mainStart),true,true);
for(const n of ["'Only the first original hosted push attempt'","'Actual source has exactly the reviewed parent'","'Actual original run identity'","'No other original run for the same source and workflow'"]){has('provider_identity_'+records.length,coordinator,n);}
for(const n of ["'automatic_retries': 0","'diagnostic_response_body_reads': 0","'git_blob_transport_http_retries': 0","'network_fallback': False"]){has('no_retry_'+records.length,coordinator+'\n'+restorer,n);}
eq('dispatch_digest_field_count',h.dispatch_digest_fields.length,14);
const bindingBlock=coordinator.slice(coordinator.indexOf("bindings = {"),coordinator.indexOf('\n    for key, value in bindings.items():'));
const actualDigestKeys=[...bindingBlock.matchAll(/'([a-z_]+_sha256)'\s*:/g)].map(x=>x[1]);
eq('actual_dispatch_digest_order',actualDigestKeys,h.dispatch_digest_fields);
has('coordinator_review_main_status',coordinator,"review['status'] == plan['required_review_status']");
has('wrapper_review_main_status',wrapper,"review['status'] == '"+h.required_review_status+"'");
has('coordinator_review_hosted_status',coordinator,"review['hosted_status'] == '"+h.required_hosted_review_status+"'");
const helperModule='P196.FoldedDFAMonitor.NativeEncodingCompleteness.'+c.group;
has('helper_NS',wrapper,"helper.NS = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.'");
has('helper_TARGETS_namespace',wrapper,"('NativeCNF.NativeAcceptanceCacheTrace', row['endpoints'], row['source_sha256'], row['object_sha256'])");
eq('helper_import_module',helperModule,c.module);
for(let i=0;i<c.short_endpoints.length;i++)eq('helper_qualified_endpoint_'+i,'Agent104.DFASafety.'+'NativeCNF.NativeAcceptanceCacheTrace'+'.'+c.short_endpoints[i],c.endpoints[i]);

// Fixed path projection is metadata. Never evaluate either producer or decoder.
const base='/workspace/scratch/41adaf5a294f';
const roots={ROOT:base,D:base+'/'+c.working_relative,STATE:base+'/'+c.state_relative,GATE:base+'/'+c.gate_relative,ATTEMPT:base+'/'+c.gate_relative+'/transport_kernel_verification/'+c.group+'/attempt_0001',PACKAGE:'/home/runner/work/p196-algorithm/p196-algorithm/'+c.future_hosted_prefix};
has('decoder_D',decoder,"const D=ROOT+'/"+c.working_relative+"';");
has('decoder_GATE',decoder,"const GATE=D+'/checkout_total2_official_gate';");
has('producer_GATE',producer,"GATE = D / 'checkout_total2_official_gate'");
const pr=[...producer.matchAll(/\('([^']+)', (package|STATE|D|GATE|ATTEMPT) \/ '([^']+)', (workspace|ROOT)\)/g)].map(m=>({role:m[1],path:roots[m[2]==='package'?'PACKAGE':m[2]]+'/'+m[3]}));
const dr=[...decoder.matchAll(/\['([^']+)',(PACKAGE|STATE|D|GATE|ATTEMPT)\+'([^']+)'\]/g)].map(m=>({role:m[1],path:roots[m[2]]+m[3]}));
eq('producer_role_count',pr.length,25);eq('decoder_role_count',dr.length,25);
for(let i=0;i<25;i++){eq('producer_path_'+i,pr[i],dc.fixed_roles[i]);eq('decoder_path_'+i,dr[i],dc.fixed_roles[i]);}
eq('export_roles',ex.fixed_roles,dc.fixed_roles);
eq('decoder_contract_pin',ex.decoder_contract,pin(raw(P,'decoder/decoder_contract.json')));
has('producer_protocol',producer,"'schema': '"+dc.protocol+"'");has('decoder_protocol',decoder,"'"+dc.protocol+"'");
has('decoder_function',decoder,'function '+dc.function+'(log)');
for(const [s,n] of [[producer,'MAX_FILE_BYTES = 4 * 1024 * 1024'],[producer,'MAX_TOTAL_BYTES = 16 * 1024 * 1024'],[producer,'CHUNK_BYTES = 3072'],[decoder,'const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864;']])has('diagnostic_bound_'+records.length,s,n);
const donorDecoder=raw(D,'decoder/decode_owned_official_stdout.js');
const ranges=[['sha256Bytes','function sha256Bytes(input) {','function decodeNative'],['encode','  function encode(bytes) {','  function decode(value) {'],['decode','  function decode(value) {','  const ROOT='],['sameObject','  function sameObject(a,b) {','  function header(v)'],['header','  function header(v)','  const files={},records=[];']];
const unchanged=[];
for(const [name,start,end] of ranges){const a=donorDecoder.slice(donorDecoder.indexOf(start),donorDecoder.indexOf(end,donorDecoder.indexOf(start)+start.length));const z=decoder.slice(decoder.indexOf(start),decoder.indexOf(end,decoder.indexOf(start)+start.length));eq('unchanged_byte_helper_'+name,pin(z),pin(a));unchanged.push({name,parent:pin(a),current:pin(z),bytes_equal:a===z});}
const capStart='  const MAX_ORIGINAL_LOG_UTF8_BYTES=',capEnd="  const alphabet=";
const oldCap=donorDecoder.slice(donorDecoder.indexOf(capStart),donorDecoder.indexOf(capEnd)),newCap=decoder.slice(decoder.indexOf(capStart),decoder.indexOf(capEnd));
eq('whole_UTF8_cap_unchanged',pin(newCap),pin(oldCap));eq('whole_UTF8_cap_bytes',pin(newCap).bytes,566);
check('whole_UTF8_gate_before_split_json',decoder.indexOf(capStart)<decoder.indexOf("log.split(")&&decoder.indexOf(capStart)<decoder.indexOf('JSON.parse('),true,true);
for(const p of ['download_bootstrap_artifacts.py','restore_runtime_portable.py']){
  eq('top_level_bootstrap_alias_'+p,pin(raw(P,p)),pin(raw(P,'helpers/'+p)));
  eq('accepted_bootstrap_alias_'+p,pin(raw(P,p)),pin(raw(D,'helpers/'+p)));
}
const tokenUses={};for(const r of der.records){const s=raw(P,r.path);for(const t of s.match(/__CACHE_[A-Z0-9_]+__/g)||[]){const a=tokenUses[t]??=[];const row=a.find(x=>x.path===r.path);if(row)row.count++;else a.push({path:r.path,count:1});}}
eq('tokens_declared',Object.keys(tokenUses).sort(),Object.keys(b.tokens).sort());
for(const [t,uses] of Object.entries(tokenUses)){eq('token_uses_'+t,uses,b.tokens[t].uses);eq('token_value_'+t,b.tokens[t].value,null);}
for(const [k,v] of Object.entries(c.actual_compile))eq('unbound_actual_compile_'+k,v,null);
for(const [k,v] of Object.entries(c.actual_official))eq('unbound_actual_official_'+k,v,null);
for(const k of ['object_sha256','object_bytes','compile_receipt_sha256','compiled_report_sha256','official_plan_sha256','wrapper_sha256','freezer_sha256','requirements_sha256','restorer_sha256','frozen_input_inventory_sha256','protected_paths','official_plan_files','actual_official_expected_protection_entries','distinct_payloads','checkout_payload_index_sha256','checkout_payload_tree','checkout_payload_count','checkout_payload_total_bytes','checkout_payload_maximum_bytes','original_runtime_ready','original_compile_source','original_compile_run','original_compile_job','original_compile_attempt','root_actual_strict_adoption_commit','independent_actual_strict_review_commit','actual_official_decoder_binding','current_actual_source_run_job','original_compile_artifact','original_compile_custody_commit'])eq('pending_hosted_'+k,h[k],null);
eq('pending_strict_bound',h.actual_strict_acceptance_bound,false);eq('execution_not_authorized',h.execution_authorized,false);
eq('same_target_source_never_recompiled',h.source_recompiles,0);eq('no_dependency_compiles',h.old_import_compiles,0);eq('no_old_replays',h.old_proof_replays,0);
const failed=records.filter(x=>!x.pass);
const result={schema:'p196-cache-checkout-total2-new-prospective-source-comparisons-v1',status:failed.length?'NEW_SOURCE_COMPARISON_FINDINGS':'PASS_INERT_NEW_SOURCE_BINDINGS_ACTUAL_CUSTODY_PENDING',comparisons:records.length,passed:records.length-failed.length,failed:failed.length,records,
  unchanged_decoder_helper_spans:unchanged,prior_template_forward_inverse_results_adopted_without_replay:162,
  two_new_literal_corrections_adopted_without_replay:2,prior_accepted_validators_replayed:0,
  unknown_original_compiled_object:null,unknown_original_compile_receipt:null,unknown_original_log:null,
  source_only:true,subject_calls:0,compiler_calls:0,freezer_calls:0,wrapper_calls:0,decoder_calls:0,original_calls:0,ref_mutations:0};
fs.mkdirSync(P+'/validation',{recursive:true});fs.writeFileSync(P+'/validation/new_source_bindings.json',JSON.stringify(result,null,2)+'\n');
fs.writeFileSync(P+'/validation/unchanged_decoder_helpers.json',JSON.stringify({schema:'p196-cache-official-byte-helper-spans-v1',spans:unchanged,utf8_cap:{parent:pin(oldCap),current:pin(newCap)},source_evaluation:false},null,2)+'\n');
console.log(JSON.stringify({status:result.status,comparisons:records.length,passed:result.passed,failed:failed.map(x=>({id:x.id,observed:x.observed,expected:x.expected})),actual_object:null,actual_receipt:null}));
