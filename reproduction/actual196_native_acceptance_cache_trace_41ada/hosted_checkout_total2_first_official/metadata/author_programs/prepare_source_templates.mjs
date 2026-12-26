import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

// Text/data transformation only. Never import or evaluate a donor or derived program.
const ROOT = '/workspace/scratch/41adaf5a294f';
const OUT = path.join(ROOT, 'cache_checkout_total2_official_preparation');
const DONOR = path.join(OUT, 'reference/pool_final_official');
const CURRENT = path.join(ROOT, 'cache_trace_checkout_total_repair2/packet');
const P = path.join(OUT, 'packet');
const read = (d, p) => fs.readFileSync(path.join(d, p), 'utf8');
const json = (d, p) => JSON.parse(read(d, p));
const pin = raw => { const b = Buffer.isBuffer(raw) ? raw : Buffer.from(raw, 'utf8'); return {
  bytes: b.length,
  sha256: crypto.createHash('sha256').update(b).digest('hex'),
  git_blob: crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob ' + b.length + '\0'), b])).digest('hex')
}; };
const write = (p, raw) => {const dest = path.join(P, p); fs.mkdirSync(path.dirname(dest), {recursive:true}); fs.writeFileSync(dest, raw); return pin(raw);};
const put = (p, value) => write(p, JSON.stringify(value, null, 2) + '\n');
const project = 'reproduction/actual196_native_acceptance_cache_trace_41ada';
const prepPrefix = project + '/checkout_total2_first_official_preparation';
const finalPrefix = project + '/hosted_checkout_total2_first_official';
const compilePrefix = project + '/elaboration_repair1_compile';
const compileCommit = '027331c837f615ae0e3639a816982193b4d8230d';
const donorCommit = '4c62c006579d367c75eece9fa28933655b00f4af';
const moduleName = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace';
const namespace = 'Agent104.DFASafety.NativeCNF.NativeAcceptanceCacheTrace';
const group = 'NativeAcceptanceCacheTrace';
const working = 'native_acceptance_cache_trace/elaboration_repair1_compile';
const gate = working + '/checkout_total2_official_gate';
const state = working + '/hosted_checkout_total2_first_official';
const freshRuntime = working + '/hosted_checkout_total2_official_runtime';
const plan = json(CURRENT, 'plan.json');
const source = read(CURRENT, 'compile_source/NativeAcceptanceCacheTrace.lean.txt');
const sourcePin = pin(source);
const inventory = json(CURRENT, 'compile_source/harness/import_inventory.json');
const endpoints = json(CURRENT, 'compile_source/harness/endpoint_plan.json');
const inputs = json(CURRENT, 'compile_source/harness/execution_inputs.json');
const requirements = json(CURRENT, 'requirements.json');
const currentManifest = json(CURRENT, 'source_manifest.json');
const currentCheckout = json(CURRENT, 'checkout_payload_index.json');
const shortEndpoints = endpoints.endpoints.map(name => name.slice(namespace.length + 1));
const donorEndpoints = ['checkCapture_pool_congr','checked_prefix_capture_transport','checked_acceptance_capture_transport','checked_acceptance_same_assignment_transport'];
const operations = [];
const programs = [];
const bytesPins = {};
const literals = [
  ['reproduction/actual196_native_lookup_pool_transport_41ada/hosted_first_official', finalPrefix],
  ['reproduction/actual196_native_lookup_pool_transport_41ada/hosted_first_compile', compilePrefix],
  ['native_lookup_pool_transport/first_compile', working],
  ['native_lookup_pool_transport', 'native_acceptance_cache_trace'],
  ['native-lookup-pool-transport', 'native-acceptance-cache-trace-checkout-total2'],
  ['NativeLookupPoolTransport', group],
  ['NATIVE_LOOKUP_POOL_TRANSPORT', 'NATIVE_ACCEPTANCE_CACHE_TRACE_CHECKOUT_TOTAL2'],
  ['LOOKUP_POOL_TRANSPORT', 'ACCEPTANCE_CACHE_TRACE_CHECKOUT_TOTAL2'],
  ['PoolTransport', 'CacheTrace'],
  ["'official_gate'", "'checkout_total2_official_gate'"],
  ['/official_gate/', '/checkout_total2_official_gate/'],
  ['hosted_first_official', 'hosted_checkout_total2_first_official'],
  ['hosted_official_runtime', 'hosted_checkout_total2_official_runtime'],
  ['p196-native-lookup-pool-transport', 'p196-native-acceptance-cache-trace-checkout-total2'],
  ['554196349626211149060ca0abae6de022fc4bea', compileCommit],
  ['b88adcc8f21f233fc1cad4e892068e0a7c5d2e2e71e8d5301712224bc342c19b', pin(read(CURRENT,'plan.json')).sha256],
  ['6d2e7277f7428a711c8f91e4f27df0aa989a810648e02d1b2e46ce51ef42dec0', pin(read(CURRENT,'require_actual_dependencies.py')).sha256],
  ['bbc2646384a63fa6433809b657691551a3b56ae4129c95e294178b0d5dc59959', sourcePin.sha256],
  ['8fbd194f7144745f5eb92b2c9059a12cd5c6633ea87146c36aa8087e95fa57cd', pin(read(CURRENT,'compile_source/harness/execution_inputs.json')).sha256],
  ['cc6ddf76f3f224f871f98031e1fb9d8becb6c34e1fedc31edf1c2c24e6ee5d86', pin(read(CURRENT,'compile_source/harness/import_inventory.json')).sha256],
  ['6ef3fd2ad02230f38aded9179efd70b57e942a481e44654ff51800c7b8c8b9bd', pin(read(CURRENT,'compile_source/harness/endpoint_plan.json')).sha256],
  ['ac4091b8b053fee771a58be7e532e6ef590129c6be008c736ba33b7d36491992', plan.harness_sha256],
  ['4a02d14ad7d4ba74058727fc88ee9137b5ff53bdeb6bfbf97da23bd03689e4f4', '__CACHE_OBJECT_SHA256__'],
  ['9687b1b9bf2f420ff84daa2191f43be545b31b1740912e9448c3a55339507916', '__CACHE_COMPILE_RECEIPT_SHA256__'],
  ['e84a7b52a0402372d11ea55602dd325d3c008df648e8df9643eb0ae2ec059585', '__CACHE_COMPILED_REPORT_SHA256__'],
  ['f0e211f365c02391b6a0a1fbe91409687471303d965227e4c3c73cef87932299', '__CACHE_ORIGINAL_READY_SHA256__'],
  ['9281f37f24b5cae0acf6eb85498e0a538081f7fa', '__CACHE_COMPILE_SOURCE_COMMIT__'],
  ['a7d93e45e73e49ad7c26c3d1abe5a579483975b2', '__CACHE_COMPILE_CUSTODY_COMMIT__'],
  ['51992606450', '__CACHE_COMPILE_RUN_ID__'],
  ['160754092753', '__CACHE_COMPILE_JOB_ID__'],
  ['P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture', inventory.direct_p196_imports[0]],
  [JSON.stringify(donorEndpoints), JSON.stringify(shortEndpoints)],
  ['2e8a5f0b362656daba407961b84b06b93776d8fff3ff58506a829367d51bb71f', '__CACHE_FINAL_HOSTED_PLAN_SHA256__'],
  ['65011f198a86821ed896b191c843c650bce25e2b50b0616b3572afb9680da6b6', '__CACHE_FINAL_FROZEN_INPUTS_SHA256__'],
  ['7d8286816e7668196b34e15ca2a51e0484de7347ecdcea14c56b34f0c3664b85', '__CACHE_FINAL_PLAN_SEED_SHA256__'],
  ['390bb03123afab02cf4740590a2028e2556788634676c494c38b14d13cea8d72', '__CACHE_FINAL_STRICT_BINDING_SHA256__'],
  ['c7c0046a8d1001ec227c07c2b06d59a0e4ef24073dd4b1fab643c6fd14fd4432', '__CACHE_FINAL_REQUIREMENTS_SHA256__'],
  ['1dd5ac3d21252d488c96cf88c10a59016f9ed5a590ddf474d1da3d23be56a7e8', '__CACHE_FINAL_CHECKOUT_INDEX_SHA256__'],
  ['f5f94b10257696cbdda06609f704f81b997e6374', '__CACHE_FINAL_CHECKOUT_TREE__'],
  ['b107453de0eb6d0d466411d2ee97b718164f6a6e0f9ed43f2f08b2cea6578e29', pin(read(CURRENT,'requirements.json')).sha256]
];
function derive(fromPath, toPath, extra=[]) {
  const parent = read(DONOR, fromPath); let text = parent; const edits = [];
  function replace(from,to,reason,expected=null) {
    if(!from || from===to)throw Error('Nonchanging or empty edit');
    const count=text.split(from).length-1;
    if(expected!==null && count!==expected)throw Error(toPath+': expected '+expected+' matches for '+JSON.stringify(from)+', found '+count);
    if(!count)return;
    const positions=[];for(let at=text.indexOf(from);at!==-1;at=text.indexOf(from,at+from.length))positions.push(at);
    const before=pin(text);text=text.split(from).join(to);
    edits.push({from,to,count,positions_before:positions,before,after:pin(text),reason});
  }
  for(const [from,to] of literals)replace(from,to,'Exact new target/path/pin binding');
  for(const [from,to,reason,n] of extra)replace(from,to,reason,n??null);
  let inverse=text;for(const e of [...edits].reverse()){for(let i=e.positions_before.length-1;i>=0;i--){const at=e.positions_before[i]+i*(e.to.length-e.from.length);if(inverse.slice(at,at+e.to.length)!==e.to)throw Error('Inverse position mismatch '+toPath);inverse=inverse.slice(0,at)+e.from+inverse.slice(at+e.to.length);}}
  if(inverse!==parent)throw Error('Inverse differs '+toPath);
  const record={schema:'p196-cache-checkout-total2-official-text-derivation-v1',donor_commit:donorCommit,parent_path:fromPath,derived_path:toPath,parent:pin(parent),derived:pin(text),operations:edits.length,substitutions:edits.reduce((n,e)=>n+e.count,0),exact_forward_and_inverse:true,edits,source_only:true,subject_calls:0};
  bytesPins[toPath]=write(toPath,text);put('derivations/'+toPath.replaceAll('/','__')+'.json',record);programs.push({path:toPath,parent_path:fromPath,parent:record.parent,derived:record.derived,operations:record.operations,substitutions:record.substitutions});operations.push(...edits.map(e=>({path:toPath,...e})));return text;
}
const countEdits = [
  [' == 32 and', ' == 34 and', 'Exact Cache import count'],
  [' == 32,', ' == 34,', 'Exact Cache import count'],
  [' == 33 and', ' == 35 and', 'Exact Cache closure count'],
  [' == 33,', ' == 35,', 'Exact Cache closure count'],
  [' == 86 and', ' == 90 and', 'Exact original Cache input count'],
  [' == 86,', ' == 90,', 'Exact original Cache input count'],
  [' == 87 and', ' == 91 and', 'Exact original Cache compile protection count'],
  [' == 87,', ' == 91,', 'Exact original Cache compile protection count'],
  ["'source_object_import_pairs': 32", "'source_object_import_pairs': 34", 'Exact import count'],
  ["'accepted_dependencies': 32", "'accepted_dependencies': 34", 'Exact import count'],
  ["'accepted_imports': 32", "'accepted_imports': 34", 'Exact import count'],
  ["'target_closure': 33", "'target_closure': 35", 'Exact closure count'],
  ["'closure_modules': 33", "'closure_modules': 35", 'Exact closure count'],
  ["'original_protected_paths': 86", "'original_protected_paths': 90", 'Exact original scope'],
  ["'original_compile_protection_entries': 87", "'original_compile_protection_entries': 91", 'Exact original scope'],
  ["'actual_compile_protected_paths': 87", "'actual_compile_protected_paths': 91", 'Exact original scope'],
  ["inventory['source_bytes'] == 6763", "inventory['source_bytes'] == 19540",'Exact accepted mathematical source size'],
  ['source.stat().st_size == 6763', 'source.stat().st_size == 19540','Exact accepted mathematical source size'],
  ['OBJECT_BYTES = 241712','OBJECT_BYTES = __CACHE_OBJECT_BYTES__','Unknown original object size remains unbound'],
  ["row['object_bytes'] == 241712", "row['object_bytes'] == __CACHE_OBJECT_BYTES__",'Unknown original object size remains unbound'],
  ['ready.stat().st_size == 3983','ready.stat().st_size == __CACHE_ORIGINAL_READY_BYTES__','Unknown original READY size remains unbound'],
  ["'__CACHE_ORIGINAL_READY_SHA256__', 3983)", "'__CACHE_ORIGINAL_READY_SHA256__', __CACHE_ORIGINAL_READY_BYTES__)",'Unknown original READY size remains unbound'],
  ['Original 86 entries','Original 90 entries','Scope caption'],
  ['All original86 protected bytes','All original90 protected bytes','Scope caption'],
  ['Actual 32-import inventory','Actual 34-import inventory','Scope caption']
];
const guardEdit = [
  ["accepted['status'] == 'PASS_EXACT_ACCEPTED_LOOKUP_FULL_IMPORT_BINDING'", "accepted['status'] == 'PASS_EXACT_CURRENT_CACHE_TRACE_FULL_IMPORT_BINDING'", 'Use actual unchanged Cache guard status',1],
  ["accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] ==\n         accepted['restoration_calls'] == 0 and accepted['native_enablement'] is False", "accepted['compiler_calls'] == accepted['checker_calls'] == accepted['old_proof_replays'] == 0 and\n         accepted['four_parent_FULL_objects_bound'] is True and\n         accepted['original_physical_import_paths'] == 68", 'Use only actual Cache guard fields; four FULL parents and all 68 physical imports',1],
  ['len(existing) == 64','len(existing) == 68','All 34 exact source/object pairs',1]
];
const scope = derive('source_scope.py.inc','source_scope.py.inc.template',[...countEdits,...guardEdit]);
const wrapper = derive('run_first_replay.py.template','run_first_replay.py.template',[...countEdits,...guardEdit]);
if(!wrapper.includes(scope))throw Error('Scope is not exact wrapper substring');
const freezer=derive('freeze_actual_plan.py','freeze_actual_plan.py.template',[
  ...countEdits,
  ["TEMPLATE = '0fba48edc20f75ba7e0a5449ae34dbe85be2cb85ee71a0ef922347951318ed10'", "TEMPLATE = '__CACHE_BOUND_WRAPPER_TEMPLATE_SHA256__'", 'Bound wrapper template pin deferred',1],
  ["SCOPE = '9ccccc0d6e131c565ac3ad2aaa00990da8c0e1dd2593f582205c53fc9eb34423'", "SCOPE = '__CACHE_BOUND_SOURCE_SCOPE_SHA256__'", 'Bound source scope pin deferred',1],
  ['INPUT_COUNT = 336','INPUT_COUNT = __CACHE_FINAL_FROZEN_INPUT_COUNT__','Exact final frozen inventory required',1],
  ["binding['attempt'] == 1", "binding['attempt'] == __CACHE_COMPILE_ATTEMPT__", 'Actual original attempt remains unbound',1],
  ["report['run_attempt'] == 1", "report['run_attempt'] == __CACHE_COMPILE_ATTEMPT__", 'Actual original report attempt remains unbound',1]
]);
const parentRows=[...currentManifest.files];
for(const p of ['source_manifest.json','review_request.json'])if(!parentRows.some(r=>r.path===p))parentRows.push({path:p,...pin(read(CURRENT,p))});
parentRows.sort((a,b)=>a.path.localeCompare(b.path,'en'));
const coordinator=derive('run_first_official.py','run_first_official.py.template',[
  ...countEdits,
  ["review['protected_paths'] == 338", "review['protected_paths'] == __CACHE_FINAL_RESTORATION_PATHS__", 'Final exact restoration count remains unbound',1],
  ["len(parent_inventory['files']) == 247", "len(parent_inventory['files']) == "+parentRows.length, 'Exact reviewed current compile source inventory',1],
  ['Original 247 prepared source files','Original '+parentRows.length+' prepared source files','Exact source-inventory caption',1],
  ["plan['official_plan_files'] > 87", "plan['official_plan_files'] > 91", 'Additive to every original protection',1],
  ["plan['official_plan_files'] + 64", "plan['official_plan_files'] + 68", 'All 34 imported source/object aliases',1]
]);
const restorer=derive('restore_inputs.py','restore_inputs.py.template',[
  ...countEdits,
  ['CHECKOUT_INDEX_BYTES = 41521','CHECKOUT_INDEX_BYTES = __CACHE_FINAL_CHECKOUT_INDEX_BYTES__','Final index raw byte count',1],
  ["len(index['entries']) == 227", "len(index['entries']) == __CACHE_FINAL_CHECKOUT_COUNT__",'Final checkout count',1],
  ["index['entry_count'] == 227", "index['entry_count'] == __CACHE_FINAL_CHECKOUT_COUNT__",'Final checkout count',1],
  ['<= 3154488','<= __CACHE_FINAL_CHECKOUT_MAXIMUM_BYTES__','Final exact maximum payload bound',3],
  ["index['total_payload_bytes'] == 10001349", "index['total_payload_bytes'] == __CACHE_FINAL_CHECKOUT_TOTAL_BYTES__",'Final exact payload byte sum',1],
  ["index['maximum_payload_bytes'] == 3154488", "index['maximum_payload_bytes'] == __CACHE_FINAL_CHECKOUT_MAXIMUM_BYTES__",'Final exact maximum payload',1],
  ["int('338')", "int('__CACHE_FINAL_RESTORATION_PATHS__')",'Final restored paths',2],
  ["int('257')", "int('__CACHE_FINAL_DISTINCT_PAYLOADS__')",'Final distinct payload count',1]
]);
derive('print_retained_diagnostics.py','print_retained_diagnostics.py');
derive('decoder/decode_owned_official_stdout.js','decoder/decode_owned_official_stdout.js');
derive('workflow_draft.yml','workflow_draft.yml');
for(const p of ['replay_owned_module.py','helpers/download_bootstrap_artifacts.py','helpers/restore_runtime_portable.py'])bytesPins[p]=write(p,fs.readFileSync(path.join(DONOR,p)));

// Exact old metadata and source aliases, not a new validation or a dependency rebuild.
const selected=[
  'plan.json','source_manifest.json','review_request.json','requirements.json','accepted_imports.json',
  'checkout_payload_index.json','checkout_transport_contract.json','require_actual_dependencies.py',
  'dependency_binding.json','acceptance_contracts.json','compile_source/NativeAcceptanceCacheTrace.lean.txt',
  'compile_source/harness/compile_new_module.py','compile_source/harness/execution_inputs.json',
  'compile_source/harness/import_inventory.json','compile_source/harness/endpoint_plan.json'
];
const oldFiles=[];for(const p of selected){const b=fs.readFileSync(path.join(CURRENT,p));write('reference/current_compile/'+p,b);oldFiles.push({path:p,...pin(b)});}
put('history/parent_source_inventory.json',{schema:'p196-cache-checkout-total2-original-prepared-source-inventory-v1',commit:compileCommit,prefix:compilePrefix,files:parentRows,status:'EXACT_ORIGINAL_SOURCE_IDENTITIES_ONLY_NO_VALIDATOR_REPLAY'});

const pendingActual={source_commit:null,run_id:null,job_id:null,attempt:null,custody_commit:null,custody_manifest:null,
  original_log:null,compile_receipt:null,compiled_only_report:null,compiler_log:null,source_snapshot:null,object:null,
  original_runtime_ready:null,original_protection_map:null,independent_strict_review:null,root_strict_adoption:null,
  accepted_literal_selector_assertions:null,original_intake_closed:null,original_log_requests:null,decoder_invocations:null,artifact_reads:null};
const candidate={source_commit:'87e2833d0a81557dc7e7d28057f357cf683b5450',run_id:52021953476,job_id:160848130916,attempt:1,
  provider_outcome_reported_by_Root:'success',original_intake_not_acquired_at_preparation:true,
  source_of_metadata:'Root task handoff; not a decoded compiler receipt and not strict/FULL acceptance'};
const conf={schema:'p196-cache-checkout-total2-first-official-prospective-configuration-v1',
  status:'SOURCE_ONLY_ORIGINAL_COMPILE_CUSTODY_AND_STRICT_ACCEPTANCE_UNBOUND',repository:'taco-jpg/p196-algorithm',
  preparation_prefix:prepPrefix,future_hosted_prefix:finalPrefix,accepted_recipe_commit:donorCommit,
  accepted_recipe_full_commit:'0c7bb82aa4347f47cd9069bcf6cb9be31458eaea',compile_operations_commit:compileCommit,
  compile_operations_prefix:compilePrefix,source_preparation_commit:'55fad87143d7cd0fe4d85c64d5f539a6b3f41c70',
  source_API_commit:'fcbbb5e3ff3d5d94fd8e0a880ebb896e05914b0a',module:moduleName,namespace,group,
  source:sourcePin,endpoints:endpoints.endpoints,short_endpoints:shortEndpoints,accepted_imports:34,target_closure:35,
  original_input_paths:90,expected_original_compile_protection_entries:91,original_payloads:90,
  original_checkout_count:60,original_checkout_payload_bytes:7088505,original_checkout_maximum_bytes:3154488,
  parent_source_file_count:parentRows.length,working_relative:working,gate_relative:gate,state_relative:state,
  fresh_runtime_relative:freshRuntime,original_compile_candidate:candidate,actual_compile:pendingActual,
  actual_official:{source_commit:null,run_id:null,job_id:null,attempt:null,log:null,decoder_binding:null,receipt:null,full_acceptance:null},
  final_frozen_inventory:null,final_restoration_map:null,final_checkout_index:null,expected_official_plan:null,expected_wrapper:null,
  source_only:true,execution_authorized:false,target_compilations:0,accepted_import_compiles:0,old_proof_replays:0,
  future_same_object_kernel_replays:1,future_fresh_imported_axiom_processes:1,future_ordered_endpoint_audits:4,
  activation_owner:'Root',original_intake_owner:'Root',P196:'UNRESOLVED'};
put('metadata/prospective_configuration.json',conf);
const tokenUses={};for(const r of programs){const raw=read(P,r.path);for(const t of raw.match(/__CACHE_[A-Z0-9_]+__/g)||[]){const a=tokenUses[t]??=[];const row=a.find(x=>x.path===r.path);if(row)row.count++;else a.push({path:r.path,count:1});}}
put('binding_obligations.json',{schema:'p196-cache-checkout-total2-first-official-binding-obligations-v1',
  status:'INERT_SOURCE_TEMPLATES_PENDING_GENUINE_ORIGINAL_CUSTODY',tokens:Object.fromEntries(Object.entries(tokenUses).sort().map(([name,uses])=>[name,{value:null,uses}])),
  actual_compile:pendingActual,actual_official:conf.actual_official,
  required_future_comparisons:[
    'Bind only Root-published original compiler receipt, source snapshot, object and READY with exact byte/Git/SHA identities.',
    'Derive literal independent-strict and Root-adoption selectors from their actual JSON schemas; no donor fields may be invented.',
    'Retain all 90 exact original destinations/payload locators, the sole target source and all 34 imported source/object pairs.',
    'Add source, object, compiler evidence, current source reviews, both bootstrap aliases and official source protections explicitly.',
    'Compute exact final checkout count, sum, maximum, tree, index bytes, origin requirements and every executable literal from actual final rows.',
    'Project expected plan/wrapper as data only; match freezer paths, original 91 protections and 68 absolute imported aliases.',
    'Verify every status, source size, origin, source-scope direct import, four helper-qualified names and 14 dispatch digest selectors.',
    'Obtain an independent source review and separate current decoder binding before Root can activate one official execution.',
    'Require observed actual official tuple and workspace before Root alone invokes the new 25-role decoder once.'
  ],unresolved_token_count:Object.keys(tokenUses).length,source_only:true,execution_authorized:false,
  subject_calls:0,compiler_calls:0,freezer_calls:0,wrapper_calls:0,decoder_calls:0,original_calls:0,ref_mutations:0});
put('derivation.json',{schema:'p196-cache-checkout-total2-first-official-source-derivations-v1',accepted_parent_commit:donorCommit,
  programs:programs.length,operations:programs.reduce((n,r)=>n+r.operations,0),substitutions:programs.reduce((n,r)=>n+r.substitutions,0),records:programs,
  exact_forward_and_inverse:true,old_accepted_validator_replays:0,actual_bound:false,source_only:true,execution_authorized:false});
put('metadata/current_source_aliases.json',{schema:'p196-cache-official-current-source-aliases-v1',commit:compileCommit,prefix:compilePrefix,files:oldFiles});
put('metadata/program_pins.json',bytesPins);
console.log(JSON.stringify({status:'INERT_SOURCE_TEMPLATES_CREATED',programs:programs.length,operations:programs.reduce((n,r)=>n+r.operations,0),substitutions:programs.reduce((n,r)=>n+r.substitutions,0),unbound_tokens:Object.keys(tokenUses).length,parent_source_files:parentRows.length,source:sourcePin,actual_compile:null,actual_official:null}));
