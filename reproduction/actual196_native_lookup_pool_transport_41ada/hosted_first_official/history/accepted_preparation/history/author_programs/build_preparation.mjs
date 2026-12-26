import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

// New preparation metadata only. No subject source is imported or evaluated.
const here = '/workspace/scratch/41adaf5a294f/pool_transport_official_preparation';
const retained = JSON.parse(fs.readFileSync(path.join(here, 'retained_input_bundle.json'), 'utf8'));
const additional = JSON.parse(fs.readFileSync(path.join(here, 'additional_retained_inputs.json'), 'utf8'));
const raw = {...retained.raw, ...additional.raw};
const out = path.join(here, 'packet');
fs.mkdirSync(out, {recursive:true});
const json = value => JSON.stringify(value, null, 2) + '\n';
const pin = text => {
  const bytes = Buffer.from(text, 'utf8');
  return {bytes:bytes.length,sha256:crypto.createHash('sha256').update(bytes).digest('hex'),
    git_blob:crypto.createHash('sha1').update(Buffer.from('blob ' + bytes.length + '\0')).update(bytes).digest('hex')};
};
const checks = [];
function need(id, value, detail=null) {
  checks.push({id,pass:Boolean(value),detail});
  if (!value) {
    fs.writeFileSync(path.join(here, 'new_preparation_failure.json'),json({status:'NEW_PREPARATION_METADATA_COMPARISON_FAILED',checks}));
    throw Error(id);
  }
}
const files = {};
function put(name, text) {
  need('unique output ' + name, !Object.hasOwn(files,name));
  files[name]=text;
  const destination=path.join(out,name);
  fs.mkdirSync(path.dirname(destination),{recursive:true});
  fs.writeFileSync(destination,text);
}
const originalPin = key => pin(raw[key]);
const current = JSON.parse(raw['compile/plan.json']);
const inventory = JSON.parse(raw['compile/compile_source/harness/import_inventory.json']);
const inputs = JSON.parse(raw['compile/compile_source/harness/execution_inputs.json']);
const endpoints = JSON.parse(raw['compile/compile_source/harness/endpoint_plan.json']);
const requirements = JSON.parse(raw['compile/requirements.json']);
const compileManifest = JSON.parse(raw['compile/source_manifest.json']);
const donorManifest = JSON.parse(raw['donor/source_manifest.json']);
const prefix = retained.config.prefix;
const hostedPrefix = 'reproduction/actual196_native_lookup_pool_transport_41ada/hosted_first_official';
const root = '/workspace/scratch/41adaf5a294f';
const group = 'NativeLookupPoolTransport';
const mod = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.'+group;
const ns = 'Agent104.DFASafety.NativeCNF.'+group;
const d = 'native_lookup_pool_transport/first_compile';
const sourcePath = 'anchored_successor_normalization/native/lean/'+mod.replaceAll('.','/')+'.lean';
const targetPin = originalPin('compile/compile_source/NativeLookupPoolTransport.lean.txt');
const shortEndpoints = endpoints.endpoints.map(x=>x.slice(ns.length+1));
const compilePeer = originalPin('reference/accepted_pool_compile_operations_review.json');
const donorPeer = originalPin('reference/accepted_signed_operations_review.json');
const donorDecoderPeer = originalPin('reference/accepted_signed_decoder_review.json');
const activeNulls = {
  actual_compile_source_commit:null, actual_compile_run_id:null, actual_compile_job_id:null,
  actual_compile_attempt:null, actual_compile_artifact:null, actual_compile_custody_commit:null,
  actual_compile_custody_manifest:null, actual_compile_object:null, actual_compile_receipt:null,
  actual_compiled_only_report:null, actual_compile_log:null, actual_source_snapshot:null,
  actual_original_ready:null, actual_compile_protection_map:null,
  actual_independent_strict_review:null, actual_root_strict_adoption:null,
  actual_strict_selector_assertions:null, actual_original_intake_counters:null,
  actual_official_source_commit:null, actual_official_run_id:null, actual_official_job_id:null,
  actual_official_attempt:null, actual_official_receipt:null, actual_freeze_receipt:null,
  actual_official_decoder_binding:null
};
const configuration = {
  schema:'p196-native-lookup-pool-transport-first-official-prospective-configuration-v1',
  status:'SOURCE_ONLY_ACTUAL_POOL_COMPILE_AND_STRICT_EVIDENCE_UNBOUND',
  repository:retained.config.repo,preparation_prefix:prefix,future_hosted_prefix:hostedPrefix,
  accepted_recipe_commit:retained.config.donor_commit,accepted_recipe_prefix:retained.config.donor_prefix,
  accepted_recipe_review:{commit:'ceb9b4e046bbe7360e671386a04c66b9b87a3019',...donorPeer},
  source_preparation_commit:current.compile_preparation_commit,
  compile_operations_commit:retained.config.compile_commit,
  compile_operations_prefix:retained.config.compile_prefix,
  compile_operations_review:{commit:'74243d55663518278cb2f723d766458fd470ded5',...compilePeer},
  module:mod,group,namespace:ns,root,d,source:targetPin,source_path:sourcePath,
  object_path:sourcePath.replace(/\.lean$/,'.olean'),
  accepted_imports:inventory.modules.length,target_closure:inventory.modules.length+1,
  endpoint_count:endpoints.endpoints.length,endpoints:endpoints.endpoints,short_endpoints:shortEndpoints,
  direct_p196_imports:inventory.direct_p196_imports,
  prior_input_paths:inputs.protected_files.length,
  prospective_compile_protection_entries:inputs.protected_files.length+1,
  existing_payloads:Object.keys(requirements.contents).length,
  imported_physical_paths:2*inventory.modules.length,
  future_official_frozen_inputs:null,future_official_restoration_paths:null,
  future_official_distinct_payloads:null,future_official_checkout_payloads:null,
  future_official_checkout_tree:null,future_official_protection_keys:null,
  future_expected_plan:null,future_expected_wrapper:null,
  current_dependency_gate:current.actual_root_dependency_binding_commit,
  current_lookup_full_acceptance:current.actual_lookup_full_acceptance,
  source_api_review_sha256:current.source_api_review_sha256,
  genuine_strict_acceptance_bound:false,official_acceptance:false,
  preparation_source_only:true,execution_authorized:false,activation_owner:'Root',
  future_operations:{same_object_kernel_replays:1,fresh_imported_axiom_processes:1,
    ordered_endpoint_audits:4,target_recompiles:0,accepted_import_compiles:0,accepted_import_replays:0},
  ...activeNulls,P196:'UNRESOLVED'
};
need('target exact known source', targetPin.bytes===6763 && targetPin.sha256==='bbc2646384a63fa6433809b657691551a3b56ae4129c95e294178b0d5dc59959' && targetPin.git_blob==='32884fc9115771c4785d0ca0ecc64678369396e0');
need('actual target module and endpoints', inventory.module===mod && endpoints.module===mod && endpoints.endpoints.length===4 && shortEndpoints.every(x=>!x.includes('.')));
need('32 accepted imports and 33 closure', inventory.modules.length===32 && inventory.accepted_dependency_modules===32 && inventory.prospective_total_module_closure===33);
need('86 inputs and 85 exact payloads', inputs.protected_files.length===86 && requirements.destinations.length===86 && Object.keys(requirements.contents).length===85);
const sourceImports=raw['compile/compile_source/NativeLookupPoolTransport.lean.txt'].split('\n').filter(x=>x.startsWith('import ')).flatMap(x=>x.slice(7).split('--')[0].trim().split(/\s+/).filter(y=>y.startsWith('P196.')));
need('single direct import exact',json(sourceImports)===json(inventory.direct_p196_imports) && sourceImports.length===1 && sourceImports[0]==='P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeLookupClauseCapture');
const pairs={};
const byModule=new Map();
const restoreRows=[];
const destinations=new Map(requirements.destinations.map(x=>[x.path,x]));
const originalProtection=new Map(inputs.protected_files.map(x=>[x.path,x]));
for (const row of inventory.modules) {
  need('unique accepted module '+row.module,!byModule.has(row.module));
  byModule.set(row.module,row);
  pairs[row.module]={source:row.source_sha256,object:row.object_sha256};
  for (const kind of ['source','object']) {
    const full=root+'/'+row[kind], descriptor=destinations.get(full), protectedRow=originalProtection.get(full);
    need('exact accepted '+kind+' '+row.module,Boolean(descriptor)&&Boolean(protectedRow)&&descriptor.sha256===row[kind+'_sha256']&&descriptor.bytes===row[kind+'_bytes']&&protectedRow.sha256===descriptor.sha256&&protectedRow.bytes===descriptor.bytes);
    const locator=requirements.contents[descriptor.content_key];
    need('unchanged locator '+kind+' '+row.module,Boolean(locator)&&locator.sha256===descriptor.sha256&&locator.bytes===descriptor.bytes);
    restoreRows.push({module:row.module,role:kind,destination:descriptor,locator});
  }
}
const reachable=new Set(),todo=[...sourceImports];
while(todo.length){const name=todo.pop();if(reachable.has(name))continue;need('covered import '+name,byModule.has(name));reachable.add(name);todo.push(...byModule.get(name).direct_p196_imports);}
need('full exact dependency closure',reachable.size===32&&[...byModule.keys()].every(x=>reachable.has(x))&&!reachable.has(mod));
need('64 physical import bindings',restoreRows.length===64&&new Set(restoreRows.map(x=>x.destination.path)).size===64);
const closure={...pairs,[mod]:{source:targetPin.sha256,object:null}};
const knownFiles=Object.fromEntries(inputs.protected_files.map(x=>[x.path.slice(root.length+1),{sha256:x.sha256,bytes:x.bytes}]));
need('source not already protected',!Object.hasOwn(knownFiles,sourcePath));
knownFiles[sourcePath]={sha256:targetPin.sha256,bytes:targetPin.bytes};
const aliasMap=Object.fromEntries(restoreRows.map(x=>[x.destination.path,x.destination.sha256]));
const knownWrapperKeys={...Object.fromEntries(Object.entries(knownFiles).map(([k,v])=>[k,v.sha256])),...aliasMap};
need('prospective known protection mapping',Object.keys(knownFiles).length===87&&Object.keys(aliasMap).length===64&&Object.keys(knownWrapperKeys).length===151);
put('metadata/prospective_configuration.json',json(configuration));
put('metadata/accepted_import_restoration.json',json({schema:'p196-pool-first-official-existing-import-restoration-v1',status:'EXACT_CURRENT_ACCEPTED_LOCATORS_ONLY',parent_requirements:originalPin('compile/requirements.json'),paths:64,payloads:new Set(restoreRows.map(x=>x.destination.sha256)).size,rows:restoreRows,actual_restoration_calls:0,actual_target_object:null}));
put('metadata/prospective_protection_mapping.json',json({schema:'p196-pool-first-official-prospective-protection-mapping-v1',status:'PARTIAL_MAP_ACTUAL_COMPILE_EVIDENCE_PENDING',accepted_module_pins:pairs,prospective_closure:closure,original_inputs:inputs.protected_files,known_relative_files:knownFiles,absolute_import_aliases:aliasMap,known_wrapper_keys:knownWrapperKeys,known_relative_files_count:87,import_alias_count:64,known_wrapper_key_count:151,target_object:null,actual_compile_before:null,actual_compile_after:null,actual_official_total:null,remaining_metadata_and_actual_evidence_files:null,counts_are_not_actual_execution_receipts:true}));

const allDerivations=[], lateBindings=[];
const names=[
 ['native_signed_capture_semantics','native_lookup_pool_transport'],
 ['native-signed-capture-semantics','native-lookup-pool-transport'],
 ['NativeSignedCaptureSemantics','NativeLookupPoolTransport']
];
const knownStrings=[
 ['NATIVE_SIGNED_CAPTURE_SEMANTICS','NATIVE_LOOKUP_POOL_TRANSPORT'],
 ['SIGNED_CAPTURE','LOOKUP_POOL_TRANSPORT'],
 ['SignedCapture','PoolTransport'],
 ['native-signed-capture','native-lookup-pool-transport'],
 ['accepted_native_signed_capture_dependencies','accepted_native_lookup_pool_transport_dependencies'],
 ['a8ef2b36534cb3f9dcccf454d4a49dc51536fd586d26ef116c3ba4a11b3855f4',targetPin.sha256],
 ['92fc42afa1d09df11954765ca4ec20477a7737d7',retained.config.compile_commit],
 ['a16845309f771a4537a28e45476d4ca2ed13d48ecae0821eba7487630d7258f4',originalPin('compile/plan.json').sha256],
 ['551c1c7198097ebaab3254e234a9c8296f0f3cb0a5446a502d3b72a403c02343',current.dependency_guard_sha256],
 ['f202c9c7d2dd9030d5b70ebebaaf4fa0a4a426ea63837e3f1207844dd9025fee',current.execution_inputs_sha256],
 ['80dd5ee418e279088983e97d2b2459e38cece0b29b3f87c3aaaac8ee09c3c3d2',current.inventory_sha256],
 ['c5a3916660a6c36fda9e56807c315a67bbd032d18573d388e571f250fab8a38e',current.endpoint_plan_sha256],
 ['e28212391cd2c69e3fad650f33158914ce75de6ffe5bc24dd62709ae555ff73a',current.harness_sha256],
 ['5430d470e0430adeea8f235416367d8a540573b6b9a29af8c30df52ecf104bca',current.requirements_sha256],
 ['PASS_EXACT_ACCEPTED_NUMERIC_AND_LOOKUP_FULL_IMPORT_BINDING','PASS_EXACT_ACCEPTED_LOOKUP_FULL_IMPORT_BINDING'],
 ['["checked_capture_nonzero","signed_cnf_sat_iff","checked_acceptance_preserves_same_signed_assignment"]',JSON.stringify(shortEndpoints)],
 ['FULL_KERNEL_PASS_ONE_MODULE_THREE_ENDPOINTS','FULL_KERNEL_PASS_ONE_MODULE_FOUR_ENDPOINTS'],
 ['three endpoints','four endpoints']
];
const pendingStrings=[
 ['c50daed1f70c5768fedd335943ef8d28de1fa3f81a16595a47ac0e99a73c9c3d','__POOL_OBJECT_SHA256__','actual_compile_object.sha256'],
 ['49ad190aeccf544576d75afefea84a6d158cdc0a7dd98e2e71e3f7910203d1d9','__POOL_COMPILE_RECEIPT_SHA256__','actual_compile_receipt.sha256'],
 ['a7357cb770f41e608e695e3766b95e78d01b4121fa05c4186311385c57a69d6f','__POOL_COMPILED_REPORT_SHA256__','actual_compiled_only_report.sha256'],
 ['a88619f55f408d82c51e29bfe7fab2510bce3d2268e26d10ad7f8de668af73ac','__POOL_ORIGINAL_READY_SHA256__','actual_original_ready.sha256'],
 ['b29f49f5f25a56fa5006c018950a2674a78530af','__POOL_COMPILE_SOURCE_COMMIT__','actual_compile_source_commit'],
 ['c589b19d446583a1b3d14daa1481e20e39dd9902','__POOL_COMPILE_CUSTODY_COMMIT__','actual_compile_custody_commit'],
 ['2e9d1985198f463a965946050385ba93b4a2cec6ebc3eb96f2e64a3ac373c18a','__POOL_FINAL_FROZEN_INPUTS_SHA256__','final_frozen_inputs.sha256'],
 ['ad1f95235256d121ccac82584cb7bdce9d32f636430d359e405ee3c80de59620','__POOL_FINAL_PLAN_SEED_SHA256__','final_plan_seed.sha256'],
 ['71246b1dfc625f217695bb33ce4b12ae4e18b30673dd9c96bb313f0701248ee7','__POOL_FINAL_STRICT_BINDING_SHA256__','final_actual_compile_acceptance.sha256'],
 ['857630052ec1d928a18d4f306e74175e9bec290cc1710b2653b988435bffcb5b','__POOL_FINAL_HOSTED_PLAN_SHA256__','final_hosted_plan.sha256'],
 ['d4050993cebdca244955d4bb008ccc1666955d4c4673ce02270f2af72ab867bf','__POOL_FINAL_REQUIREMENTS_SHA256__','final_requirements.sha256'],
 ['4bfb6ba9c2bff3e1c176e960a79a08a906db3ca528d9f322fab144e7516307a4','__POOL_FINAL_CHECKOUT_INDEX_SHA256__','final_checkout_index.sha256'],
 ['4d6126247d13f8bd28c89156c1fab4668781e29a','__POOL_FINAL_CHECKOUT_TREE__','final_checkout_tree']
];
class Deriver {
 constructor(parentPath,targetPath){this.parentPath=parentPath;this.targetPath=targetPath;this.original=raw['donor/'+parentPath];need('retained donor '+parentPath,typeof this.original==='string');this.text=this.original;this.edits=[];}
 replace(from,to,reason,required=false){const count=this.text.split(from).length-1;if(required)need(this.targetPath+' consumed edit '+reason,count>0);if(!count)return;const positions=[];let cursor=0;while((cursor=this.text.indexOf(from,cursor))!==-1){positions.push(cursor);cursor+=from.length;}this.edits.push({from,to,count,positions_before:positions,reason});this.text=this.text.split(from).join(to);}
 number(from,to,reason){const pattern=new RegExp('\\b'+from+'\\b','g');const hits=[...this.text.matchAll(pattern)];for(const hit of hits.reverse()){const before=this.text.slice(0,hit.index),after=this.text.slice(hit.index+String(from).length);const lineStart=before.lastIndexOf('\n')+1;const endOffset=after.indexOf('\n');const lineEnd=endOffset<0?this.text.length:hit.index+String(from).length+endOffset;const line=this.text.slice(lineStart,lineEnd);const newLine=line.slice(0,hit.index-lineStart)+to+line.slice(hit.index-lineStart+String(from).length);this.replace(line,newLine,reason,true);}}
 finish(){let back=this.text;for(const e of [...this.edits].reverse()){const expectedStarts=e.positions_before.map((p,i)=>p+i*(e.to.length-e.from.length));for(let i=expectedStarts.length-1;i>=0;i--){const p=expectedStarts[i];need(this.targetPath+' inverse positional '+e.reason+' '+i,back.slice(p,p+e.to.length)===e.to);back=back.slice(0,p)+e.from+back.slice(p+e.to.length);}}need(this.targetPath+' exact inverse',back===this.original);put(this.targetPath,this.text);const derivative={schema:'p196-pool-first-official-exact-source-derivation-v1',parent_commit:retained.config.donor_commit,parent_path:retained.config.donor_prefix+'/'+this.parentPath,parent:pin(this.original),derived_path:this.targetPath,derived:pin(this.text),edits:this.edits,operations:this.edits.length,substitutions:this.edits.reduce((n,e)=>n+e.count,0),exact_forward:true,exact_inverse:true,source_only:true,subject_evaluations:0};put('derivations/'+this.targetPath+'.json',json(derivative));allDerivations.push(derivative);return this.text;}
}
function generic(x,counts=true){
 for(const [a,b] of names)x.replace(a,b,'literal target name');
 for(const [a,b] of knownStrings)x.replace(a,b,'exact current source/input binding');
 for(const [a,b,slot] of pendingStrings){const before=x.text;x.replace(a,b,'pending genuine binding '+slot);if(before!==x.text)lateBindings.push({path:x.targetPath,token:b,required_actual_field:slot,value:null});}
 if(counts){
  for(const [a,b] of [[201,'86'],[202,'87'],[90,'32'],[91,'33'],[13047,'6763'],[381,'247']])x.number(a,b,'exact known target boundary '+a);
  x.replace('len(existing) == 180','len(existing) == 64','exact imported-file alias count');
  x.replace("plan['official_plan_files'] + 180","plan['official_plan_files'] + 64",'exact imported-file alias count');
  for(const [a,b,slot] of [[236440,'__POOL_OBJECT_BYTES__','actual_compile_object.bytes'],[4013,'__POOL_ORIGINAL_READY_BYTES__','actual_original_ready.bytes'],[51969322318,'__POOL_COMPILE_RUN_ID__','actual_compile_run_id'],[160680345085,'__POOL_COMPILE_JOB_ID__','actual_compile_job_id'],[500,'__POOL_FINAL_FROZEN_INPUT_COUNT__','final_frozen_input_count'],[502,'__POOL_FINAL_RESTORATION_PATHS__','final_restoration_paths'],[368,'__POOL_FINAL_DISTINCT_PAYLOADS__','final_distinct_payloads'],[304,'__POOL_FINAL_CHECKOUT_COUNT__','final_checkout_count'],[22735833,'__POOL_FINAL_CHECKOUT_TOTAL_BYTES__','final_checkout_total_bytes'],[3154488,'__POOL_FINAL_CHECKOUT_MAXIMUM_BYTES__','final_checkout_maximum_bytes'],[55675,'__POOL_FINAL_CHECKOUT_INDEX_BYTES__','final_checkout_index.bytes']]){const before=x.text;x.number(a,b,'pending genuine binding '+slot);if(before!==x.text)lateBindings.push({path:x.targetPath,token:b,required_actual_field:slot,value:null});}
  for(const [a,b] of [["['endpoint_count'] == 3","['endpoint_count'] == 4"],["len(endpoint['endpoints']) == 3","len(endpoint['endpoints']) == 4"],["['fresh_endpoint_audits'] == 3","['fresh_endpoint_audits'] == 4"],["'endpoint_count': 3","'endpoint_count': 4"],["'endpoints': 3","'endpoints': 4"],["binding['attempt'] == 1","binding['attempt'] == __POOL_COMPILE_ATTEMPT__"],["report['run_attempt'] == 1","report['run_attempt'] == __POOL_COMPILE_ATTEMPT__"]])x.replace(a,b,'exact endpoint or pending attempt boundary');
  // Removing this direct-import expectation does not alter the 32 transitive rows.
  for(const spaces of [10,11])x.replace(",\n"+' '.repeat(spaces)+"'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'","",'single actual direct import');
 }
 return x;
}
const scope=generic(new Deriver('source_scope.py.inc','source_scope.py.inc.template')).finish();
const wrapper=generic(new Deriver('run_first_replay.py.template','run_first_replay.py.template')).finish();
need('exact embedded derived scope',wrapper.split(scope).length===2);
const freezerBuilder=generic(new Deriver('freeze_actual_plan.py','freeze_actual_plan.py.template'));
freezerBuilder.replace('3c3a050e958e81b9d5ecb24c5483b1b46d84674616def29fc9f06651d7481c2e',pin(wrapper).sha256,'exact new wrapper template');
freezerBuilder.replace('e33619dec02a19df0c982a158a3acd2e74b9adf95a2a62e3d6eca9f164059301',pin(scope).sha256,'exact new scope template');
freezerBuilder.finish();
generic(new Deriver('run_first_official.py','run_first_official.py.template')).finish();
generic(new Deriver('restore_inputs.py','restore_inputs.py.template')).finish();
const producerBuilder=new Deriver('print_retained_diagnostics.py','print_retained_diagnostics.py');
for(const [a,b] of names)producerBuilder.replace(a,b,'literal target name',true);
producerBuilder.finish();
const decoderBuilder=new Deriver('decoder/decode_owned_official_stdout.js','decoder/decode_owned_official_stdout.js');
for(const [a,b] of names)decoderBuilder.replace(a,b,'literal target name',true);
decoderBuilder.finish();
const workflowBuilder=new Deriver('workflow_draft.yml','workflow_draft.yml');
for(const [a,b] of names)workflowBuilder.replace(a,b,'literal target name',true);
workflowBuilder.finish();
for(const name of ['build_frozen_inputs.js','build_restoration.js','project_expected_plan.js'])generic(new Deriver('metadata/'+name,'metadata/'+name+'.template')).finish();

const copies={
 'reference/accepted_recipe_review.json':'reference/accepted_signed_operations_review.json',
 'reference/accepted_recipe_decoder_review.json':'reference/accepted_signed_decoder_review.json',
 'reference/accepted_compile_operations_review.json':'reference/accepted_pool_compile_operations_review.json',
 'reference/current_compile/requirements.json':'compile/requirements.json',
 'reference/current_compile/plan.json':'compile/plan.json',
 'reference/current_compile/source_manifest.json':'compile/source_manifest.json',
 'reference/current_compile/review_request.json':'compile/review_request.json',
 'reference/current_compile/checkout_payload_index.json':'compile/checkout_payload_index.json',
 'reference/current_compile/parent_source_inventory.json':'compile/history/parent_source_inventory.json',
 'reference/current_compile/print_retained_diagnostics.py':'compile/print_retained_diagnostics.py',
 'inputs/harness/import_inventory.json':'compile/compile_source/harness/import_inventory.json',
 'inputs/harness/execution_inputs.json':'compile/compile_source/harness/execution_inputs.json',
 'inputs/harness/endpoint_plan.json':'compile/compile_source/harness/endpoint_plan.json',
 'inputs/harness/compile_new_module.py':'compile/compile_source/harness/compile_new_module.py',
 'inputs/source_api_review.json':'compile/compile_source/independent_source_API_review.json',
 'inputs/NativeLookupPoolTransport.lean.txt':'compile/compile_source/NativeLookupPoolTransport.lean.txt',
 'replay_owned_module.py':'donor/replay_owned_module.py',
 'helpers/download_bootstrap_artifacts.py':'donor/helpers/download_bootstrap_artifacts.py',
 'helpers/restore_runtime_portable.py':'donor/helpers/restore_runtime_portable.py'
};
for(const [dest,key] of Object.entries(copies))put(dest,raw[key]);
for(const item of allDerivations)put('reference/accepted_recipe/'+item.parent_path.slice(retained.config.donor_prefix.length+1),raw['donor/'+item.parent_path.slice(retained.config.donor_prefix.length+1)]);
put('history/published_text_read_shape_assumption.json',json(retained.metadata_read_incident));
put('history/inverse_metadata_0001/build_preparation.mjs',fs.readFileSync(path.join(here,'history/inverse_metadata_0001/build_preparation.mjs'),'utf8'));
put('history/inverse_metadata_0001/incident.json',fs.readFileSync(path.join(here,'history/inverse_metadata_0001/incident.json'),'utf8'));

// Explicitly reconstruct only known plan fields. No prior actual object or receipt is inherited.
const seed={
 schema:'p196-native-lookup-pool-transport-first-official-plan-v1',
 status:'PROSPECTIVE_SEED_NOT_FROZEN_ACTUAL_COMPILE_EVIDENCE_REQUIRED',
 source_packet_commit:retained.config.compile_commit,source_packet_subdirectory:retained.config.compile_prefix,
 source_endpoint_plan_sha256:current.endpoint_plan_sha256,published_endpoint_plan_sha256:current.endpoint_plan_sha256,
 import_inventory_sha256:current.inventory_sha256,module_count:1,endpoint_count:4,
 modules:[{name:group,module:mod,namespace:ns,endpoints:shortEndpoints,source:sourcePath,source_sha256:targetPin.sha256,
 object:configuration.object_path,object_sha256:null,object_bytes:null,
 compile_receipt:d+'/compile_history/'+group+'/attempt_0001/receipt.json',compile_receipt_sha256:null,
 compile_log:d+'/compile_history/'+group+'/attempt_0001/compiler.log',compile_log_sha256:null,
 source_snapshot:d+'/compile_history/'+group+'/attempt_0001/source.lean.snapshot',
 compile_harness_sha256:current.harness_sha256}],
 files:{},accepted_module_pins:pairs,closures:{[group]:closure},accepted_import_module_count:32,
 accepted_imports_compiled:0,accepted_imports_replayed:0,source_recompile:false,
 compiler_sha256:current.runtime.compiler_sha256,checker_sha256:current.runtime.checker_sha256,
 per_step_seconds:1200,address_space_limit_bytes:8589934592,allowed_axioms:endpoints.allowed_axioms,
 original_compile_protection_count:87,original_protected_inputs:86,
 original_runtime_ready_path:d+'/hosted_runtime/NATIVE_RUNTIME_READY.json',
 fresh_official_runtime_destination:root+'/'+d+'/hosted_official_runtime',
 compiled_only_result_commit:null,compiled_only_source_commit:null,compiled_only_report_sha256:null,
 independent_compiled_only_review_commit:null,independent_compiled_only_review_sha256:null,
 root_compiled_only_adoption_commit:null,root_compiled_only_adoption_sha256:null,
 original_compile_run:null,original_compile_job:null,original_compile_attempt:null,
 original_compile_artifact:null,original_compile_archive_sha256:null,
 original_compile_archive_downloaded:null,original_evidence_custody:null,
 original_compile_custody_manifest_sha256:null,original_stdout_sha256:null,original_runtime_ready_sha256:null,
 current_source_compiler_invocations:null,global_target_compiler_invocations:null,
 actual_strict_acceptance_bound:false,independent_support_package_complete:null,
 historical_unpublished_support_bodies_unavailable:null,official_acceptance:false,
 execution_authorized:false,P196:'UNRESOLVED'
};
put('plan_seed.prospective.json',json(seed));
put('actual_compile_acceptance.prospective.json',json({
 schema:'p196-native-lookup-pool-transport-actual-compile-acceptance-binding-v1',
 status:'UNBOUND_REQUIRES_GENUINE_ROOT_AND_INDEPENDENT_STRICT_ACCEPTANCE',
 prepared_source_commit:retained.config.compile_commit,module:mod,source_sha256:targetPin.sha256,
 source_bytes:targetPin.bytes,accepted_dependencies:32,closure_modules:33,
 source_commit:null,run_id:null,job_id:null,attempt:null,custody_commit:null,
 object_sha256:null,object_bytes:null,compile_receipt_sha256:null,compiled_report_sha256:null,
 original_log_and_decoder_closed:null,original_artifact_acquisitions:null,
 independent_acceptance:null,root_adoption:null,selector_assertions:null,source_only:true,
 execution_authorized:false,actual_evidence_inferred_from_preparation:false
}));
const finalStatus='PASS_NATIVE_LOOKUP_POOL_TRANSPORT_FIRST_REPLAY_SOURCE_REVIEW';
const hostedStatus='PASS_NATIVE_LOOKUP_POOL_TRANSPORT_HOSTED_FIRST_OFFICIAL_PACKET';
const dispatchFields=['hosted_plan_sha256','coordinator_sha256','source_manifest_sha256','restorer_sha256','requirements_sha256','harness_sha256','execution_inputs_sha256','workflow_sha256','freezer_sha256','plan_sha256','wrapper_sha256','helper_sha256','object_sha256','compile_receipt_sha256'];
put('hosted_plan.prospective.json',json({
 schema:'p196-native-lookup-pool-transport-hosted-first-official-plan-v1',
 status:'PROSPECTIVE_SOURCE_ONLY_NO_ACTUAL_COMPILE_OR_STRICT_BINDING',
 repository:retained.config.repo,package:hostedPrefix,
 branch:'research/41ada-native-lookup-pool-transport-first-official',
 workflow_path:'.github/workflows/research-41ada-native-lookup-pool-transport-first-official.yml',
 workflow_sha256:pin(files['workflow_draft.yml']).sha256,module:mod,module_count:1,endpoint_count:4,
 endpoints:endpoints.endpoints,source_sha256:targetPin.sha256,source_bytes:targetPin.bytes,
 compile_preparation_commit:retained.config.compile_commit,parent_source_prefix:retained.config.compile_prefix,
 parent_source_files:compileManifest.files.length+2,
 required_review_status:finalStatus,required_hosted_review_status:hostedStatus,
 dispatch_schema:'p196-native-lookup-pool-transport-first-official-dispatch-v1',
 dispatch_mode:'FIRST_SAME_OBJECT_OFFICIAL_REPLAY_ONLY',dispatch_digest_fields:dispatchFields,
 original_protected_paths:86,original_compile_protection_entries:87,accepted_dependencies:32,target_closure:33,
 harness_sha256:current.harness_sha256,execution_inputs_sha256:current.execution_inputs_sha256,
 inventory_sha256:current.inventory_sha256,endpoint_plan_sha256:current.endpoint_plan_sha256,
 helper_sha256:pin(files['replay_owned_module.py']).sha256,
 object_sha256:null,object_bytes:null,compile_receipt_sha256:null,compiled_report_sha256:null,
 official_plan_sha256:null,wrapper_sha256:null,freezer_sha256:null,
 requirements_sha256:null,restorer_sha256:null,frozen_input_inventory_sha256:null,
 protected_paths:null,official_plan_files:null,actual_official_expected_protection_entries:null,
 distinct_payloads:null,checkout_payload_index_sha256:null,checkout_payload_tree:null,checkout_payload_count:null,
 actual_strict_acceptance_bound:false,original_runtime_ready:null,original_compile_source:null,
 original_compile_run:null,original_compile_job:null,original_compile_attempt:null,
 root_actual_strict_adoption_commit:null,independent_actual_strict_review_commit:null,
 per_stage_timeout_seconds:1200,official_wrapper_outer_timeout_seconds:2460,
 restoration_timeout_seconds:1800,address_space_limit_bytes:8589934592,lean_threads:1,
 official_wrapper_invocation_limit:1,source_recompiles:0,old_import_compiles:0,old_proof_replays:0,
 diagnostic_printer_sha256:pin(files['print_retained_diagnostics.py']).sha256,
 diagnostic_decoder_source_sha256:pin(files['decoder/decode_owned_official_stdout.js']).sha256,
 diagnostic_decoder_peer_commit:null,actual_official_decoder_binding:null,
 current_actual_source_run_job:null,execution_authorized:false,activation_owner:'Root',P196:'UNRESOLVED'
}));
const decoderPin=pin(files['decoder/decode_owned_official_stdout.js']),producerPin=pin(files['print_retained_diagnostics.py']);
let donorContractText=raw['donor/decoder/decoder_contract.json'];
for(const [a,b] of names)donorContractText=donorContractText.split(a).join(b);
const donorContract=JSON.parse(donorContractText);
const decoderContract={
 schema:'p196-native-lookup-pool-transport-owned-first-official-decoder-contract-v1',
 status:'SOURCE_ONLY_UNEXECUTED_INDEPENDENT_REVIEW_PENDING',
 function:'decodeNativeLookupPoolTransportOwnedOfficialDiagnostics',
 protocol:'p196-native-lookup-pool-transport-owned-first-official-stage-stdout-v1',
 accepted_parent:{source_commit:retained.config.donor_commit,source:originalPin('donor/decoder/decode_owned_official_stdout.js'),
 review:{commit:'ceb9b4e046bbe7360e671386a04c66b9b87a3019',...donorDecoderPeer}},
 decoder:decoderPin,producer:producerPin,fixed_roles:donorContract.fixed_roles,
 maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
 maximum_input_utf8_bytes:67108864,unpaired_utf16_surrogates_refused:true,
 complete_input_bound_before_split_and_json:true,
 original_log_acquisition_limit:1,decoder_invocation_limit:1,proof_acceptance:false,
 original_proof_stage_status:'NOT_INFERRED',decoder_source_evaluations:0,decoder_invocations:0,original_log_reads:0,
 preparation_prefix:prefix,future_hosted_prefix:hostedPrefix,prepared_compile_source_commit:retained.config.compile_commit,
 known_target_scope:{module:mod,namespace:ns,source:targetPin,accepted_dependencies:32,target_closure:33,endpoints:endpoints.endpoints},
 original_compiled_evidence:null,genuine_strict_acceptance_bound:false,
 current_actual_compile_source_run_job:null,original_compile_intake_counters:null,
 actual_official_source_commit:null,actual_official_run_id:null,actual_official_job_id:null,actual_official_attempt:null,
 actual_official_log_sha256:null,actual_official_log_bytes:null,actual_decoder_binding:null,
 prepared_final_operations_commit:null,prepared_final_operations_request_sha256:null,
 prepared_final_operations_manifest_sha256:null,prepared_final_operations_plan_sha256:null,
 independent_decoder_review:null,current_final_source_binding_required:true,
 original_official_binding_must_be_distinct_from_compile_binding:true,
 decoder_source_is_not_compile_or_proof_acceptance:true,activation_authorized:false,P196:'UNRESOLVED'
};
put('decoder/decoder_contract.json',json(decoderContract));
put('stdout_export_contract.json',json({...decoderContract,schema:'p196-native-lookup-pool-transport-owned-first-official-export-contract-v1',status:'SOURCE_ONLY_25_FIXED_ROLES_INDEPENDENT_REVIEW_PENDING'}));
const budget=JSON.parse(raw['donor/export_budget.json']);
budget.schema='p196-native-lookup-pool-transport-first-official-export-budget-v1';
put('export_budget.json',json(budget));
put('decoder/review_request.json',json({
 schema:'p196-native-lookup-pool-transport-first-official-decoder-source-review-request-v1',
 status:'INDEPENDENT_SOURCE_REVIEW_REQUIRED_ACTUAL_BINDING_PENDING',
 required_status:'PASS_NATIVE_LOOKUP_POOL_TRANSPORT_FIRST_OFFICIAL_DECODER_SOURCE_REVIEW',
 decoder:decoderPin,producer:producerPin,contract:pin(files['decoder/decoder_contract.json']),
 parent_commit:retained.config.donor_commit,parent_review_commit:'ceb9b4e046bbe7360e671386a04c66b9b87a3019',
 required_fields:{module:mod,accepted_dependencies:32,target_closure:33,endpoint_count:4,
 fixed_role_count:25,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
 maximum_input_utf8_bytes:67108864,complete_input_bound_before_split_and_json:true,
 helpers_unchanged:true,literal_name_derivative_only:true,source_only:true,
 current_final_operations_binding_pending:true,actual_compile_binding:null,
 actual_official_source_run_job_binding:null,execution_authorized:false,
 decoder_invocations:0,subject_calls:0,original_intake_calls:0},
 allowed_operations:['Exact source text, derivation, protocol, bound and metadata comparisons.'],
 forbidden_operations:['No decoder evaluation, fixture, original intake, compiler, proof, runtime or activation.']
}));
const actualTokenNames=new Set();
for(const [name,body] of Object.entries(files).filter(([name])=>name.endsWith('.template'))){
 for(const token of new Set(body.match(/__POOL_[A-Z0-9_]+__/g)||[]))actualTokenNames.add(token);
}
put('binding_obligations.json',json({
 schema:'p196-native-lookup-pool-transport-first-official-unbound-obligations-v1',
 status:'INERT_SOURCE_PREPARATION_NOT_AN_ACTIVATION_PACKET',
 module:mod,source:targetPin,actual_bindings:activeNulls,
 known_source_and_import_scope:{accepted_imports:32,target_closure:33,endpoints:endpoints.endpoints,
 prior_inputs:86,expected_compile_protections:87,unchanged_import_files:64},
 template_tokens:[...actualTokenNames].sort().map(token=>({token,value:null})),
 token_provenance:lateBindings,
 final_requirements:[
 'Root supplies genuine original compile custody, exact object and receipt bytes, compiler log, report, source snapshot and READY record.',
 'Independently accepted original strict review and current Root strict adoption are bound with their actual literal selector schemas.',
 'Every original 86-input protection and sole target source is matched to the genuine 87-entry before/after compile maps.',
 'The complete retained original evidence-role inventory determines final restoration locators, protected paths, payload counts and checkout tree.',
 'Only after actual gates exist, create exact final expected plan and wrapper; bind all 14 dispatch digests and one shared review status.',
 'Independent operations and decoder source reviews plus a distinct actual official source/run/job/log binding precede Root intake.',
 'Retain both top-level bootstrap helper aliases and all accepted dependency source/object locators unchanged.'
 ],
 required_shared_wrapper_and_coordinator_review_status:finalStatus,
 required_hosted_review_status:hostedStatus,
 no_expected_actual_output_fabricated:true,no_prior_donor_actual_identity_reused:true,
 source_compiler_calls:0,accepted_validator_replays:0,proof_calls:0,decoder_calls:0,
 original_calls:0,ref_mutations:0,execution_authorized:false,activation_owner:'Root',P196:'UNRESOLVED'
}));
const functionSpans=[];
function pythonSpans(body){const lines=body.split('\n'),starts=[];lines.forEach((line,i)=>{if(/^(?:async )?def [A-Za-z_]\w*\(/.test(line))starts.push(i);});return starts.map((start,i)=>({name:lines[start].match(/def ([A-Za-z_]\w*)/)[1],text:lines.slice(start,starts[i+1]??lines.length).join('\n')}));}
for(const derivative of allDerivations.filter(x=>/\.py(?:\.template)?$/.test(x.derived_path))){
 const parent=raw['donor/'+derivative.parent_path.slice(retained.config.donor_prefix.length+1)];
 const next=files[derivative.derived_path],prevMap=new Map(pythonSpans(parent).map(x=>[x.name,x.text]));
 for(const fn of pythonSpans(next)){if(prevMap.get(fn.name)===fn.text)functionSpans.push({path:derivative.derived_path,function:fn.name,...pin(fn.text)});}
}
put('unchanged_function_spans.json',json({schema:'p196-pool-first-official-unchanged-function-spans-v1',comparison:'Exact text slices only; no Python or AST execution.',count:functionSpans.length,spans:functionSpans}));
put('derivation.json',json({schema:'p196-pool-first-official-source-derivations-v1',parent_commit:retained.config.donor_commit,
 programs:allDerivations.length,operations:allDerivations.reduce((n,x)=>n+x.operations,0),
 substitutions:allDerivations.reduce((n,x)=>n+x.substitutions,0),records:allDerivations.map(x=>({path:x.derived_path,parent:x.parent,derived:x.derived,operations:x.operations,substitutions:x.substitutions})),
 exact_forward_and_inverse:true,unchanged_function_spans:functionSpans.length,subject_calls:0}));
const wrapperStatus=files['run_first_replay.py.template'].match(/review\['status'\] == '([^']+)'/)[1];
need('shared final review status',wrapperStatus===finalStatus && files['run_first_official.py.template'].includes("review['status'] == plan['required_review_status']")&&JSON.parse(files['hosted_plan.prospective.json']).required_review_status===finalStatus);
for(const name of ['source_scope.py.inc.template','freeze_actual_plan.py.template','run_first_official.py.template']){
 need(name+' no stale Numeric direct import',!files[name].includes('P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactNumericClause'));
}
need('helper qualified audit namespace',files['run_first_replay.py.template'].includes("'NativeCNF.NativeLookupPoolTransport'") && files['run_first_replay.py.template'].includes("helper.NS = 'P196.FoldedDFAMonitor.NativeEncodingCompleteness.'"));
need('four exact ordered endpoint names',shortEndpoints.map(x=>ns+'.'+x).every((x,i)=>x===endpoints.endpoints[i]));
need('twenty-five protocol roles',decoderContract.fixed_roles.length===25 && new Set(decoderContract.fixed_roles.map(x=>x.role)).size===25&&new Set(decoderContract.fixed_roles.map(x=>x.path)).size===25);
need('decoder UTF8 boundary precedes split',files['decoder/decode_owned_official_stdout.js'].includes('67108864') && files['decoder/decode_owned_official_stdout.js'].indexOf('67108864')<files['decoder/decode_owned_official_stdout.js'].indexOf("log.split"));
need('unbound actual official identity',Object.values(activeNulls).every(x=>x===null));
need('untouched original import map',Object.keys(pairs).length===32&&json(inputs.protected_files)===json(JSON.parse(raw['compile/compile_source/harness/execution_inputs.json']).protected_files));
const metadataReport={schema:'p196-pool-first-official-new-metadata-comparisons-v1',
 status:'PASS_NEW_PROSPECTIVE_SOURCE_COMPARISONS',scope:'Only new derivative and metadata comparisons; no earlier validator replay.',
 comparisons:checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
 subject_calls:0,compiler_calls:0,decoder_calls:0,fixture_calls:0,proof_calls:0,
 old_validator_replays:0,original_intake_calls:0,actual_compile_acceptance:false};
put('validation/new_metadata_comparisons.json',json(metadataReport));
put('README.md',
 '# NativeLookupPoolTransport first official source preparation\n\n'+
 'This is inert prospective source. It preserves the unchanged 6,763-byte target, the exact 32 accepted source/object pairs, all 86 prior input protections, and four ordered public endpoint names. It does not assert a target object, compiler receipt, run, READY record, independent strict acceptance, or Root strict adoption.\n\n'+
 'The source templates derive exactly from accepted SignedCapture first-official source 8f781736a876a3dd0377109e664a074ec4bae068. The planned next stage contains one same-object kernel replay and one fresh imported axiom process with four queries, with zero target or dependency recompilations. The old direct-import donor element is absent; the transitive 32-row dependency inventory is unchanged.\n\n'+
 'The 25-role producer and decoder are literal-name derivatives. Their 4 MiB per-file, 16 MiB aggregate, 3,072-byte chunk, and 64 MiB UTF-8 input bounds are retained. Decoder source review, final operations binding, and actual official source/run/job/log binding remain required. Neither program was evaluated.\n\n'+
 'Known protection mapping: 87 relative source/input entries and 64 absolute import aliases yield 151 known keys. The actual object, original diagnostic evidence, final metadata files and checkout locators must be added from genuine accepted custody before the complete restoration and protection counts can be frozen. No final counts are inferred from the donor.\n\n'+
 'The files ending .template and workflow_draft.yml are not activated. Every __POOL_*__ placeholder requires a genuine source-bound value and a separate final review. Both bootstrap helper aliases are present unchanged. Root alone owns execution and original evidence intake. P196 remains unresolved.\n');
const manifestRows=Object.entries(files).map(([name,body])=>({path:name,...pin(body)})).sort((a,b)=>a.path.localeCompare(b.path));
const manifest={schema:'p196-pool-first-official-preparation-source-manifest-v1',
 status:'INERT_PROSPECTIVE_SOURCE_REVIEW_PENDING_ACTUAL_COMPILE_UNBOUND',
 module:mod,source:targetPin,accepted_imports:32,target_closure:33,endpoint_count:4,
 prior_input_paths:86,prospective_compile_protections:87,known_wrapper_keys:151,
 actual_pool_compile_acceptance:null,actual_official_acceptance:null,
 files:manifestRows,source_only:true,execution_authorized:false,activation_owner:'Root'};
put('source_manifest.json',json(manifest));
put('review_request.json',json({
 schema:'p196-pool-first-official-preparation-source-review-request-v1',
 status:'PROSPECTIVE_SOURCE_REVIEW_ONLY_FINAL_ACTUAL_BINDING_PENDING',
 prefix,source_manifest:pin(files['source_manifest.json']),required_status:'PASS_NATIVE_LOOKUP_POOL_TRANSPORT_FIRST_OFFICIAL_PREPARATION_SOURCE',
 required_fields:{module:mod,source_sha256:targetPin.sha256,source_bytes:6763,accepted_dependencies:32,target_closure:33,
 endpoint_count:4,endpoints:endpoints.endpoints,prior_input_paths:86,prospective_compile_protection_entries:87,
 imported_physical_paths:64,known_relative_protection_entries:87,known_absolute_import_aliases:64,
 known_wrapper_keys:151,actual_complete_official_protection_count:null,
 exact_source_derivatives:allDerivations.length,exact_forward_and_inverse:true,
 final_shared_review_status:finalStatus,future_same_object_kernel_replays:1,
 future_imported_axiom_processes:1,future_ordered_endpoint_audits:4,
 target_recompiles:0,accepted_import_compiles:0,accepted_import_replays:0,
 source_only:true,genuine_target_compile_observed:false,genuine_strict_acceptance_bound:false,
 actual_target_object:null,actual_compile_receipt:null,actual_compiler_source_run_job:null,
 actual_root_strict_adoption:null,execution_authorized:false,source_evaluations:0,decoder_invocations:0,
 original_intake_calls:0,accepted_validator_replays:0},
 current_target_compile_source:retained.config.compile_commit,
 accepted_compile_operations_review:{commit:'74243d55663518278cb2f723d766458fd470ded5',...compilePeer},
 accepted_recipe:{commit:retained.config.donor_commit,prefix:retained.config.donor_prefix,
 operations_review:{commit:'ceb9b4e046bbe7360e671386a04c66b9b87a3019',...donorPeer}},
 decoder_source:decoderPin,producer_source:producerPin,decoder_contract:pin(files['decoder/decoder_contract.json']),
 required_later_final_status:finalStatus,required_later_hosted_status:hostedStatus,
 allowed_operations:['Published raw identity, text derivation, schema, scope and new metadata comparisons.'],
 forbidden_operations:['No wrapper, freezer, coordinator, restorer, decoder, fixture, compiler, Lean, runtime, proof, original acquisition, ref or activation call.'],
 actual_bindings:activeNulls,P196:'UNRESOLVED'
}));
const allRows=Object.entries(files).map(([name,body])=>({path:name,...pin(body)})).sort((a,b)=>a.path.localeCompare(b.path));
fs.writeFileSync(path.join(here,'publication_inputs.json'),json({schema:'p196-pool-first-official-prospective-publication-inputs-v1',prefix,parent_commit:retained.config.compile_commit,parent_root_tree:'cd95502d2988cfd656f9068349ba60b489c3a4eb',rows:allRows,new_metadata_checks:metadataReport.passed,derivations:allDerivations.length,actual_evidence_pending:true}));
console.log(json({status:'INERT_SOURCE_PREPARATION_WRITTEN',path:out,files:allRows.length,metadata_checks:metadataReport.passed,derivations:allDerivations.length,operations:allDerivations.reduce((n,x)=>n+x.operations,0),substitutions:allDerivations.reduce((n,x)=>n+x.substitutions,0),request:pin(files['review_request.json']),manifest:pin(files['source_manifest.json']),producer:producerPin,decoder:decoderPin}));
