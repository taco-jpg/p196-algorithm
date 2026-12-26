import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const ROOT='/workspace/scratch/41adaf5a294f';
const P=ROOT+'/cache_checkout_total2_official_preparation/packet';
const donor=ROOT+'/pool_transport_official_preparation/packet/metadata';
const manifest=JSON.parse(fs.readFileSync(ROOT+'/cache_checkout_total2_official_preparation/reference/pool_final_official/source_manifest.json','utf8'));
const pin=s=>{const b=Buffer.from(s);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const write=(p,s)=>{fs.mkdirSync(path.dirname(P+'/'+p),{recursive:true});fs.writeFileSync(P+'/'+p,s)};
const save=(p,v)=>write(p,JSON.stringify(v,null,2)+'\n');
const specs=[
  ['build_frozen_inputs.js.template',[
    ['buildPoolTransportFrozenInputs','buildCacheTraceCheckoutTotal2FrozenInputs',1],
    ['original_86_input','original_90_input',1],
    ['original_input_count:86','original_input_count:90',1],
    ['original_compile_protection_count:87','original_compile_protection_count:91',1],
    ['/official_gate/','/checkout_total2_official_gate/',1],
    ['/hosted_official_runtime/','/hosted_checkout_total2_official_runtime/',1],
    ['p196-native-lookup-pool-transport','p196-native-acceptance-cache-trace-checkout-total2',1]
  ]],
  ['build_restoration.js.template',[
    ['buildPoolTransportRestorationMetadata','buildCacheTraceCheckoutTotal2RestorationMetadata',1],
    ['p196-native-lookup-pool-transport','p196-native-acceptance-cache-trace-checkout-total2',1],
    ['/hosted_official_runtime','/hosted_checkout_total2_official_runtime',1],
    ['new_target_compile_ordinal:1,changed_source_compile_ordinal:null,prior_original_compiler_calls:0',
     'new_target_compile_ordinal:C.global_target_compiler_invocations,changed_source_compile_ordinal:C.current_source_compiler_invocations,prior_original_compiler_calls:C.prior_original_compiler_calls',1],
    ['current_source_compiler_invocations:1,global_target_compiler_invocations:1',
     'current_source_compiler_invocations:C.current_source_compiler_invocations,global_target_compiler_invocations:C.global_target_compiler_invocations',1],
    [' const old=JSON.parse(F["original_hosted_compile_source/requirements.json"])',
     ' if(C.actual_strict_acceptance_bound!==true||C.original_intake_closed!==true||!Number.isSafeInteger(C.current_source_compiler_invocations)||C.current_source_compiler_invocations!==1||!Number.isSafeInteger(C.prior_original_compiler_calls)||C.prior_original_compiler_calls<0||!Number.isSafeInteger(C.global_target_compiler_invocations)||C.global_target_compiler_invocations!==C.prior_original_compiler_calls+C.current_source_compiler_invocations)throw Error("Genuine current strict receipt and exact retained compiler history required");\n const old=JSON.parse(F["original_hosted_compile_source/requirements.json"])',1]
  ]],
  ['project_expected_plan.js.template',[
    ['projectPoolTransportExpectedOfficial','projectCacheTraceCheckoutTotal2ExpectedOfficial',1],
    ['/official_gate/','/checkout_total2_official_gate/',1]
  ]]
];
const checks=[],records=[];
function eq(id,a,b){checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),observed:a,expected:b});}
for(const [name,changes]of specs){
  const s=fs.readFileSync(donor+'/'+name,'utf8');const expected=manifest.files.find(x=>x.path==='history/accepted_preparation/metadata/'+name);
  eq('exact_retained_donor_'+name,pin(s),{bytes:expected.bytes,sha256:expected.sha256,git_blob:expected.git_blob});
  write('reference/pool_prepared_metadata/'+name,s);let t=s;const edits=[];
  for(const [from,to,count]of changes){const positions=[];for(let p=t.indexOf(from);p>=0;p=t.indexOf(from,p+from.length))positions.push(p);eq('edit_count_'+name+'_'+edits.length,positions.length,count);if(positions.length!==count)throw Error('Source-only helper edit count');const before=pin(t);t=t.split(from).join(to);edits.push({from,to,count,positions_before:positions,before,after:pin(t)});}
  let inverse=t;for(const e of [...edits].reverse())for(let i=e.positions_before.length-1;i>=0;i--){const at=e.positions_before[i]+i*(e.to.length-e.from.length);if(inverse.slice(at,at+e.to.length)!==e.to)throw Error('Helper inverse');inverse=inverse.slice(0,at)+e.from+inverse.slice(at+e.to.length);}
  eq('exact_inverse_'+name,inverse===s,true);
  const file='metadata/'+name;write(file,t);const r={schema:'p196-cache-official-final-data-helper-derivation-v1',accepted_parent_commit:'4c62c006579d367c75eece9fa28933655b00f4af',parent_path:expected.path,parent:pin(s),derived_path:file,derived:pin(t),operations:edits.length,substitutions:edits.reduce((n,e)=>n+e.count,0),edits,forward_inverse:true,helper_invocations:0,source_only:true};records.push(r);save('derivations/'+file.replaceAll('/','__')+'.json',r);
}
const frozen=fs.readFileSync(P+'/metadata/build_frozen_inputs.js.template','utf8');
const restore=fs.readFileSync(P+'/metadata/build_restoration.js.template','utf8');
const projection=fs.readFileSync(P+'/metadata/project_expected_plan.js.template','utf8');
for(const [id,s,t]of [
  ['retain_original_row_conflict_guard',restore,'Original restoration row changed'],
  ['retain_original_payload_conflict_guard',restore,'Original payload locator changed'],
  ['retain_old_checkout_identity',restore,'Old checkout row '],
  ['full_pair_map_stays_additive',frozen,'input conflict '],
  ['same_original_source',frozen,'genuine_compiled_source'],
  ['same_original_object',frozen,'genuine_compiled_object'],
  ['final_map_excludes_fresh_runtime',frozen,'/hosted_checkout_total2_official_runtime/'],
  ['same_actual_history_required',restore,'C.global_target_compiler_invocations!==C.prior_original_compiler_calls+C.current_source_compiler_invocations'],
  ['exact_expected_template_slot',projection,'template.split("__ACTUAL_PLAN_SHA__").length!==2'],
  ['projection_is_not_freezer',projection,'freezer_calls:0,wrapper_calls:0']
])eq(id,s.includes(t),true);
save('metadata/final_binding_input_schema.json',{
  schema:'p196-cache-checkout-total2-future-actual-data-binding-interface-v1',
  status:'SOURCE_ONLY_NO_ACTUAL_INPUT_ASSIGNED_OR_HELPER_INVOKED',
  functions:records.map(x=>({path:x.derived_path,...x.derived})),
  source_fixture_map:'F maps exact packet-relative source/JSON paths to retained raw strings; no receipt-supplied paths are opened.',
  descriptor_map:'A maps those same exact paths to Git/SHA/byte descriptors; original_path is permitted only after independent binding to Root custody.',
  known_payload_map:'known maps exact SHA256 to a genuine existing or newly published Git blob descriptor, never a guessed locator.',
  current_configuration_required:{root:'/workspace/scratch/41adaf5a294f',d:'native_acceptance_cache_trace/elaboration_repair1_compile',module:'P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeAcceptanceCacheTrace',group:'NativeAcceptanceCacheTrace',source_bytes:19540,source_sha256:'aa5bd3cb33f0d76e14697706fe5b1be9377ad5b063e15b23e34928fc36cd0964',dependencies:34,closure:35,original_inputs:90,actual_compile_inputs:91,actual_strict_acceptance_bound:null,original_intake_closed:null,current_source_compiler_invocations:null,prior_original_compiler_calls:null,global_target_compiler_invocations:null,object_sha256:null,object_bytes:null,receipt_sha256:null,ready_sha256:null,ready_bytes:null,original_source:null,original_run:null,original_job:null,original_artifact:null,custody_commit:null},
  final_map_must_add_top_level_bootstrap_aliases:['download_bootstrap_artifacts.py','restore_runtime_portable.py'],
  final_checks_required:['every 90 original destination and payload locator retained verbatim','91 actual compile protection map equals expected source projection','exact 34 source/object pairs and 35 complete closure','checkout integer count/sum/max/index bytes/origin/tree equal the final index and every executable gate','same original object magic/bytes/SHA/Git and no compile command added','all actual evidence descriptors and literal strict selectors match current published JSON','exact expected plan/wrapper text with two freezer self-input rows','68 absolute imported alias keys and exact normalized map','all 25 canonical diagnostic roles and complete success byte budget'],
  F:null,A:null,known:null,actual_input:null,source_only:true,execution_authorized:false,helper_invocations:0,subject_calls:0,original_calls:0});
save('validation/new_data_helper_source_checks.json',{schema:'p196-cache-official-data-helper-new-source-checks-v1',checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,retained_source_checks:499,retained_source_checks_replayed:0,helper_invocations:0,source_only:true});
save('metadata/final_data_helper_summary.json',{schema:'p196-cache-official-final-data-helper-source-summary-v1',programs:3,operations:records.reduce((n,r)=>n+r.operations,0),substitutions:records.reduce((n,r)=>n+r.substitutions,0),records:records.map(({edits,...r})=>r),source_only:true,helper_invocations:0});
console.log(JSON.stringify({status:'THREE_FINAL_BINDING_HELPERS_PREPARED_NOT_INVOKED',checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,helper_invocations:0,actual_input:null}));
