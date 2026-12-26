// New local data binding only. No subject, decoder, primary, compiler, or old validator is loaded.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

const root='/workspace/scratch/41adaf5a294f';
const base=path.join(root,'cache_checkout_total2_official_preparation');
const packet=path.join(base,'packet');
const original=path.join(root,'cache_trace_checkout_total_repair2/original52021953476');
const out=path.join(packet,'metadata/observed_original_0001');
const history=path.join(packet,'history/observed_original_0001');
if(fs.existsSync(path.join(out,'comparison_result.json')))throw Error('Already completed; never replay this binding');
fs.mkdirSync(out,{recursive:true});
fs.mkdirSync(history,{recursive:true});
const raw=p=>fs.readFileSync(p);
const json=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const pin=b=>({bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')});
const write=(p,v)=>{fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,JSON.stringify(v,null,2)+'\n',{flag:'wx'});};
const checks=[];
const eq=(name,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({name,pass,actual:a,expected:b});if(!pass)throw Error(name);};
const saveChecks=()=>write(path.join(out,'comparison_result.json'),{schema:'p196-cache-official-observed-original-data-binding-comparisons-v1',status:checks.every(x=>x.pass)?'PASS_NEW_OBSERVED_DATA_BINDINGS_STRICT_ACCEPTANCE_PENDING':'BLOCKED',checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,subject_calls:0,original_calls:0,decoder_calls:0,primary_calls:0,old_validator_calls:0,proof_calls:0,execution_authorized:false});

try {
 const manifest=json(path.join(original,'raw_files_manifest.json'));
 const cfg=json(path.join(packet,'metadata/prospective_configuration.json'));
 const expected=json(path.join(packet,'known_original_protections.json'));
 const sourcePlan=json(path.join(packet,'reference/current_compile/plan.json'));
 const seed=json(path.join(packet,'plan_seed.prospective.json'));
 const actualInput=json(path.join(original,'primary_actual_input.json'));
 const decoderIntent=json(path.join(original,'decoder_intent.json'));
 const rows={};
 eq('twenty published raw roles',manifest.files.length,20);
 eq('one original acquisition',manifest.original_requests,1);
 eq('one already completed decoder',manifest.decoder_invocations,1);
 eq('raw materialization is not proof acceptance',manifest.proof_acceptance,false);
 for(const row of manifest.files){
  if(rows[row.role])throw Error('duplicate role');
  const filename=path.basename(row.path);
  eq(row.role+' explicit local path',row.local_path,path.join(original,'raw_files',filename));
  const body=raw(row.local_path),p=pin(body);
  for(const k of ['bytes','sha256','git_blob'])eq(row.role+' '+k,p[k],row[k]);
  const targetName=row.role==='compiler_stage_source_snapshot'?'compiler_stage_source_snapshot.lean':filename;
  const target='original_compile_evidence/'+targetName;
  fs.mkdirSync(path.dirname(path.join(packet,target)),{recursive:true});
  fs.writeFileSync(path.join(packet,target),body,{flag:'wx'});
  rows[row.role]={packet_path:target,original_path:row.original_path,root_materialized_path:row.path,...p,published_custody_commit:'0efa3f19d80b4b0fb73b6b5948aaa94164e3dbd1',published_custody_prefix:'reproduction/actual196_native_acceptance_cache_trace_41ada/original_checkout_total2_compile_52021953476/complete_custody',published_path:null,published_git_blob_existence:'Root exact complete-custody handoff; final path-level index still pending'};
 }
 const receipt=json(path.join(original,'raw_files/compiler_stage_receipt.json'));
 const report=json(path.join(original,'raw_files/compiled_only_report.json'));
 const ready=json(path.join(original,'raw_files/native_runtime_ready.json'));
 const object=raw(path.join(original,'raw_files/compiler_stage_object.olean'));
 const custody={commit:'0efa3f19d80b4b0fb73b6b5948aaa94164e3dbd1',tree:'b3f44e6b9db3cc5357136ce6c6ab34c20d88e9b6',prefix:'reproduction/actual196_native_acceptance_cache_trace_41ada/original_checkout_total2_compile_52021953476/complete_custody',root_reported_path_readbacks:25,local_raw_manifest:pin(raw(path.join(original,'raw_files_manifest.json')))};
 const roots={compiler_stage_object:{bytes:652088,sha256:'542e5237d20a48346dce90cb31333c62d3d941a8e0c0fb787c6c154d8a9aa02d',git_blob:'6d0cfc8c016c76452e08848d71c8477ce109e7dd'},compiler_stage_receipt:{bytes:40733,sha256:'1366659fe02a6bea80d8735df55f1918197794c8ac6c9640078b2907f4225940',git_blob:'41f3f7d2a01a63ce71234cac298e9d0ad52269b1'},compiler_stage_log:{bytes:545,sha256:'73a66736fc185ce7c951e72f6c2419a3e4348fa65fe865041edcb4aeb1fad0fb',git_blob:'a8f7c815133616b1da62847bd3d61a8d76660df4'},compiled_only_report:{bytes:10586,sha256:'2875f0207bd45d278bd0659758c6ad83ac7ec087e94979a6582a9e40ee37e3ea',git_blob:'879b136ffd397ee919b3eea1232c6347ccf99390'},native_runtime_ready:{bytes:4133,sha256:'4ae2717bec8c5baf1e461aacd47117c1b0725abad7a4ce757fc9084b8ba1b5f3',git_blob:'965025a1f3d70d2aba568ed36c00022acd27e69e'}};
 for(const [role,p]of Object.entries(roots))for(const [k,v]of Object.entries(p))eq('Root handoff '+role+' '+k,rows[role][k],v);
 eq('object raw magic',object.subarray(0,5).toString('ascii'),'olean');
 eq('actual receipt source',receipt.source_sha256,cfg.source.sha256);
 eq('actual snapshot exact accepted source',rows.compiler_stage_source_snapshot.sha256,cfg.source.sha256);
 eq('actual source byte count',rows.compiler_stage_source_snapshot.bytes,19540);
 eq('actual receipt object',receipt.object_sha256,rows.compiler_stage_object.sha256);
 eq('actual receipt object size',receipt.object_bytes,rows.compiler_stage_object.bytes);
 eq('actual receipt log',receipt.compiler_log_sha256,rows.compiler_stage_log.sha256);
 eq('actual receipt compiler',receipt.compiler_sha256,sourcePlan.runtime.compiler_sha256);
 eq('actual READY compiler',ready.lean_sha256,sourcePlan.runtime.compiler_sha256);
 eq('actual READY checker',ready.checker_sha256,sourcePlan.runtime.checker_sha256);
 eq('observed READY status',ready.status,'READY_PINNED_TOOLS_ONLY');
 eq('observed catalogue limitation retained',ready.repository_catalog_outcome,'failure');
 eq('observed catalogue failure flag retained',ready.whole_workflow_catalog_failure_preserved,true);
 eq('receipt status merely observed',receipt.status,'COMPILER_SUCCESS');
 eq('receipt return code merely observed',receipt.returncode,0);
 eq('receipt official replay absent',receipt.official_replay,false);
 eq('receipt accepted-import build absent',receipt.old_import_build,false);
 eq('report compiled-only scope',report.status,'COMPILED_ONLY_OFFICIAL_PENDING');
 eq('report FULL false',report.full_kernel_acceptance,false);
 eq('report official replay count',report.official_replays,0);
 eq('report fresh audit count',report.fresh_imported_axiom_audits,0);
 eq('report compile receipt pin',report.compile_receipt_sha256,rows.compiler_stage_receipt.sha256);
 eq('report current source',report.source_sha256,cfg.source.sha256);
 eq('report exact object',report.object_sha256,rows.compiler_stage_object.sha256);
 eq('report exact object size',report.object_bytes,rows.compiler_stage_object.bytes);
 eq('report original source candidate',report.source_commit,'87e2833d0a81557dc7e7d28057f357cf683b5450');
 eq('report original run',report.run_id,52021953476);
 eq('report original attempt',report.run_attempt,1);
 eq('report current hosted plan',report.hosted_plan_sha256,pin(raw(path.join(packet,'reference/current_compile/plan.json'))).sha256);
 for(const [k,v]of Object.entries({source_commit:report.source_commit,run_id:report.run_id,job_id:160848130916,attempt:1,original_log_requests:1,decoder_invocations:1,original_artifact_reads:0,original_intake_closed:true}))eq('retained actual input '+k,actualInput[k],v);
 eq('original log descriptor pair',actualInput.original_log,{sha256:decoderIntent.raw_pin.sha256,bytes:decoderIntent.raw_pin.bytes});
 eq('expected original protection count',Object.keys(expected.expected_map).length,91);
 eq('actual before key set',Object.keys(receipt.protected_inputs_before).sort(),Object.keys(expected.expected_map).sort());
 eq('actual after key set',Object.keys(receipt.protected_inputs_after).sort(),Object.keys(expected.expected_map).sort());
 for(const [p,h]of Object.entries(expected.expected_map)){
  eq('original before '+p,receipt.protected_inputs_before[p],h);
  eq('original after '+p,receipt.protected_inputs_after[p],h);
 }
 eq('receipt immutable-map flag',receipt.protected_inputs_unchanged,true);
 eq('actual imports count',report.accepted_dependencies,34);
 eq('actual complete closure count',Object.keys(report.complete_closure).length,35);
 for(const [mod,p]of Object.entries(seed.accepted_module_pins))eq('actual imported pair '+mod,report.complete_closure[mod],p);
 eq('actual closure target pair',report.complete_closure[cfg.module],{source:cfg.source.sha256,object:rows.compiler_stage_object.sha256});
 eq('actual ordered endpoint inventory',report.planned_official_endpoints,cfg.endpoints);

 const aliases={schema:'p196-cache-official-observed-original-aliases-v1',status:'EXACT_ORIGINAL_BYTES_BOUND_STRICT_ACCEPTANCE_PENDING',custody,files:Object.values(rows),local_aliases_are_not_new_original_acquisitions:true,original_job_log_not_copied_or_reparsed:true,strict_peer:null,root_strict_adoption:null,source_only:true,execution_authorized:false};
 write(path.join(out,'raw_aliases.json'),aliases);
 for(const p of ['raw_files_manifest.json','primary_actual_input.json','decoder_intent.json'])fs.writeFileSync(path.join(out,p),raw(path.join(original,p)),{flag:'wx'});
 for(const p of ['metadata/prospective_configuration.json','actual_compile_acceptance.prospective.json','known_original_protections.json','readiness.json','binding_obligations.json','plan_seed.prospective.json']){fs.mkdirSync(path.dirname(path.join(history,p)),{recursive:true});fs.copyFileSync(path.join(packet,p),path.join(history,p),fs.constants.COPYFILE_EXCL);}
 const observed={source_commit:report.source_commit,run_id:report.run_id,job_id:160848130916,attempt:1,custody_commit:custody.commit,custody_manifest:null,local_raw_materialization_manifest:{packet_path:'metadata/observed_original_0001/raw_files_manifest.json',...custody.local_raw_manifest},original_log:{...decoderIntent.raw_pin,body_read_by_this_binding:false,publication_path:null},compile_receipt:rows.compiler_stage_receipt,compiled_only_report:rows.compiled_only_report,compiler_log:rows.compiler_stage_log,source_snapshot:rows.compiler_stage_source_snapshot,object:rows.compiler_stage_object,original_runtime_ready:rows.native_runtime_ready,original_protection_map:{before:receipt.protected_inputs_before,after:receipt.protected_inputs_after,entries:91,unchanged:true},independent_strict_review:null,root_strict_adoption:null,accepted_literal_selector_assertions:null,original_intake_closed:true,original_log_requests:1,decoder_invocations:1,artifact_reads:0};
 cfg.status='SOURCE_ONLY_OBSERVED_ORIGINAL_CUSTODY_BOUND_STRICT_ACCEPTANCE_PENDING';
 cfg.actual_compile=observed;
 const update=(p,v)=>fs.writeFileSync(path.join(packet,p),JSON.stringify(v,null,2)+'\n');
 update('metadata/prospective_configuration.json',cfg);
 const acc=json(path.join(packet,'actual_compile_acceptance.prospective.json'));
 Object.assign(acc,{status:'OBSERVED_ORIGINAL_BYTES_BOUND_INDEPENDENT_STRICT_ACCEPTANCE_PENDING',source_commit:report.source_commit,run_id:report.run_id,job_id:160848130916,attempt:1,custody_commit:custody.commit,object_sha256:rows.compiler_stage_object.sha256,object_bytes:rows.compiler_stage_object.bytes,compile_receipt_sha256:rows.compiler_stage_receipt.sha256,original_log_and_decoder_closed:true,original_artifact_acquisitions:0});
 update('actual_compile_acceptance.prospective.json',acc);
 expected.status='EXACT_ACTUAL_ORIGINAL_MAP_BOUND_FOR_SOURCE_PREPARATION_ONLY';expected.actual_before=receipt.protected_inputs_before;expected.actual_after=receipt.protected_inputs_after;expected.actual_original_protection_equality_checked=true;
 update('known_original_protections.json',expected);
 const readyState=json(path.join(packet,'readiness.json'));
 Object.assign(readyState,{status:'INERT_TEMPLATES_AND_ORIGINAL_BYTES_READY_STRICT_ACCEPTANCE_PENDING',actual_compiled_object:rows.compiler_stage_object,actual_compile_receipt:rows.compiler_stage_receipt,actual_original_log:observed.original_log,missing_actual_bindings:Object.entries(observed).filter(([,v])=>v===null).map(([k])=>k)});
 update('readiness.json',readyState);
 const obligations=json(path.join(packet,'binding_obligations.json'));
 obligations.status='INERT_SOURCE_TEMPLATES_WITH_OBSERVED_ORIGINAL_BYTES_STRICT_ACCEPTANCE_PENDING';obligations.actual_compile=observed;
 const knownTokens={__CACHE_COMPILED_REPORT_SHA256__:rows.compiled_only_report.sha256,__CACHE_COMPILE_ATTEMPT__:1,__CACHE_COMPILE_CUSTODY_COMMIT__:custody.commit,__CACHE_COMPILE_JOB_ID__:160848130916,__CACHE_COMPILE_RECEIPT_SHA256__:rows.compiler_stage_receipt.sha256,__CACHE_COMPILE_RUN_ID__:report.run_id,__CACHE_COMPILE_SOURCE_COMMIT__:report.source_commit,__CACHE_OBJECT_BYTES__:rows.compiler_stage_object.bytes,__CACHE_OBJECT_SHA256__:rows.compiler_stage_object.sha256,__CACHE_ORIGINAL_READY_BYTES__:rows.native_runtime_ready.bytes,__CACHE_ORIGINAL_READY_SHA256__:rows.native_runtime_ready.sha256};
 for(const [k,v]of Object.entries(knownTokens)){obligations.tokens[k].observed_value=v;obligations.tokens[k].value=null;obligations.tokens[k].binding_held_until_strict_acceptance=true;}
 update('binding_obligations.json',obligations);
 write(path.join(out,'observed_token_values.json'),{schema:'p196-cache-official-observed-token-values-v1',status:'NOT_APPLIED_STRICT_ACCEPTANCE_PENDING',values:knownTokens,template_mutations:0,source_only:true,execution_authorized:false});
 seed.compiled_only_result_commit=custody.commit;seed.compiled_only_source_commit=report.source_commit;seed.compiled_only_report_sha256=rows.compiled_only_report.sha256;seed.original_compile_run=report.run_id;seed.original_compile_job=160848130916;seed.original_compile_attempt=1;seed.original_evidence_custody=custody;seed.original_stdout_sha256=decoderIntent.raw_pin.sha256;seed.original_runtime_ready_sha256=rows.native_runtime_ready.sha256;
 Object.assign(seed.modules[0],{object_sha256:rows.compiler_stage_object.sha256,object_bytes:rows.compiler_stage_object.bytes,compile_receipt_sha256:rows.compiler_stage_receipt.sha256,compile_log_sha256:rows.compiler_stage_log.sha256});
 update('plan_seed.prospective.json',seed);
 write(path.join(out,'binding_summary.json'),{schema:'p196-cache-official-observed-original-binding-summary-v1',status:'PASS_OBSERVED_RAW_DATA_BINDING_ONLY',actual:observed,custody,new_raw_alias_paths:20,explicit_source_snapshot_alias:'compiler_stage_source_snapshot.snapshot -> compiler_stage_source_snapshot.lean; bytes unchanged',compiler_status_observed:receipt.status,strict_acceptance:null,root_strict_adoption:null,full_acceptance:false,remaining:['Independent actual strict acceptance and Root compiled-only adoption','Exact current selector tables and retained compiler history','Final frozen/restoration/checkout maps and all executable count/sum/max/origin guards','Complete successful-stage diagnostic byte budget','Independent final operations and NEW decoder source review'],source_only:true,execution_authorized:false,subject_calls:0,original_calls:0,decoder_calls:0,primary_calls:0,old_validator_calls:0,proof_calls:0});
 saveChecks();
 console.log(JSON.stringify({status:'PASS_OBSERVED_DATA_ONLY',comparisons:checks.length,aliases:20,strict_peer:null,root_strict_adoption:null,summary:pin(raw(path.join(out,'binding_summary.json'))),checks:pin(raw(path.join(out,'comparison_result.json')))},null,2));
}catch(e){saveChecks();throw e;}
