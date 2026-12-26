// Independent SOURCE/MODEL review only. No collector, actual-terminal, provider, or native invocation.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import zlib from 'node:zlib';
import vm from 'node:vm';
const arg=process.argv.slice(2),get=k=>{let i=arg.indexOf(k);return i<0?null:arg[i+1];};
const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
const canon=x=>JSON.stringify(sort(x),null,2)+'\n',sha=x=>crypto.createHash('sha256').update(x).digest('hex'),clone=x=>JSON.parse(JSON.stringify(x));
const H={utf8:x=>Buffer.from(x,'utf8'),sha256:sha,sha1:x=>crypto.createHash('sha1').update(x).digest('hex')};
const checks=[],rejections=[],models=[];
function check(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
function reject(name,fn){let error=null;try{if(fn()===false)error='predicate rejected';}catch(e){error=String(e.message??e);}check(name,error!==null);rejections.push({name,rejected:true,error});}
const pins={
 source_carrier:{git_blob:'2e371446be1482693969d820e701c4e9f476f902',bytes:1504630,sha256:'81a49f92a84d0c22bda2c2ffc86249e2f484d7b2af7ab1cd40e735d019c1177c'},
 inverse_carrier:{git_blob:'4d3f54cf0f88a0b0aa3582d75ee289e141d7c4a3',bytes:1327568,sha256:'413c6e6cb72387c6ba44318487f0d6831c8d45c24527bc945f80a7054778e91d'},
 preparation:{bytes:7775948,sha256:'05eba01850d333d26b802ce827779c13dc0f5eeda31cb5afa0a6b8b3897cf636'},
 increment:{bytes:7781411,sha256:'9737cb07be2a3958bb934d2dbe6f9982d103dc06d20d048dd39f62bcb7177eb2'},
 original_preparation:{bytes:3903492,sha256:'59d29ce305b4f394663155eec36f2b7f34ab19cb762a4d3f47e5e702d766a9ba'},
 readiness_validator:{git_blob:'95da3dfa2d240a528773c16f0ab79cb0d283c2bc',bytes:480982,sha256:'d8ecc07e55a5993a30d29533bd84f09a069240febb77c7a7856c4aeb15725e56'}
};
function decode(file,pin,decoded,name){
 const b=fs.readFileSync(file);check(name+' exact immutable carrier',b.length===pin.bytes&&sha(b)===pin.sha256);
 const j=JSON.parse(b),z=Buffer.from(j.data,'base64');
 check(name+' compressed bytes',z.length===j.compressed.bytes&&sha(z)===j.compressed.sha256&&z.toString('base64')===j.data);
 const raw=zlib.gunzipSync(z,{maxOutputLength:12*1024*1024});check(name+' exact complete decoded body',raw.length===decoded.bytes&&sha(raw)===decoded.sha256);
 const d=JSON.parse(raw),seen=new Set();
 for(const f of d.files){check(name+' complete member '+f.path,f.encoding==='utf-8'&&!seen.has(f.path)&&!f.path.startsWith('/')&&!f.path.includes('\\')&&f.path.split('/').every(p=>p!==''&&p!=='.'&&p!=='..')&&Buffer.byteLength(f.body)===f.bytes&&sha(f.body)===f.sha256);seen.add(f.path);}
 return {raw,data:d,by:Object.fromEntries(d.files.map(f=>[f.path,f]))};
}
const output=get('--output');if(!output||fs.existsSync(output))throw Error('Fresh review output required');
let failure=null,summary={},sourceSignatures=[];
try{
 const prep=decode(get('--source-carrier'),pins.source_carrier,pins.preparation,'current source');
 const inc=decode(get('--inverse-carrier'),pins.inverse_carrier,pins.increment,'source inverse');
 const p=prep.data,files=prep.by,text=n=>{if(!files[n])throw Error('Missing source '+n);return files[n].body;};
 check('exact70 source and20 custody members',p.files.length===70&&inc.data.files.length===20);
 const d=JSON.parse(inc.by['candidate_v1/EXACT_SOURCE_DELTA.json'].body),restored={...files};
 check('exact97 groups and100 literal replacements',d.source_replacement_groups.length===97&&d.source_replacement_groups.reduce((a,r)=>a+r.count,0)===100&&d.changed_members.length===50);
 for(const r of d.changed_members){check('current complete changed row '+r.path,canon(restored[r.path]??null)===canon(r.after));if(r.before===null)delete restored[r.path];else restored[r.path]=r.before;}
 const old={...d.original_preparation_metadata,files:Object.keys(restored).sort().map(n=>restored[n])},oldRaw=canon(old);
 check('full inverse exact original corrected59d29',Buffer.byteLength(oldRaw)===pins.original_preparation.bytes&&sha(oldRaw)===pins.original_preparation.sha256);
 check('new preparation metadata exact',canon(Object.fromEntries(Object.entries(p).filter(([k])=>k!=='files')))===canon(d.new_preparation_metadata));
 const grouped={};for(const r of d.source_replacement_groups)(grouped[r.path]??=[]).push(r);
 function positions(s,part){const a=[];for(let n=s.indexOf(part);n>=0;n=s.indexOf(part,n+part.length))a.push(n);return a;}
 for(const [name,groups] of Object.entries(grouped)){
  let s=restored[name].body;
  for(const r of groups){
   check('positioned forward '+name+' #'+d.source_replacement_groups.indexOf(r),sha(s)===r.before_sha256&&positions(s,r.before).length===r.count&&canon(positions(s,r.before))===canon(r.preimage_positions));
   s=s.split(r.before).join(r.after);
   check('positioned postimage '+name+' #'+d.source_replacement_groups.indexOf(r),sha(s)===r.after_sha256&&canon(positions(s,r.after))===canon(r.postimage_positions));
  }
  check('whole source forward '+name,s===text(name));
  for(const r of [...groups].reverse()){check('reverse occurrences '+name+' #'+d.source_replacement_groups.indexOf(r),positions(s,r.after).length===r.count);s=s.split(r.after).join(r.before);}
  check('whole source inverse '+name,s===restored[name].body);
 }
 for(const r of d.unchanged_members)check('unchanged full member '+r.path,files[r.path].body===restored[r.path].body&&files[r.path].bytes===r.bytes&&files[r.path].sha256===r.sha256);
 for(const n of ['audit/audit_failure_evidence.js','audit/normalize_original_exports.js','audit/hash_helpers.js','audit/canonical_json.js','audit/decode_base64.js','collection/run_terminal_intake.mjs'])
  check('unchanged generic behavior '+n,text(n)===restored[n].body);
 check('collector only exact attempt prefix changed',text('collection/collect_original_export.py').replace("r'ng9r3_gh%s_a%s_[0-9a-f]{8}'","r'ng9_gh%s_a%s_[0-9a-f]{8}'")===restored['collection/collect_original_export.py'].body);
 check('null live binding preserved',text('fixed/expected-run-binding.json')==='null\n'&&p.actual_terminal_inputs===null&&p.accepted_modules===0&&p.accepted_endpoints===0);
 const mRaw=text('fixed/input-manifest.inactive.json'),m=JSON.parse(mRaw),P=JSON.parse(text('fixed/ng9-remaining3-terminal-contract.json'));
 check('fixed contract hard pin',sha(text('fixed/ng9-remaining3-terminal-contract.json'))==='abdcdccda229ee1a0df036431bb5cd08320167e793a568c1574b90543b5d8739');
 check('actual frozen48 packet and50 selected',m.files.length===47&&P.selected_readiness_record_count===50&&sha(mRaw)==='e8baf741dee76ee6ab1a107d86eaabb021470ad1e97c025094c6a722fd33b429');
 for(const f of m.files)check('fixed current packet '+f.path,files['fixed/'+f.path]?.bytes===f.bytes&&files['fixed/'+f.path]?.sha256===f.sha256);
 const inactiveFields=[m.accepted_input_count,m.new_module_count,m.endpoint_count,m.new_native_stage_count_max],contractFields=[P.accepted_input_count,P.new_module_count,P.endpoint_count,P.full_audit_argument_count,P.new_native_stage_count_max];
 check('exact89_3_12_154_max9 scope',canon(inactiveFields)==='[\n  89,\n  3,\n  12,\n  9\n]\n'&&contractFields.join(',')==='89,3,12,154,9'&&m.targets.map(t=>t.endpoints.length).join(',')==='5,4,3');
 const rows=JSON.parse(text('fixed/expected89-accepted-rows.json')),oldRows=JSON.parse(text('fixed/expected-original83-accepted-rows.json')),baseline=JSON.parse(text('fixed/'+m.original83_baseline_manifest_record.path));
 check('old83 exact, new6 separate, targets excluded',canon(rows)===canon(m.accepted_imports)&&canon(rows.slice(0,83))===canon(oldRows)&&canon(oldRows)===canon(baseline.accepted_imports)&&sha(canon(oldRows))===P.original83_rows_sha256&&sha(canon(rows))===P.accepted89_rows_sha256&&new Set(rows.map(r=>r.module)).size===89&&m.targets.every(t=>!rows.some(r=>r.module===t.module)));
 check('new6 provenance null keys and traces',rows.slice(83).every(r=>r.canonical_kernel_key===null&&r.trace_sha256===null&&r.accepted_kernel_key_provenance===null)&&m.accepted_ng9_prefix.checked_acceptance_event===8492);
 check('exact12 full type rows and154 explicit arguments',m.full_public_types.length===12&&m.full_public_types.reduce((n,t)=>n+t.argument_count,0)===154&&m.targets.reduce((n,t)=>n+t.full_audit_argument_counts.reduce((a,b)=>a+b,0),0)===154);
 for(const t of m.targets){
  check('unchanged full source/audit/type identity '+t.module,sha(text('fixed/'+t.packet_source_path))===t.source_sha256&&sha(text('fixed/'+t.audit_path))===t.audit_sha256&&t.endpoints.length===Object.keys(t.expected_public_declarations).length&&t.expected_imported_types.length===t.endpoints.length&&t.expected_axiom_commands.length===t.endpoints.length&&t.full_audit_argument_counts.length===t.endpoints.length);
  sourceSignatures.push({module:t.module,endpoints:t.endpoints,source:{bytes:t.source_bytes,sha256:t.source_sha256},audit:{bytes:t.audit_bytes,sha256:t.audit_sha256},argument_counts:t.full_audit_argument_counts});
 }
 check('immutable engine and original resource values',sha(text('fixed/original_gate.py'))==='74e1e8bd962819ef1c4dc9e556765dba5c01b45d3e6429c2fb03e50870300bee'&&canon(m.resource_limits)===canon({LEAN_NUM_THREADS:1,address_space_bytes:8589934592,cpu_affinity_count:1,module_proof_budget_seconds:1190,total_per_module_proof_wall_seconds_upper_bound:1195,unconditional_cleanup_seconds_max:5}));
 const stages=['workflow/source-acquisition-result.json','workflow/prefix83-materialization-result.json','host-admission/host-admission.json','execution/preflight/guard-result.json','workflow/prefix83-preflight-result.json','original83-host-admission/host-admission.json','ng9-prefix6/BYTE_RESTORATION_RECEIPT.json'];
 check('exact seven staging paths',canon(P.staging_paths)===canon(stages)&&new Set(P.staging_paths).size===7);
 check('actual R1 validator body',files['fixed/prefix83_readiness_validator.js'].bytes===pins.readiness_validator.bytes&&sha(text('fixed/prefix83_readiness_validator.js'))===pins.readiness_validator.sha256&&P.validator_sha256===pins.readiness_validator.sha256);
 const ctx={};vm.createContext(ctx);vm.runInContext(text('fixed/prefix83_readiness_validator.js'),ctx,{timeout:2000});
 const K=ctx.prefix83ReadinessConstants('41249a1fae5564afcddd39eff5edfa4f8bfce719',m,H,canon);
 check('real source constants factory agrees fixed contract',K.CONTROLLER_SHA===P.controller_sha256&&K.INACTIVE_MANIFEST_SHA===P.inactive_manifest_sha256&&K.ACTIVE_MANIFEST_SHA===P.active_manifest_sha256&&K.NATIVE_ALLOCATION_EVENT===8537&&K.SELECTED_SOURCE_COUNT===50);
 const producer=JSON.parse(text('fixed/actual-terminal-producer-contract.json'));
 check('actual producer contract full pin',sha(text('fixed/actual-terminal-producer-contract.json'))===P.actual_producer_contract_sha256);
 check('exact source8537 and original8475_8476_8492 predecessor',P.source_allocation_event===8537&&m.execution_authority.native_allocation_event===8537&&m.operational_predecessor.terminal_observation_event.seq===8475&&m.operational_predecessor.release_event.seq===8476&&m.operational_predecessor.checked_acceptance_event.seq===8492&&sha(canon(m.operational_predecessor))===P.operational_predecessor_sha256);
 const codeNames=p.files.filter(f=>f.path.startsWith('audit/')&&f.path.endsWith('.js')).map(f=>f.path);
 for(const n of codeNames)new vm.Script('('+text(n)+')');
 check('all audit bodies parse without invocation',codeNames.length===10);
 const recorded=text('audit/audit_recorded_evidence.js'),original=text('audit/audit_original_bodies.js'),authority=text('audit/audit_custody_authority.js'),entry=text('audit/reproduce.js');
 for(const [name,source,needle] of [
  ['SAME object official replay',recorded,'official-replay.log"].utf8==="replaying "+module+"\\n"'],
  ['three exact stage commands',recorded,'canon(q.command)===canon(commands[n])'],
  ['allowed axioms and no sorry',recorded,'!/sorryAx|\\bsorry\\b|error:|warning:/.test(log)'],
  ['full type and all arguments',recorded,'t.expected_audit_applications.every(x=>I.audit.includes(x))'],
  ['all three original snapshots',original,'I.postchecks[0]===I.postchecks[1]&&I.postchecks[1]===I.postchecks[2]'],
  ['previous generated objects exact',original,'canon(r.previous_new_module_objects)===canon(previous)'],
  ['after stage same objects',original,'canon(post.generated)===canon(expectedGenerated)'],
  ['all global authority checks before acceptance',entry,'if(A.failed_checks)throw Error('],
  ['no later success after gap',entry,'if(!prefixOpen)throw Error('],
  ['failure snapshot not manufactured',entry,'failed_stage_snapshot_absence_not_reconstructed:true'],
  ['original333 binding',authority,'Object.keys(binding).length===33'],
  ['exact15 handoff',authority,'Object.keys(handoff).length===15'],
  ['historical review timestamp only',authority,'review.observed_at_unix_seconds);'],
  ['all recorded groups cleanup',authority,'agg.modules.every(r=>r.stages.every(s=>s.process_group_cleanup==="KILLED_AND_REAPED"))']
 ])check('retained guard '+name,source.includes(needle));
 const classifyStart=entry.indexOf(' function classifyVerifiedRemaining3Prefix'),classifyStop=entry.indexOf('\n const files=preparation.files');
 check('bounded exact prefix classifier',classifyStart>0&&classifyStop>classifyStart);
 const classify=vm.runInNewContext('('+entry.slice(classifyStart,classifyStop).trim()+')');
 for(let n=0;n<=3;n++){const accepted=m.targets.slice(0,n).map(t=>({module:t.module,endpoints:t.endpoints})),agg={status:n===3?'PASS_SCOPED':'FAILED_NOT_ACCEPTED',modules:m.targets.slice(0,n).map(t=>({module:t.module,status:'PASS_SCOPED'}))},status=classify(m,agg,accepted);check('MODEL_ONLY exact topological prefix '+n,n===0?status==='FAILED_OR_BLOCKED_NG9_REMAINING3_NO_NEW_ACCEPTANCE':n===3?status==='PASS_SCOPED_NG9_REMAINING_THREE_MODULES_TWELVE_ENDPOINTS':status==='PASS_SCOPED_NG9_REMAINING3_VERIFIED_TOPOLOGICAL_PREFIX_OVERALL_FAILED_OR_BLOCKED');models.push({model_only:true,completed_prefix:n,status,actual_acceptance:false});}
 const all=m.targets.map(t=>({module:t.module,endpoints:t.endpoints})),agg={status:'PASS_SCOPED',modules:m.targets.map(t=>({module:t.module,status:'PASS_SCOPED'}))};
 reject('MODEL_ONLY non-prefix module rejected',()=>classify(m,agg,[all[1]]));
 reject('MODEL_ONLY endpoint reorder rejected',()=>classify(m,agg,[{...all[0],endpoints:[...all[0].endpoints].reverse()}]));
 reject('MODEL_ONLY failed receipt cannot be accepted',()=>classify(m,{...agg,modules:[{...agg.modules[0],status:'FAILED_NOT_ACCEPTED'}]},[all[0]]));
 reject('MODEL_ONLY fourth accepted module rejected',()=>classify(m,agg,[...all,all[0]]));
 // The following receipts are explicit models constructed from frozen source rows, never actual host/authority records.
 const root='/MODEL_ONLY_NO_ACTUAL_HOST',E={source_commit:'0'.repeat(40),run_id:1,run_attempt:1},dataRun={repository:'taco-jpg/p196-algorithm',branch:'research/manager85-isolated-data-recovery',commit:E.source_commit,run_id:'1',run_attempt:'1'};
 const pin=b=>({body:b,bytes:Buffer.byteLength(b),sha256:sha(b)}),mapRows=rs=>rs.flatMap(r=>['source','object'].map(k=>({path:r[k+'_path'],bytes:r[k+'_bytes'],sha256:r[k+'_sha256']}))).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const runtime={status:'PASS_EXACT_READ_ONLY_RUNTIME',regular_file_count:1492,symlink_count:12,receipt_sha256:m.runtime_intake_sha256,shared_runtime_writes:0};
 const shared={native_calls:0,old_compilations:0,old_replays:0,new_proof_acceptance:false,canonical_keys_created:false,actual_hosted_run:dataRun,original95_selected_count:77,delta6_selected_count:6,original83_metadata_sha256:m.original83_metadata_sha256,host_identity:{model_only:true},runtime_root:m.runtime_root,runtime_receipt_sha256:m.runtime_intake_sha256,runtime_validation:runtime,delta6_original_traces:m.delta6_trace_records,traces_inside_native_project:false};
 const parent={...clone(shared),schema:'manager181-c3-prefix83-current-host-admission-v1',status:'EXACT83_PAIRS_AND_DELTA6_TRACES_READY_NO_NATIVE',inactive_manifest_sha256:m.original83_baseline_manifest_record.sha256,controller_sha256:baseline.files.find(f=>f.path==='gate.py').sha256,native_scope_sha256:baseline.native_scope_sha256,accepted_input_count:83,accepted_imports:oldRows,selected_targets:baseline.targets,source_object_files:mapRows(oldRows)};
 const material={schema:'manager231-ng9-original-pair-byte-materialization-v1',status:'EXACT_BYTES_RESTORED_NO_NATIVE_NO_ACCEPTANCE',carrier:m.accepted_ng9_prefix.custody_carrier,pair_count:6,original_frames_recovered:118,native_calls:0,provider_acquisitions:0,Library_transfers:0,accepted_new_count:0,root_checked_event:null,independent_terminal_result:null,new_canonical_kernel_key:null,new_trace_sha256:null,destination:root+'/ng9-prefix6',files:[]};
 for(let i=0;i<6;i++){const r=rows[i+83],t=baseline.targets[i];for(const k of ['source','object'])material.files.push({path:r[k+'_path'],bytes:r[k+'_bytes'],sha256:r[k+'_sha256'],kind:k,module:r.module});material.files.push({path:t.audit_path,bytes:t.audit_bytes,sha256:t.audit_sha256,kind:'audit',module:t.module});}
 const parentPin=pin(canon(parent)),materialPin=pin(canon(material));
 const host={...clone(shared),schema:'manager231-ng9-remaining3-current-host-admission-v1',status:'EXACT89_ORIGINAL_PAIRS_READY_NO_NATIVE',inactive_manifest_sha256:sha(mRaw),controller_sha256:P.controller_sha256,native_scope_sha256:m.native_scope_sha256,accepted_input_count:89,accepted_imports:rows,selected_targets:m.targets,source_object_files:mapRows(rows),original83_host_admission:{path:root+'/original83-host-admission/host-admission.json',bytes:parentPin.bytes,sha256:parentPin.sha256},ng9_prefix6_selected_count:6,original83_rows_sha256:P.original83_rows_sha256,checked_ng9_acceptance_event:8492,checked_ng9_acceptance_sha256:m.accepted_ng9_prefix.checked_acceptance_record.sha256,independent_ng9_result_sha256:m.accepted_ng9_prefix.independent_terminal_result_record.sha256,ng9_prefix6_materialization:{path:root+'/ng9-prefix6/BYTE_RESTORATION_RECEIPT.json',bytes:materialPin.bytes,sha256:materialPin.sha256},ng9_prefix6_directory:material.destination};
 const fixture={host,parent,material},admit=vm.runInNewContext('('+text('audit/audit_remaining89_admission.js')+')');
 const packetTexts=Object.fromEntries(m.files.map(r=>['PACKET/'+r.path,text('fixed/'+r.path)]));
 function admission(v){return admit({manifest:m,inactive_manifest:mRaw,records:{host_admission:pin(canon(v.host)),original83_host_admission:pin(canon(v.parent)),ng9_prefix6_materialization:pin(canon(v.material))},actual_binding:E,bridge_root:root,original_text_frames:packetTexts},H,canon);}
 const positive=admission(fixture);check('MODEL_ONLY actual new helper exact19 predicates',positive.check_count===19&&positive.failed_checks===0);
 const mutations=[
 ['current89 relabelled original83',x=>x.host.accepted_input_count=83],['old77 count changed',x=>x.parent.original95_selected_count=78],['old delta6 omitted',x=>x.parent.delta6_selected_count=0],['new six omitted',x=>x.host.ng9_prefix6_selected_count=0],
 ['new six host body used as parent',x=>x.parent=clone(x.host)],['parent descriptor points current89',x=>x.host.original83_host_admission.path=root+'/host-admission/host-admission.json'],['pair receipt stale path',x=>x.host.ng9_prefix6_materialization.path=root+'/restoration.json'],
 ['parent context extra sixth key',x=>x.parent.actual_hosted_run.extra='MODEL'],['current context missing field',x=>delete x.host.actual_hosted_run.commit],['context run numeric',x=>x.host.actual_hosted_run.run_id=1],
 ['accepted sixth pair changed',x=>x.host.accepted_imports[88].object_sha256='0'.repeat(64)],['invented canonical key',x=>x.host.accepted_imports[83].canonical_kernel_key='MODEL'],['invented trace',x=>x.host.accepted_imports[83].trace_sha256='0'.repeat(64)],
 ['original file omitted',x=>x.parent.source_object_files.pop()],['duplicate new input file',x=>x.host.source_object_files.push(x.host.source_object_files[0])],['native target in input rows',x=>x.host.accepted_imports[88].module=m.targets[0].module],
 ['checked event unbound',x=>x.host.checked_ng9_acceptance_event=null],['old unrelated acceptance',x=>x.host.checked_ng9_acceptance_event=8353],['independent result changed',x=>x.host.independent_ng9_result_sha256='0'.repeat(64)],
 ['restoration masquerades acceptance',x=>x.material.root_checked_event=8492],['restoration new acceptance count',x=>x.material.accepted_new_count=6],['restoration source body changed',x=>x.material.files[0].sha256='0'.repeat(64)],['restoration audit omitted',x=>x.material.files.pop()],
 ['runtime metadata differs',x=>x.host.runtime_validation.regular_file_count=1491],['original traces placed in native project',x=>x.host.traces_inside_native_project=true],['old replay admitted',x=>x.host.old_replays=1],['different host namespace',x=>x.parent.host_identity={model_only:true,other:true}]
 ];
 for(const [name,mut] of mutations)reject('MODEL_ONLY admission '+name,()=>{const x=clone(fixture);mut(x);return admission(x).failed_checks===0;});
 const failureFn=vm.runInNewContext('('+text('audit/audit_failure_evidence.js')+')'),t=m.targets[0],module=t.module,base='NATIVE/'+module+'/',stem=module.replaceAll('.','/'),attempt='ng9r3_MODEL';
 const q={name:'compile',command:[m.runtime_root+'/toolchain/bin/lean','-j1','-DElab.async=false','-DwarningAsError=true','-o',stem+'.olean','-i',stem+'.ilean','-c',stem+'.c',stem+'.lean'],cwd:root+'/execution/attempts/'+attempt+'/inputs/lean',log:module+'/compile.log',log_bytes:0,log_sha256:sha(''),wall_limit_seconds:1190,wall_seconds:1,status:'FAILED',returncode:1,process_group_cleanup:'KILLED_AND_REAPED'};
 const failed={module,status:'FAILED_NOT_ACCEPTED',source_bytes:t.source_bytes,source_sha256:t.source_sha256,endpoints:t.endpoints,canonical_kernel_key:null,trace_sha256:null,stages:[q]};
 const records={[base+'receipt.json']:pin(canon(failed)),[base+'compile.json']:pin(canon(q)),[base+'compile.log']:pin('')};
 const failureInput={manifest:m,target_index:0,module_receipt:failed,records,actual_binding:{bridge_root:root,attempt_id:attempt}};
 const failureModel=failureFn(failureInput,H,canon);
 check('MODEL_ONLY failed stage keeps absent snapshot null',failureModel.failed_checks===0&&failureModel.stage_observations.length===1&&failureModel.stage_observations[0].after_stage_snapshot===null&&failureModel.accepted_modules===0&&failureModel.accepted_endpoints===0&&failureModel.unrecorded_stages_inferred===0);
 reject('MODEL_ONLY missing original failed log rejects',()=>{const x=clone(failureInput);delete x.records[base+'compile.log'];return failureFn(x,H,canon).failed_checks===0;});
 const author=JSON.parse(inc.by['candidate_v1/AUTHOR_SOURCE_DATA_CHECKS.json'].body);
 check('actual author source model receipt retained unchanged',author.check_count===90&&author.rejection_count===55&&author.failed_checks===0&&author.actual_terminal_inputs===null&&author.actual_terminal_auditor_executions===0);
 const invocation=JSON.parse(inc.by['candidate_v1/author_data_execution1/invocation.json'].body);
 check('actual author model invocation full stdout stderr',invocation.returncode===0&&sha(inc.by['candidate_v1/author_data_execution1/stdout'].body)===invocation.stdout.sha256&&sha(inc.by['candidate_v1/author_data_execution1/stderr'].body)===invocation.stderr.sha256&&invocation.actual_terminal_auditor_calls===0);
 check('original failed DATA and corrected predecessor retained',inc.by['recovery/projection_correction_members/original_failure/independent_terminal_result.json']!==undefined&&inc.by['recovery/projection_correction_members/original_failure/ACTUAL_FIRST_AUDIT_EXECUTION.json']!==undefined&&p.baseline_actual_auditor.strict_five_field_context_correction_preserved===true);
 summary={fixed_contract:P,topological_models:models,admission_model:{model_only:true,check_count:positive.check_count,failed_checks:positive.failed_checks},failed_stage_model:{model_only:true,absent_snapshot_preserved:true,failed_checks:failureModel.failed_checks},full_original_inverse:pins.original_preparation,source_delta:{groups:97,substitutions:100,changed_members:50,unchanged_members:34},production_code_changed_by_reviewer:false};
}catch(e){failure=String(e.stack??e);}
const result={schema:'manager231-remaining3-terminal-independent-source-review-v1',status:failure?'BLOCKED_INDEPENDENT_SOURCE_REVIEW':'PASS_SOURCE_ONLY_EXACT_REMAINING3_TERMINAL_ADAPTER_ACTUAL_INPUTS_PENDING',inputs:pins,checks,check_count:checks.length,rejections,rejection_count:rejections.length,failed_checks:checks.filter(c=>!c.passed).length,blockers:failure?[failure]:[],summary,source_signatures:sourceSignatures,model_boundary:'Only source inverse, actual frozen metadata and explicitly synthetic subfunction models were evaluated. No full terminal auditor, collector, provider, Lean/checker, original archive, runtime or accepted-object filesystem operation was invoked.',actual_terminal_auditor_executions:0,actual_terminal_inputs:null,actual_accepted_modules:0,actual_accepted_endpoints:0,canonical_kernel_keys:null,trace_sha256:null,native_calls:0,provider_calls:0,executable_guard_checks_completed:false};
fs.mkdirSync(path.dirname(output),{recursive:true});fs.writeFileSync(output,canon(result),{flag:'wx'});console.log(JSON.stringify({status:result.status,checks:result.check_count,rejections:result.rejection_count,failed_checks:result.failed_checks,blockers:result.blockers,output:{path:output,bytes:fs.statSync(output).size,sha256:sha(fs.readFileSync(output))},native_calls:0,actual_terminal_auditor_executions:0}));process.exitCode=failure?2:0;
