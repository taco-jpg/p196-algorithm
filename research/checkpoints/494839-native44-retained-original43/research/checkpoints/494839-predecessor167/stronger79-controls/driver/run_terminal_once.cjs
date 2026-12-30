'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const SOURCE_ROOT='/workspace/scratch/494839441414/semantic_third79_controls';
const OUT='/workspace/scratch/494839441414/root_third79_reopening_execution';
const BOUNDARY_PIN={"git_blob":"95598f0e5c4694852207bec3ea924c592e38fa8d","bytes":11039,"sha256":"5790cc86795f44614f89f5485c5f7dc93108a02a4285cae2f773431bd7af7fc4"};
const SOURCE_PIN={"git_blob":"6721c3a5b54b5625da6b2fcb1b53e114ae7cacc1","bytes":36456,"sha256":"c333acecb709672780996e2408b3df9167026f092e6df4696fb7a14b16f7b49a"};
const MAX_RESULT=128*1024*1024;
function pin(b){return {git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex'),bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex')};}
function assert(p,m){if(!p)throw Error(m);}
function exact(file,expected){const b=fs.readFileSync(file),p=pin(b);for(const k of ['git_blob','bytes','sha256'])assert(p[k]===expected[k],'PIN_MISMATCH '+file+' '+k);return b;}
function save(name,value){
  assert(!name.includes('/')&&!name.includes('\\'),'owned flat output name');
  const b=Buffer.isBuffer(value)?value:Buffer.from(typeof value==='string'?value:JSON.stringify(value,null,2)+'\n');
  const fd=fs.openSync(path.join(OUT,name),'wx',0o600);
  try{fs.writeFileSync(fd,b);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}
  return {path:name,...pin(b)};
}
let entered=false,returned=false,start=null,launch=null;
try{
  assert(process.argv.length===4&&process.argv[2]==='--invocation','exact worker argument scope');
  launch=JSON.parse(fs.readFileSync(path.join(OUT,'INVOCATION_LOCK.json'),'utf8'));
  assert(launch.invocation_id===process.argv[3]&&launch.monitor_pid===process.ppid,'sole monitor parent and invocation');
  assert(launch.output_root===OUT&&launch.worker_path===__filename,'fixed owned paths');
  assert(process.execArgv.length===1&&process.execArgv[0]==='--max-old-space-size=1536','exact V8 old-space limit');
  assert(fs.realpathSync(process.execPath)===launch.node_realpath,'exact observed Node executable');
  exact(__filename,launch.worker_pin);
  const boundary=JSON.parse(exact(path.join(SOURCE_ROOT,'BOUNDARY.json'),BOUNDARY_PIN));
  const source=exact(path.join(SOURCE_ROOT,'reopen_third_column_through79.js'),SOURCE_PIN);
  const values={},authenticated=[];
  for(const f of boundary.inputs){
    assert(!Object.hasOwn(values,f.argument),'unique input argument');
    const raw=exact(f.path,f.pin),parsed=JSON.parse(raw.toString('utf8'));
    values[f.argument]=f.json_field===null?parsed:parsed[f.json_field];
    assert(values[f.argument]!==undefined,'input field present');
    authenticated.push({argument:f.argument,path:f.path,json_field:f.json_field,pin:pin(raw)});
  }
  assert(Object.keys(values).length===14,'all fourteen exact raw arguments');
  assert(JSON.stringify(boundary.inputs.map(f=>f.argument))===JSON.stringify(['flat','leftRows','firstBase','firstDelta','twoBase','twoDelta','thirdBase','thirdDelta','lateBase','projection','resume0','resume1','terminal79','terminalJoin']),'exact ordered argument roles; all input bytes authenticated');
  const limits={max_entered_states:2000000,max_memo_buckets:500000,max_transition_attempts:4000000,max_elapsed_ms:30000};
  assert(JSON.stringify(boundary.algorithm_limits)===JSON.stringify(limits),'unchanged algorithm limits');
  save('INPUT_AUTHENTICATION.json',{schema:'P196.third79-reopening-input-authentication.v1',invocation_id:launch.invocation_id,
    program:SOURCE_PIN,boundary:BOUNDARY_PIN,inputs:authenticated,limits,process:{node_version:process.version,execPath:process.execPath,execArgv:process.execArgv,pid:process.pid,ppid:process.ppid},
    no_middle_profile_assumptions:true,source_phase_interval:boundary.source_phase_interval,computed_state_interval:boundary.computed_state_interval,terminal_table_interval:boundary.terminal_table_interval,mathematical_invocations_before_this_record:0});
  const query=new Function(source.toString('utf8')+'\nreturn reopenThirdColumnThrough79;')();
  assert(typeof query==='function','exact mathematical function');
  start={schema:'P196.third79-reopening-query-started.v1',invocation_id:launch.invocation_id,started_utc:new Date().toISOString(),
    program:SOURCE_PIN,boundary:BOUNDARY_PIN,source_review:launch.source_review,driver_review:launch.driver_review,
    status:'STARTED_FINAL_OUTCOME_PENDING',invocation_upper_bound:1,old_query_replays:0,Lean_invocations:0};
  save('QUERY_STARTED.json',start);
  const before=Date.now();entered=true;
  const result=query(values.flat,values.leftRows,values.firstBase,values.firstDelta,values.twoBase,values.twoDelta,values.thirdBase,values.thirdDelta,values.lateBase,values.projection,[values.resume0,values.resume1],values.terminal79,values.terminalJoin,limits);
  returned=true;const elapsed=Date.now()-before;
  assert(result.schema==='P196.sparse-third-column-reopening-through79.v1','exact result schema');
  const full=Buffer.from(JSON.stringify(result)+'\n'),resultPin=pin(full);
  if(full.length>MAX_RESULT){
    save('RESULT_DATA.json.partial',full.subarray(0,MAX_RESULT));
    save('RESULT_OVER_LIMIT.json',{schema:'P196.third79-reopening-result-over-limit.v1',whole_result_identity:resultPin,
      preserved_prefix_bytes:MAX_RESULT,full_result_retained:false,negative_adoption_allowed:false,counts:result.counts});
    throw Error('RESULT_BYTES_LIMIT '+full.length+' > '+MAX_RESULT);
  }
  save('RESULT_DATA.json.partial',full);
  fs.linkSync(path.join(OUT,'RESULT_DATA.json.partial'),path.join(OUT,'RESULT_DATA.json'));
  fs.unlinkSync(path.join(OUT,'RESULT_DATA.json.partial'));
  const receipt=save('EXECUTION_RECEIPT.json',{schema:'P196.third79-reopening-original-execution.v1',invocation_id:launch.invocation_id,
    started:start,finished_utc:new Date().toISOString(),elapsed_call_ms:elapsed,program:SOURCE_PIN,boundary:BOUNDARY_PIN,
    status:result.status,complete:result.complete,stopped:result.stopped,counts:result.counts,
    surviving_parameters:result.surviving_parameters.map(p=>[p.V,p.K,p.x,p.y]),new_excluded_parameters:result.new_excluded_parameters.map(p=>[p.V,p.K,p.x,p.y]),
    original_result:{path:'RESULT_DATA.json',...resultPin},new_mathematical_invocations:1,old_query_replays:0,Lean_invocations:0,
    qualification:'Computational only. This stronger-endpoint query imports both ordered free65 partial snapshots and the complete audited65-through79 table plus exact saved join. All old completed negatives remain reusable; old positive state labels only order alternatives, while12 complete decision witnesses in the45 terminal set are retained. The149 invalidated chosen positives and108 previous unknown decisions remain unresolved before this call. SAME original phase21 assignments and c22,c23,c24 are preserved. The recurrence runs only22..65 and consumes the saved terminal79 predicate; no terminal census or incoming enumeration is repeated. Necessary width15 prefix paths are not caps. No55/56/57 profile premise, outgoing79 edge or whole P196 decision is asserted.'});
  process.stdout.write(JSON.stringify({status:result.status,complete:result.complete,elapsed_call_ms:elapsed,counts:result.counts,
    surviving_parameters:result.surviving_parameters.map(p=>[p.V,p.K,p.x,p.y]),result:resultPin,receipt})+'\n');
}catch(error){
  const failure={schema:'P196.third79-reopening-original-failure.v1',invocation_id:launch?.invocation_id??null,
    failed_utc:new Date().toISOString(),query_call_entered:entered,query_returned:returned,start,
    message:String(error.message),stack:String(error.stack),qualification:'No automatic retry. Preserve this exact failure and all partial files; absence of a complete result does not certify a negative.'};
  try{save('EXECUTION_FAILURE.json',failure);}catch(retentionError){process.stderr.write(String(retentionError.stack)+'\n');}
  process.stderr.write(JSON.stringify(failure)+'\n');process.exitCode=1;
}
