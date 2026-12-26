'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const SOURCE_ROOT='/workspace/scratch/494839441414/semantic_terminal79_preparation';
const OUT='/workspace/scratch/494839441414/semantic_terminal79_execution';
const BOUNDARY_PIN={"git_blob":"5f14e7f7eb3f33db9213e23f65a2c063d0947b60","bytes":6751,"sha256":"2be2eb1cfbe697de729bd4dc28e527d7a623b8002d983b2d20ef797d162b6af8"};
const SOURCE_PIN={"git_blob":"a5807095af833ba932985f034ea3660a0936aac6","bytes":9266,"sha256":"237fae742e754229050f4a73520ea832fe9acb3356fac491150052f2eaf25deb"};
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
  const source=exact(path.join(SOURCE_ROOT,'phase65_to79.js'),SOURCE_PIN);
  const values={},authenticated=[];
  for(const f of boundary.inputs){
    assert(!Object.hasOwn(values,f.argument),'unique input argument');
    const raw=exact(f.path,f.pin),parsed=JSON.parse(raw.toString('utf8'));
    values[f.argument]=f.json_field===null?parsed:parsed[f.json_field];
    assert(values[f.argument]!==undefined,'input field present');
    authenticated.push({argument:f.argument,path:f.path,json_field:f.json_field,pin:pin(raw)});
  }
  assert(Object.keys(values).length===1&&Object.hasOwn(values,'leftRows'),'one exact leftRows argument');
  assert(boundary.inputs.length===1&&boundary.inputs[0].json_field==='leftRows','exact wrapper field selection');
  assert(JSON.stringify(values.leftRows)===JSON.stringify(boundary.field_origin.leftRows.exact_rows),'exact scalar literal');
  const limits={max_states:28959,max_transition_attempts:57916,max_elapsed_ms:10000};
  assert(JSON.stringify(boundary.algorithm_limits)===JSON.stringify(limits),'unchanged algorithm limits');
  save('INPUT_AUTHENTICATION.json',{schema:'P196.terminal65-through79-input-authentication.v1',invocation_id:launch.invocation_id,
    program:SOURCE_PIN,boundary:BOUNDARY_PIN,inputs:authenticated,limits,process:{node_version:process.version,execPath:process.execPath,execArgv:process.execArgv,pid:process.pid,ppid:process.ppid},
    no_middle_profile_assumptions:true,source_phase_interval:[65,79],mathematical_invocations_before_this_record:0});
  const query=new Function(source.toString('utf8')+'\nreturn decideTerminal65FourPrefixesThrough79;')();
  assert(typeof query==='function','exact mathematical function');
  start={schema:'P196.terminal65-through79-query-started.v1',invocation_id:launch.invocation_id,started_utc:new Date().toISOString(),
    program:SOURCE_PIN,boundary:BOUNDARY_PIN,source_review:launch.source_review,driver_review:launch.driver_review,
    status:'STARTED_FINAL_OUTCOME_PENDING',invocation_upper_bound:1,old_query_replays:0,Lean_invocations:0};
  save('QUERY_STARTED.json',start);
  const before=Date.now();entered=true;
  const result=query(values.leftRows,limits);
  returned=true;const elapsed=Date.now()-before;
  assert(result.schema==='p196-terminal65-four-prefix-through79-result-v1','exact result schema');
  const full=Buffer.from(JSON.stringify(result)+'\n'),resultPin=pin(full);
  if(full.length>MAX_RESULT){
    save('RESULT_DATA.json.partial',full.subarray(0,MAX_RESULT));
    save('RESULT_OVER_LIMIT.json',{schema:'P196.terminal65-through79-result-over-limit.v1',whole_result_identity:resultPin,
      preserved_prefix_bytes:MAX_RESULT,full_result_retained:false,negative_adoption_allowed:false,counts:result.counts});
    throw Error('RESULT_BYTES_LIMIT '+full.length+' > '+MAX_RESULT);
  }
  save('RESULT_DATA.json.partial',full);
  fs.linkSync(path.join(OUT,'RESULT_DATA.json.partial'),path.join(OUT,'RESULT_DATA.json'));
  fs.unlinkSync(path.join(OUT,'RESULT_DATA.json.partial'));
  const receipt=save('EXECUTION_RECEIPT.json',{schema:'P196.terminal65-through79-original-execution.v1',invocation_id:launch.invocation_id,
    started:start,finished_utc:new Date().toISOString(),elapsed_call_ms:elapsed,program:SOURCE_PIN,boundary:BOUNDARY_PIN,
    status:result.status,complete:result.complete,stopped:result.stopped,counts:result.counts,
    roots:result.roots.map(r=>({prefix:r.prefix,feasible:r.feasible,status:r.status})),
    original_result:{path:'RESULT_DATA.json',...resultPin},new_mathematical_invocations:1,old_query_replays:0,Lean_invocations:0,
    qualification:'Computational only. The complete6859 universe is independent of previously visited20. Positive guarded prefix paths are not cap witnesses. An interrupted classification gives UNKNOWN roots and no negative adoption. Finite Lean certificates remain required. No outgoing79 or239-to0 edge is evaluated.'});
  process.stdout.write(JSON.stringify({status:result.status,complete:result.complete,elapsed_call_ms:elapsed,counts:result.counts,
    root_counts:{live:result.counts.live_roots,dead:result.counts.dead_roots,unknown:result.counts.unknown_roots},result:resultPin,receipt})+'\n');
}catch(error){
  const failure={schema:'P196.terminal65-through79-original-failure.v1',invocation_id:launch?.invocation_id??null,
    failed_utc:new Date().toISOString(),query_call_entered:entered,query_returned:returned,start,
    message:String(error.message),stack:String(error.stack),qualification:'No automatic retry. Preserve this exact failure and all partial files; absence of a complete result does not certify a negative.'};
  try{save('EXECUTION_FAILURE.json',failure);}catch(retentionError){process.stderr.write(String(retentionError.stack)+'\n');}
  process.stderr.write(JSON.stringify(failure)+'\n');process.exitCode=1;
}
