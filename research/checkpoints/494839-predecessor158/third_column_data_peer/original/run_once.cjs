'use strict';
const fs = require('node:fs');
const path = require('node:path');
const crypto = require('node:crypto');
const sourceRoot = '/workspace/scratch/494839441414/frontier_third_column_preparation';
const outputRoot = '/workspace/scratch/494839441414/root_third_column_execution';
function pin(b) {
  return {git_blob: crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex'),
    bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex')};
}
function exact(file, expected) {
  const b=fs.readFileSync(file),p=pin(b);
  for(const k of ['git_blob','bytes','sha256'])if(p[k]!==expected[k])throw Error('INPUT_PIN_MISMATCH '+file+' '+k);
  return b;
}
function save(name,value) {
  const b=Buffer.from(typeof value==='string'?value:JSON.stringify(value,null,2)+'\n');
  const file=path.join(outputRoot,name);fs.mkdirSync(path.dirname(file),{recursive:true});
  fs.writeFileSync(file,b,{flag:'wx'});return {path:name,...pin(b)};
}
const custody=JSON.parse(exact(path.join(sourceRoot,'LOCAL_INPUTS.json'),
  {git_blob:'c76166da9c67bf60db0e2d8b81cbbc4be5919537',bytes:3287,sha256:'72ea158ac316b24a077f97031a67996b8f32cc294ce29ad05695f52234294c6b'}));
const boundary=JSON.parse(exact(path.join(sourceRoot,'BOUNDARY.json'),
  {git_blob:'c10d4c1c26e5fd9eae9816294d88497018d71764',bytes:7105,sha256:'ac18363ffc787c2201a4ed870f512d5ada7a35415b2c14e24c5afe1db3bca998'}));
const source=exact(path.join(sourceRoot,'persistent_third_column.js'),boundary.program);
const values={};for(const f of custody.files)values[f.name]=JSON.parse(exact(f.path,f.pin));
const spec=exact(path.join(sourceRoot,'inputs/Spec.lean.txt'),boundary.inputs.scalar_spec).toString('utf8');
const literal=spec.match(/def leftRows[^=]*:=\s*(\[[\s\S]*?\n\])/);
if(!literal||JSON.stringify(JSON.parse(literal[1]))!==JSON.stringify(values.left_rows))throw Error('LEFT_ROWS_LITERAL');
const query=new Function(source.toString('utf8')+'\nreturn persistentThirdColumn;')();
fs.mkdirSync(outputRoot,{recursive:true});
const start={schema:'P196.third-column-one-new-invocation-start.v1',started_utc:new Date().toISOString(),
  program:boundary.program,boundary:{git_blob:'c10d4c1c26e5fd9eae9816294d88497018d71764'},
  root_source_review:'035ea146a5ef7f661430429e7e48965f25abb288',default_limits:true,
  new_mathematical_invocations:1,old_model_replays:0,native_invocations:0};
save('INVOCATION_STARTED.json',start);
const before=Date.now();
try {
  const result=query(values.flat.source_stages,values.left_rows,values.one_base,values.one_delta,
    values.two_base,values.two_delta,values.incoming);
  const elapsed=Date.now()-before,full=Buffer.from(JSON.stringify(result)+'\n');
  fs.writeFileSync(path.join(outputRoot,'RESULT_DATA.json'),full,{flag:'wx'});
  const parts=[];let at=0;
  while(at<full.length) {
    let end=Math.min(full.length,at+524288);
    while(end<full.length&&(full[end]&0xc0)===0x80)end--;
    const b=full.subarray(at,end),name='raw/result_'+String(parts.length).padStart(3,'0')+'.txt';
    fs.mkdirSync(path.dirname(path.join(outputRoot,name)),{recursive:true});
    fs.writeFileSync(path.join(outputRoot,name),b,{flag:'wx'});parts.push({path:name,start_byte:at,end_byte:end,...pin(b)});at=end;
  }
  const summary={schema:'P196.third-column-original-execution.v1',status:result.status,complete:result.complete,
    started_utc:start.started_utc,finished_utc:new Date().toISOString(),elapsed_call_ms:elapsed,
    program:boundary.program,root_source_review:start.root_source_review,new_mathematical_invocations:1,
    old_model_replays:0,native_invocations:0,counts:result.counts,stopped:result.stopped,
    new_excluded_parameters:result.new_excluded_parameters,
    original_result:{path:'RESULT_DATA.json',...pin(full)},raw_parts:parts,
    reconstruction:'Concatenate raw parts in order, with no separator. Verify the full byte/Git/SHA256 pin.',
    qualification:'Computational only; no negative root is Lean-accepted. The exact actual-row and finite completeness certificates remain required.'};
  const receipt=save('EXECUTION_RECEIPT.json',summary);
  console.log(JSON.stringify({status:result.status,complete:result.complete,elapsed_call_ms:elapsed,
    counts:result.counts,new_excluded:result.new_excluded_parameters.map(p=>[p.V,p.K,p.x,p.y]),
    result:summary.original_result,parts:parts.length,receipt}));
} catch(error) {
  const failure={schema:'P196.third-column-original-execution-failure.v1',started:start,
    failed_utc:new Date().toISOString(),elapsed_ms:Date.now()-before,message:String(error.message),
    stack:String(error.stack),qualification:'Do not replay automatically. Inspect this exact first-call failure and preserve any actual partial files.'};
  const receipt=save('EXECUTION_FAILURE.json',failure);
  console.error(JSON.stringify({failed:true,receipt,message:failure.message}));process.exitCode=1;
}

