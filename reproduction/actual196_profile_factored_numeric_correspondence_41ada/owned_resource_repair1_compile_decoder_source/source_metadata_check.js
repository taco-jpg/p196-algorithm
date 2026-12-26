const checks=[];
function check(label,ok){checks.push({label,pass:ok===true});if(!ok)throw Error(label);}
function ident(raw){return H.identity(raw);}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
const raw=input.raw, ids=input.ids;
for(const name of Object.keys(raw)){
 const got=ident(raw[name]);
 for(const field of ['sha256','bytes','git_blob'])check('input '+name+' '+field,got[field]===ids[name][field]);
}
let forward=raw.parent_decoder;
for(const [i,e] of input.edits.entries()){
 check('decoder edit '+i+' before',same(ident(forward),e.before));
 check('decoder edit '+i+' count',forward.split(e.from).length-1===e.count);
 check('decoder edit '+i+' inserted literal absent',!forward.includes(e.to));
 forward=forward.split(e.from).join(e.to);
 check('decoder edit '+i+' after',same(ident(forward),e.after));
}
check('decoder exact forward',forward===raw.decoder);
let inverse=raw.decoder;
for(const [i,e] of [...input.edits].reverse().entries()){
 check('decoder inverse '+i+' count',inverse.split(e.to).length-1===e.count);
 inverse=inverse.split(e.to).join(e.from);
}
check('decoder exact inverse',inverse===raw.parent_decoder);
check('five decoder operations',input.edits.length===5);
check('six decoder substitutions',input.edits.reduce((a,e)=>a+e.count,0)===6);
for(const h of input.helpers){
 check('helper '+h.name+' original',raw.parent_decoder.includes(h.raw));
 check('helper '+h.name+' unchanged',raw.decoder.includes(h.raw));
 for(const field of ['sha256','bytes','git_blob'])check('helper '+h.name+' '+field,ident(h.raw)[field]===h[field]);
}
let producerForward=raw.parent_producer;
for(const [i,e] of input.producer_edits.entries()){
 check('producer '+i+' from count',producerForward.split(e.from).length-1===e.count);
 check('producer '+i+' new literal absent',!producerForward.includes(e.to));
 producerForward=producerForward.split(e.from).join(e.to);
}
check('producer four literal operations',input.producer_edits.length===4);
check('producer exact forward',producerForward===raw.producer);
let producerInverse=raw.producer;
for(const e of [...input.producer_edits].reverse())producerInverse=producerInverse.split(e.to).join(e.from);
check('producer exact inverse',producerInverse===raw.parent_producer);
function decoderRoles(source){
 const vars={};
 for(const line of source.split('\n')){
  let m=line.match(/^  const (ROOT|D|STATE|STAGING|ATTEMPT|PACKAGE)=(.*);$/);
  if(!m)continue;
  const [_,name,value]=m;
  let v=value.match(/^'([^']*)'$/);
  if(v)vars[name]=v[1];
  else {
   v=value.match(/^([A-Z]+)\+'([^']*)'$/);
   check('decoder fixed path expression '+name,!!v&&typeof vars[v[1]]==='string');
   vars[name]=vars[v[1]]+v[2];
  }
 }
 check('six decoder path declarations',Object.keys(vars).length===6);
 const match=source.match(/  const selections=\[([\s\S]*?)\n  \];/);
 check('decoder fixed selection block',!!match);
 const roles=[];
 for(const line of match[1].split('\n').filter(s=>s.trim())){
  const m=line.match(/^    \['([^']+)',([A-Z]+)\+'([^']*)'\],?$/);
  check('decoder literal selection syntax '+roles.length,!!m&&typeof vars[m[2]]==='string');
  roles.push({role:m[1],path:vars[m[2]]+m[3]});
 }
 return {vars,roles};
}
function producerRoles(source){
 const vars={workspace:'/home/runner/work/p196-algorithm/p196-algorithm'};
 for(const line of source.split('\n')){
  const m=line.match(/^(PACKAGE|ROOT|D|STATE|STAGING|ATTEMPT) = (.*)$/);
  if(!m)continue;
  const name=m[1],value=m[2];
  let v=value.match(/^'([^']*)'$/)||value.match(/^Path\('([^']*)'\)$/);
  if(v)vars[name]=v[1];
  else{
   v=value.match(/^([A-Z]+) \/ '([^']*)'$/);
   check('producer fixed path expression '+name,!!v&&typeof vars[v[1]]==='string');
   vars[name]=vars[v[1]]+'/'+v[2];
  }
 }
 vars.package=vars.workspace+'/'+vars.PACKAGE;
 const match=source.match(/    selections = \[([\s\S]*?)\n    \]/);
 check('producer fixed selection block',!!match);
 const roles=[];
 for(const line of match[1].split('\n').filter(s=>s.trim())){
  const m=line.match(/^        \('([^']+)', ([A-Za-z]+) \/ '([^']*)', ([A-Za-z]+)\),?$/);
  check('producer literal selection syntax '+roles.length,!!m&&typeof vars[m[2]]==='string'&&typeof vars[m[4]]==='string');
  roles.push({role:m[1],path:vars[m[2]]+'/'+m[3]});
 }
 return {vars,roles};
}
const d=decoderRoles(raw.decoder),p=producerRoles(raw.producer),c=input.contract,plan=JSON.parse(raw.plan),manifest=JSON.parse(raw.ops_manifest),peer=JSON.parse(raw.parent_peer);
check('23 decoder roles',d.roles.length===23);
check('23 producer roles',p.roles.length===23);
check('23 contract roles',c.fixed_roles.length===23);
check('unique decoder roles',new Set(d.roles.map(r=>r.role)).size===23);
for(let i=0;i<23;i++){
 check('role '+i+' decoder/producer',d.roles[i].role===p.roles[i].role);
 check('path '+i+' decoder/producer',d.roles[i].path===p.roles[i].path);
 check('role '+i+' decoder/contract',d.roles[i].role===c.fixed_roles[i].role);
 check('path '+i+' decoder/contract',d.roles[i].path===c.fixed_roles[i].path);
}
check('expected new protocol input',raw.decoder.includes("v.schema==='"+c.producer_protocol+"'"));
check('expected new protocol output',raw.decoder.includes("return {schema:'"+c.decoded_result_schema+"'"));
check('expected new entry point',raw.decoder.includes("function "+c.decoder_function+"(log) {"));
check('producer protocol',raw.producer.includes("'schema': '"+c.producer_protocol+"'"));
for(const [field,value] of Object.entries({maximum_file_bytes:2097152,maximum_total_bytes:8388608,chunk_bytes:3072})){
 check('contract bound '+field,c[field]===value);
 check('plan bound '+field,plan.stdout_diagnostic[field]===value);
}
check('producer per-file bound',raw.producer.includes('MAX_FILE_BYTES = 2 * 1024 * 1024'));
check('producer total bound',raw.producer.includes('MAX_TOTAL_BYTES = 8 * 1024 * 1024'));
check('producer chunk bound',raw.producer.includes('CHUNK_BYTES = 3072'));
check('decoder file guards unchanged',raw.decoder.includes('v.bytes<=2097152&&total+v.bytes<=8388608'));
check('plan 23 paths',plan.stdout_diagnostic.fixed_paths===23);
check('plan producer hash',plan.stdout_diagnostic.sha256===ids.producer.sha256);
const row=manifest.files.find(f=>f.path==='print_retained_diagnostics.py');
check('manifest unique producer row',manifest.files.filter(f=>f.path==='print_retained_diagnostics.py').length===1);
for(const field of ['sha256','bytes','git_blob'])check('manifest producer '+field,row[field]===ids.producer[field]);
check('contract decoder hash',c.decoder_sha256===ids.decoder.sha256);
check('contract decoder Git',c.decoder_git_blob===ids.decoder.git_blob);
check('contract producer hash',c.producer_sha256===ids.producer.sha256);
check('contract producer Git',c.producer_git_blob===ids.producer.git_blob);
check('contract producer bytes',c.producer_bytes===ids.producer.bytes);
check('contract plan hash',c.plan_sha256===ids.plan.sha256);
check('contract manifest hash',c.source_manifest_sha256===ids.ops_manifest.sha256);
check('contract prepared commit',c.hosted_source_commit==='e69c5d4d6f49613f742de67916c0007e998579d5');
check('contract expected activation',c.expected_activation_source_commit==='0a974d511d3ae9093137a68ad92d0a466399e0f1');
check('prepared source identity',JSON.parse(raw.prepared_commit).sha===c.hosted_source_commit);
const activated=JSON.parse(raw.activation_commit);
check('actual published activation identity only',activated.sha===c.expected_activation_source_commit);
check('exact activation parent',activated.parents.length===1&&activated.parents[0].sha===c.hosted_source_commit);
check('exact activation tree',activated.tree.sha===c.expected_activation_tree);
check('new hosted prefix',c.hosted_prefix===plan.package&&d.vars.PACKAGE.endsWith('/'+c.hosted_prefix));
check('parent source peer consumed decoder',peer.decoder_sha256===ids.parent_decoder.sha256&&peer.binding_contract_sha256===ids.parent_contract.sha256);
check('parent peer source status',peer.status==='PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_OWNED_FIRST_COMPILE_STDOUT_DECODER_SOURCE');
check('parent explicitly consumed',c.parent_decoder_consumed===true&&c.parent_original_intake_closed===true);
check('mandatory fresh binding and review',c.actual_binding_and_independent_review_required_before_decode===true);
check('Root sole owner',c.original_intake_owner==='Root');
for(const key of input.null_fields)check('unbound '+key,c[key]===null);
for(const key of ['decoder_invocations','original_log_reads','artifact_downloads','archive_scans','proof_calls'])check('zero current '+key,c[key]===0);
return {
 schema:'p196-factored-resource-repair1-decoder-source-metadata-checks-v1',
 status:'PASS_SOURCE_METADATA_ONLY',
 checks:checks.length,passed:checks.filter(c=>c.pass).length,failed:0,
 decoder:ids.decoder,producer:ids.producer,
 operations:input.edits.length,substitutions:input.edits.reduce((a,e)=>a+e.count,0),
 unchanged_helpers:input.helpers.map(({raw,...r})=>r),
 roles:d.roles,maximum_file_bytes:c.maximum_file_bytes,maximum_total_bytes:c.maximum_total_bytes,chunk_bytes:c.chunk_bytes,
 subject_source_evaluations:0,decoder_invocations:0,fixture_calls:0,original_log_reads:0,artifact_downloads:0,archive_scans:0,proof_calls:0,
 check_records:checks
};
