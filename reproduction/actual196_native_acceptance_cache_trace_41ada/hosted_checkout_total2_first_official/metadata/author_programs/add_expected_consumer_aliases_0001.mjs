import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const R='/workspace/scratch/41adaf5a294f/cache_checkout_total2_official_preparation',P=R+'/packet';
const pin=b=>({bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')});
const read=p=>JSON.parse(fs.readFileSync(P+'/'+p,'utf8'));
const write=(p,v)=>{const s=Buffer.isBuffer(v)?v:typeof v==='string'?v:JSON.stringify(v,null,2)+'\n';fs.mkdirSync(path.dirname(P+'/'+p),{recursive:true});fs.writeFileSync(P+'/'+p,s);return pin(Buffer.isBuffer(s)?s:Buffer.from(s))};
const history='history/expected_consumer_alias_correction_0001';
for(const name of ['source_manifest.json','review_request.json'])write(history+'/prior_'+name,fs.readFileSync(P+'/'+name));
const finding={schema:'p196-cache-official-independent-source-finding-message-v1',status:'ACCEPTED_SOURCE_PACKAGE_PATH_OMISSION',reviewer:'/root/lean_environment',subject_commit:'e3dc299c7178a9a3eeb10749589d202e3500b486',program:'run_first_official.py',program_pin:{git_blob:'cde7c316e5accbf16a110eca96794e1675839dad',sha256:'45eed820b1ed6c9f2dfc7d9e8471b2e3c15870383f21e002b255555c910ec9a6'},finding:'The coordinator compares freezer outputs to package / expected/plan.json and package / expected/run_first_replay.py. The first immutable packet contains identical bodies named expected_official_plan.json and expected_wrapper.py, but omits the two consumed aliases; it would stop before invoking the official wrapper.',required_correction:'Add the two exact existing Git blobs at the consumed paths and propagate only manifest/request and history.',no_subject_observation:true,subject_calls:0,original_calls:0};
write(history+'/peer_finding.json',finding);
const coordinator=fs.readFileSync(P+'/run_first_official.py','utf8');const checks=[];
const eq=(id,a,b)=>{const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({id,pass,observed:a,expected:b});if(!pass)throw Error(id)};
const added=[];
for(const [source,target]of [['expected_official_plan.json','expected/plan.json'],['expected_wrapper.py','expected/run_first_replay.py']]){
 const b=fs.readFileSync(P+'/'+source),identity=pin(b);
 eq('actual_consumed_path.'+target,coordinator.includes("package / '"+target+"'"),true);
 eq('missing_from_original_immutable_manifest.'+target,read('source_manifest.json').files.some(x=>x.path===target),false);
 write(target,b);eq('new_alias_byte_identity.'+target,pin(fs.readFileSync(P+'/'+target)),identity);
 added.push({path:target,source_path:source,...identity,mode:'100644'});
}
eq('coordinator_unchanged',pin(Buffer.from(coordinator)).sha256,finding.program_pin.sha256);
write(history+'/new_delta_comparisons.json',{schema:'p196-cache-official-expected-alias-new-comparisons-v1',checks,passed:checks.length,failed:0,prior_current_data_1377_passes_replayed:0,programs_changed:0,restoration_map_changed:false,source_only:true,subject_calls:0,original_calls:0});
write(history+'/correction_derivation.json',{schema:'p196-cache-official-consumed-alias-correction-v1',parent_commit:finding.subject_commit,parent_tree:'13b2c5b53c5eda6b8883fcd19906b9add7ffaa6f',added,program_edits:0,restoration_plan_changes:0,expected_output_changes:0,decoder_changes:0,reason:finding.finding,new_original_allowance:0,source_only:true,execution_authorized:false});
write('metadata/author_programs/add_expected_consumer_aliases_0001.mjs',fs.readFileSync(R+'/metadata/add_expected_consumer_aliases_0001.mjs','utf8'));
const oldFrozen=JSON.parse(fs.readFileSync(R+'/frozen_source_paths.json','utf8'));fs.copyFileSync(R+'/frozen_source_paths.json',R+'/publication/frozen_source_paths.before_expected_alias_correction.json');
const rows=new Map(oldFrozen.files.filter(x=>!['source_manifest.json','review_request.json'].includes(x.path)).map(x=>[x.path,x]));
for(const row of added)rows.set(row.path,{path:row.path,bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob,mode:'100644'});
for(const name of fs.readdirSync(P+'/'+history)){const p=history+'/'+name;rows.set(p,{path:p,...pin(fs.readFileSync(P+'/'+p)),mode:'100644'});}
const program='metadata/author_programs/add_expected_consumer_aliases_0001.mjs';rows.set(program,{path:program,...pin(fs.readFileSync(P+'/'+program)),mode:'100644'});
const manifest=read('source_manifest.json');manifest.parent_commit=finding.subject_commit;manifest.parent_tree='13b2c5b53c5eda6b8883fcd19906b9add7ffaa6f';
manifest.original_strict_adoption_commit='45b84cff4c752498be5677efd46b444a6ba7d15f';manifest.files=[...rows.values()].sort((a,b)=>a.path<b.path?-1:1);manifest.files_count=manifest.files.length;
manifest.expected_consumer_alias_correction={path:history+'/correction_derivation.json',...pin(fs.readFileSync(P+'/'+history+'/correction_derivation.json'))};
const mp=write('source_manifest.json',manifest),request=read('review_request.json');request.source_manifest=mp;request.required_review_fields.source_manifest_sha256=mp.sha256;
request.expected_consumer_alias_correction=manifest.expected_consumer_alias_correction;request.current_executable_data_changes_from_prior_frozen_packet=0;request.exact_source_consumer_aliases_added=2;
const rp=write('review_request.json',request),complete=[...manifest.files,{path:'source_manifest.json',...mp,mode:'100644'},{path:'review_request.json',...rp,mode:'100644'}].sort((a,b)=>a.path<b.path?-1:1);
const next={...oldFrozen,parent_commit:manifest.parent_commit,parent_tree:manifest.parent_tree,files:complete,path_count:complete.length,current_request:rp,manifest:mp,publication_status:'EXPECTED_CONSUMER_ALIAS_CORRECTED_CHILD_PENDING_PUBLICATION'};
fs.writeFileSync(R+'/frozen_source_paths.json',JSON.stringify(next,null,2)+'\n');
console.log(JSON.stringify({checks:checks.length,aliases:added,paths:complete.length,manifest:mp,request:rp,programs_changed:0}));
