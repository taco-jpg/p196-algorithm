'use strict';
// Exact local-byte recovery only; no subject program or old validator is run.
const fs=require('fs'),path=require('path'),crypto=require('crypto');
const base=path.resolve(__dirname,'..'), old=path.join(base,'frozen_packet'), out=path.join(base,'recovered_exact_draft');
const pin=raw=>{const b=Buffer.from(raw,'utf8');return{bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
const json=x=>JSON.stringify(x,null,2)+'\n';
if(fs.existsSync(out))throw Error('Never overwrite recovered exact custody');
const publicationRaw=fs.readFileSync(path.join(old,'PUBLICATION_PLAN.json'),'utf8');
const plan=JSON.parse(publicationRaw), manifest=new Map(plan.files.map(r=>[r.path,r]));
const embedded=JSON.parse(fs.readFileSync(path.join(old,'packet/metadata/validation_input.json'),'utf8')).files;
const records=[];
const save=(rel,raw)=>{const p=path.join(out,rel);fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,raw,{flag:'wx'});};
function walk(dir,prefix=''){return fs.readdirSync(dir,{withFileTypes:true}).flatMap(e=>e.isDirectory()?walk(path.join(dir,e.name),prefix+e.name+'/'):[prefix+e.name]);}
for(const rel of walk(path.join(old,'packet'))){
 const descriptor=manifest.get(plan.source_prefix+'/'+rel);if(!descriptor)throw Error('No exact saved publication pin for '+rel);
 const raw=fs.readFileSync(path.join(old,'packet',rel),'utf8');
 let exact=null,method=null;
 if(same(pin(raw),descriptor)){exact=raw;method='already_exact';}
 else if(embedded[rel]?.raw&&same(pin(embedded[rel].raw),descriptor)){exact=embedded[rel].raw;method='exact_raw_embedded_before_reset';}
 else if(raw.endsWith('\n')&&same(pin(raw.slice(0,-1)),descriptor)){exact=raw.slice(0,-1);method='one_extra_local_write_LF_removed_only_after_all_three_pins_match';}
 else throw Error('No exact recoverable raw body for '+rel);
 save('packet/'+rel,exact);records.push({path:rel,local_observed:pin(raw),intended:pin(exact),method,readback_exact:same(pin(fs.readFileSync(path.join(out,'packet',rel),'utf8')),descriptor)});
}
for(const name of ['current_consumer_records.json','current_consumer_summary.json']){
 const descriptor=plan.files.find(r=>r.path.endsWith('/first_compile_source_validation/'+name));const raw=fs.readFileSync(path.join(old,'companion',name),'utf8');const exact=same(pin(raw),descriptor)?raw:raw.endsWith('\n')&&same(pin(raw.slice(0,-1)),descriptor)?raw.slice(0,-1):null;if(exact===null)throw Error('No exact retained consumer raw '+name);save('companion/'+name,exact);records.push({path:'companion/'+name,local_observed:pin(raw),intended:pin(exact),method:raw===exact?'already_exact':'one_extra_LF_removed_against_exact_saved_pin',readback_exact:same(pin(fs.readFileSync(path.join(out,'companion',name),'utf8')),descriptor)});
}
const expectedPlan={bytes:291857,sha256:'d3d4dfa62f9db6bb61399ed6e7a7b9bc16e8a23ffaecb463ae3c4dd4c52fe254',git_blob:'b060e8524b77a5a94bcfcfa84c862c03b1ebf6eb'};
const exactPlan=same(pin(publicationRaw),expectedPlan)?publicationRaw:publicationRaw.endsWith('\n')&&same(pin(publicationRaw.slice(0,-1)),expectedPlan)?publicationRaw.slice(0,-1):null;if(exactPlan===null)throw Error('Exact queued publication plan unavailable');save('PUBLICATION_PLAN.json',exactPlan);
records.push({path:'PUBLICATION_PLAN.json',local_observed:pin(publicationRaw),intended:pin(exactPlan),method:publicationRaw===exactPlan?'already_exact':'one_extra_LF_removed_against_exact_saved_pin',readback_exact:same(pin(fs.readFileSync(path.join(out,'PUBLICATION_PLAN.json'),'utf8')),expectedPlan)});
const incident={schema:'p196-finite-label-local-custody-recovery-v1',status:'EXACT_INTENDED_BYTES_RECOVERED_NO_SUBJECT_EXECUTION',source_only:true,observation:'The prior apply_patch local write added one trailing LF to every saved raw file. The unperformed local readback had not yet detected this before the V8 reset. The new correction builder stopped when the observed plan hash did not match the coordinator literal.',failed_builder:'gate_correction_0001/prepare_delta.js',failed_builder_output_directory:'corrected_packet',failed_builder_executable_calls:0,failed_builder_error:"Exact replacement multiplicity: PLAN_SHA = 'a8a23416a65b50c30236876da0ce496a0e5cbe0c6d8a677658b0fbdd4f8baa66' observed 0",original_local_copies_preserved:true,publication_performed:false,recovery_policy:'Use exact surviving embedded raw bytes, or remove exactly one extra LF only when byte length, SHA-256 and Git blob identity all match a previously recorded descriptor. No missing source content is reconstructed.',records,all_readbacks_exact:records.every(r=>r.readback_exact),old_validator_replays:0,subject_calls:0,compiler_calls:0,decoder_calls:0,original_calls:0,provider_calls:0};
save('LOCAL_CUSTODY_RECOVERY.json',json(incident));
console.log(json({out,records:records.length,all_exact:incident.all_readbacks_exact,receipt:pin(json(incident))}));
