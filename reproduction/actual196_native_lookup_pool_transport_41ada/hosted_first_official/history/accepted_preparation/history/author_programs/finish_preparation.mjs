import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const home='/workspace/scratch/41adaf5a294f/pool_transport_official_preparation';
const out=path.join(home,'packet');
const json=x=>JSON.stringify(x,null,2)+'\n';
const pin=s=>{const b=Buffer.from(s);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')};};
const get=name=>fs.readFileSync(path.join(out,name),'utf8');
const put=(name,s)=>{const p=path.join(out,name);fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,s);};
const records=[];
const check=(id,pass,detail=null)=>{records.push({id,pass:Boolean(pass),detail});if(!pass){fs.writeFileSync(path.join(home,'new_delta_failure.json'),json({records}));throw Error(id);}};
const history='history/positional_placeholder_correction_0002/';
const currentPaths=['restore_inputs.py.template','derivations/restore_inputs.py.template.json','run_first_official.py.template','derivations/run_first_official.py.template.json','metadata/build_frozen_inputs.js.template','derivations/metadata/build_frozen_inputs.js.template.json','derivation.json','unchanged_function_spans.json','validation/new_metadata_comparisons.json','source_manifest.json','review_request.json'];
for(const name of currentPaths)put(history+name,get(name));
const priorChecks=JSON.parse(get('validation/new_metadata_comparisons.json'));
check('retain 652 exact earlier comparison records',priorChecks.passed===652&&priorChecks.failed===0&&priorChecks.comparisons.length===652);
const transformations=[];
function appendEdits(name,changes) {
 const old=get(name),derivative=JSON.parse(get('derivations/'+name+'.json'));
 let next=old;const edits=[];
 for(const [from,to,reason] of changes){const count=next.split(from).length-1;check(name+' consumed correction '+reason,count===1);const p=next.indexOf(from);edits.push({from,to,count,positions_before:[p],reason});next=next.replace(from,to);}
 let back=next;
 for(const e of [...edits].reverse()){check(name+' correction inverse '+e.reason,back.slice(e.positions_before[0],e.positions_before[0]+e.to.length)===e.to);back=back.slice(0,e.positions_before[0])+e.from+back.slice(e.positions_before[0]+e.to.length);}
 check(name+' exact prior bytes recovered',back===old);
 derivative.edits.push(...edits);derivative.operations=derivative.edits.length;
 derivative.substitutions=derivative.edits.reduce((n,e)=>n+e.count,0);derivative.derived=pin(next);
 derivative.prepublication_correction={history_prefix:history,prior_derived:pin(old),current_delta_forward_and_inverse:true};
 put(name,next);put('derivations/'+name+'.json',json(derivative));
 transformations.push({path:name,prior:pin(old),current:pin(next),edits});
 return next;
}
const d=JSON.parse(get('derivations/restore_inputs.py.template.json'));
const accepted=get('reference/accepted_recipe/restore_inputs.py');
let independentExpected=accepted;
for(const e of d.edits.filter(e=>e.reason!=='pending genuine binding final_checkout_maximum_bytes')){
 check('restorer retained literal consumes '+e.reason,independentExpected.split(e.from).length-1===e.count);
 independentExpected=independentExpected.split(e.from).join(e.to);
}
independentExpected=independentExpected.replace(/\b3154488\b/g,'__POOL_FINAL_CHECKOUT_MAXIMUM_BYTES__');
const beforeLines=get('restore_inputs.py.template').split('\n'),afterLines=independentExpected.split('\n');
check('same restorer line inventory',beforeLines.length===afterLines.length);
const badLines=beforeLines.map((s,i)=>[s,afterLines[i],i+1]).filter(x=>x[0]!==x[1]);
check('exactly three placeholder lines corrected',badLines.length===3,badLines.map(x=>x[2]));
const restored=appendEdits('restore_inputs.py.template',badLines.map(x=>[x[0],x[1],'exact checkout maximum placeholder line '+x[2]]));
check('corrected restorer equals independent literal reconstruction',restored===independentExpected);
check('all four checkout maximum limits remain',restored.split('__POOL_FINAL_CHECKOUT_MAXIMUM_BYTES__').length-1===4);
check('no donor checkout maximum survives',!/\b3154488\b/.test(restored));
check('retained bounded type checks',restored.includes("type(row['bytes']) is int and 0 <= row['bytes'] <= __POOL_FINAL_CHECKOUT_MAXIMUM_BYTES__"));
check('retained exact maximum selector',restored.includes("index['maximum_payload_bytes'] == __POOL_FINAL_CHECKOUT_MAXIMUM_BYTES__"));
appendEdits('run_first_official.py.template',[["'All original201 protected bytes remain unchanged'","'All original86 protected bytes remain unchanged'",'message count matches unchanged 86 inputs']]);
appendEdits('metadata/build_frozen_inputs.js.template',[['"original_201_input"','"original_86_input"','provenance label matches unchanged 86 inputs']]);
const guard=JSON.parse(fs.readFileSync(path.join(home,'retained_dependency_guard.json'),'utf8')).raw;
check('exact original guard source pin',pin(guard).sha256==='6d2e7277f7428a711c8f91e4f27df0aa989a810648e02d1b2e46ce51ef42dec0');
for(const literal of ["'status': 'PASS_EXACT_ACCEPTED_LOOKUP_FULL_IMPORT_BINDING'","'accepted_dependency_modules': 32","'complete_target_closure': 33","'accepted_module_pins': union","'native_enablement': False"])check('exact original dependency return '+literal,guard.includes(literal));
put('reference/current_compile/require_actual_dependencies.py',guard);
put(history+'incident.json',json({schema:'p196-new-prospective-template-placeholder-correction-v1',
 status:'PREPUBLICATION_AUTHOR_TEXT_FINDING_CORRECTED',
 initial_scan_exposed_two_lines:true,complete_exact_comparison_found_three_lines:true,
 affected_program:'restore_inputs.py.template',affected_lines:badLines.map(x=>x[2]),
 cause:'A numeric placeholder routine replaced identical lines globally, invalidating later retained character offsets.',
 correction:'Three exact current lines now match a separately reconstructed literal replacement of all four original checkout maximum constants.',
 unrelated_changes:['Corrected one coordinator message count and one metadata provenance label from 201 to 86.'],
 earlier_652_raw_comparison_records_retained:true,earlier_comparison_scope:'Exact derivation and known-input checks, not subject execution or Python parsing.',
 all_target_and_accepted_import_bytes_unchanged:true,subject_calls:0,accepted_validator_replays:0,
 decoder_calls:0,compiler_calls:0,original_calls:0}));
const unchanged=JSON.parse(get('unchanged_function_spans.json'));
// Keep only spans whose exact recorded text still occurs as an unchanged top-level slice.
function spans(body){const lines=body.split('\n'),beg=[];lines.forEach((line,i)=>{if(/^(?:async )?def [A-Za-z_]\w*\(/.test(line))beg.push(i);});return beg.map((s,i)=>({name:lines[s].match(/def ([A-Za-z_]\w*)/)[1],text:lines.slice(s,beg[i+1]??lines.length).join('\n')}));}
unchanged.spans=unchanged.spans.filter(x=>{const f=spans(get(x.path)).find(y=>y.name===x.function);return f&&pin(f.text).sha256===x.sha256;});
unchanged.count=unchanged.spans.length;
put('unchanged_function_spans.json',json(unchanged));
const summary=JSON.parse(get('derivation.json'));
for(const row of summary.records){const der=JSON.parse(get('derivations/'+row.path+'.json'));row.derived=der.derived;row.operations=der.operations;row.substitutions=der.substitutions;}
summary.operations=summary.records.reduce((n,x)=>n+x.operations,0);
summary.substitutions=summary.records.reduce((n,x)=>n+x.substitutions,0);
summary.unchanged_function_spans=unchanged.count;
summary.prior_652_checks_preserved_without_replay=pin(get(history+'validation/new_metadata_comparisons.json'));
summary.current_correction=transformations;
put('derivation.json',json(summary));
const decoder=get('decoder/decode_owned_official_stdout.js');
const oldDecoder=get('reference/accepted_recipe/decoder/decode_owned_official_stdout.js');
const decoderDerivation=JSON.parse(get('derivations/decoder/decode_owned_official_stdout.js.json'));
check('decoder remains three literal name edits',decoderDerivation.operations===3 && decoderDerivation.substitutions===7);
check('decoder helper prelude exact',oldDecoder.split('function decodeNativeSignedCaptureSemanticsOwnedOfficialDiagnostics')[0]===decoder.split('function decodeNativeLookupPoolTransportOwnedOfficialDiagnostics')[0]);
check('UTF8 byte-count loop precedes splitting',decoder.indexOf('let originalLogUtf8Bytes=0;')>=0&&decoder.indexOf('originalLogUtf8Bytes>MAX_ORIGINAL_LOG_UTF8_BYTES')<decoder.indexOf('log.split'));
check('reject unpaired UTF16 surrogate source intact',decoder.includes("code>=0xD800&&code<=0xDFFF"));
const currentResult={schema:'p196-pool-prospective-new-delta-comparisons-v1',status:'PASS_NEW_DELTA_COMPARISONS',
 retained_prior_comparisons:652,retained_prior_records:pin(get(history+'validation/new_metadata_comparisons.json')),
 new_comparisons:records,new_passed:records.filter(x=>x.pass).length,new_failed:records.filter(x=>!x.pass).length,
 prior_checks_replayed:false,subject_calls:0,compiler_calls:0,decoder_calls:0,proof_calls:0,original_calls:0};
put('validation/current_delta_comparisons.json',json(currentResult));
put('validation/new_metadata_comparisons.json',json({schema:'p196-pool-prospective-comparison-summary-v1',
 status:'PASS_CURRENT_SOURCE_DELTA_WITH_RETAINED_METADATA_RECORDS',
 retained_earlier_count:652,retained_earlier_record:pin(get(history+'validation/new_metadata_comparisons.json')),
 current_delta_count:currentResult.new_passed,current_delta_record:pin(get('validation/current_delta_comparisons.json')),
 earlier_status_scope:'Exact source inverses and known input metadata. Three malformed placeholders were separately found and corrected before publication.',
 accepted_validator_replays:0,subject_calls:0,original_calls:0}));
put('history/author_programs/build_preparation.mjs',fs.readFileSync(path.join(home,'build_preparation.mjs'),'utf8'));
put('history/author_programs/finish_preparation.mjs',fs.readFileSync(path.join(home,'finish_preparation.mjs'),'utf8'));
function collect(dir=''){const rows=[];for(const item of fs.readdirSync(path.join(out,dir),{withFileTypes:true})){const name=dir?dir+'/'+item.name:item.name;if(item.isDirectory())rows.push(...collect(name));else rows.push({path:name,...pin(get(name))});}return rows.sort((a,b)=>a.path.localeCompare(b.path));}
const manifest=JSON.parse(get('source_manifest.json'));
manifest.files=collect().filter(x=>!['source_manifest.json','review_request.json'].includes(x.path));
manifest.new_delta_comparisons=currentResult.new_passed;
manifest.retained_earlier_comparisons=652;
manifest.prepublication_corrections=['history/inverse_metadata_0001/incident.json',history+'incident.json'];
put('source_manifest.json',json(manifest));
const request=JSON.parse(get('review_request.json'));
request.source_manifest=pin(get('source_manifest.json'));
request.prepublication_metadata_corrections=manifest.prepublication_corrections;
request.retained_earlier_comparison_records=summary.prior_652_checks_preserved_without_replay;
request.current_delta_comparisons=pin(get('validation/current_delta_comparisons.json'));
request.current_delta_comparison_count=currentResult.new_passed;
put('review_request.json',json(request));
const rows=collect();
fs.writeFileSync(path.join(home,'publication_inputs.json'),json({schema:'p196-pool-first-official-prospective-publication-inputs-v1',
 prefix:request.prefix,parent_commit:request.current_target_compile_source,
 parent_root_tree:'cd95502d2988cfd656f9068349ba60b489c3a4eb',rows,
 retained_metadata_checks:652,new_delta_checks:currentResult.new_passed,
 derivations:summary.programs,actual_evidence_pending:true}));
console.log(json({status:'PROSPECTIVE_DELTA_COMPLETE',files:rows.length,retained_checks:652,
 new_checks:currentResult.new_passed,request:pin(get('review_request.json')),manifest:pin(get('source_manifest.json')),
 operations:summary.operations,substitutions:summary.substitutions,unchanged_functions:unchanged.count,
 corrected_restorer:pin(get('restore_inputs.py.template'))}));
