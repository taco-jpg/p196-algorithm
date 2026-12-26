import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

// New literal/metadata delta only. No subject, donor validator, or decoder is evaluated.
const base='/workspace/scratch/41adaf5a294f/pool_transport_official_preparation/packet';
const work='/workspace/scratch/41adaf5a294f/pool_transport_official_ready_correction';
const output=path.join(work,'changed');
const parent='2406206a81bdfc8894da428bb8edf8fd2b670117';
const rootTree='8e59f032711856e56eb2a4d308b41a3e060e6e43';
const ownedTree='bf6c593fec7623252d28a77840269ab0d81715b0';
const prefix='reproduction/actual196_native_lookup_pool_transport_41ada/first_official_preparation';
const history='history/ready_placeholder_correction_0003/';
const coordinator='run_first_official.py.template';
const bad='__POOL_ORIGINAL_READY_BYTES__OL_ORIGINAL_READY_BYTES__';
const good='__POOL_ORIGINAL_READY_BYTES__';
const obsolete='__POOL_FINAL_CHECKOUT_MAXIMUM_BYTES__FINAL_CHECKOUT_MAXIMUM_BYTES__';
const attempt='__POOL_COMPILE_ATTEMPT__';
const json=v=>JSON.stringify(v,null,2)+'\n';
const pin=s=>{const b=Buffer.from(s,'utf8');return {bytes:b.length,
 sha256:crypto.createHash('sha256').update(b).digest('hex'),
 git_blob:crypto.createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')};};
const old=name=>fs.readFileSync(path.join(base,name),'utf8');
const changed={};
const checks=[];
function need(id,pass,detail=null) {
 checks.push({id,pass:Boolean(pass),detail});
 if(!pass){fs.writeFileSync(path.join(work,'new_delta_failure.json'),json({checks}));throw Error(id);}
}
function put(name,text) {
 if(Object.hasOwn(changed,name))throw Error('Repeated output '+name);
 changed[name]=text;
 const file=path.join(output,name);fs.mkdirSync(path.dirname(file),{recursive:true});fs.writeFileSync(file,text);
}
const manifestRaw=old('source_manifest.json'),manifest=JSON.parse(manifestRaw);
const requestRaw=old('review_request.json'),request=JSON.parse(requestRaw);
const parentRows=[...manifest.files,{path:'source_manifest.json',...pin(manifestRaw)},{path:'review_request.json',...pin(requestRaw)}].sort((a,b)=>a.path.localeCompare(b.path));
const rowByPath=new Map(parentRows.map(x=>[x.path,x]));
need('parent source manifest identity',pin(manifestRaw).git_blob==='be92991d88c6b3322d0fbd40f46a24c359776f52'&&pin(manifestRaw).sha256==='821a97b5e9acb87f85a952cb97394d4f758b8ae69095ffd19d61d4a79bb27ff8');
need('parent request identity',pin(requestRaw).git_blob==='d4ce46dc4cd96d7138c20e8ae6b75a419ab50fd5'&&pin(requestRaw).sha256==='4412585166d8060df5e3ac6746d2b73efba3ea8934d93c7f76bb6509296232e1');
need('parent current source paths',parentRows.length===88&&rowByPath.size===88);
const affected=[coordinator,'binding_obligations.json','derivations/'+coordinator+'.json','derivation.json','source_manifest.json','review_request.json'];
for(const name of affected) {
 const body=old(name),p=pin(body),r=rowByPath.get(name);
 need('retained exact affected original '+name,Boolean(r)&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob);
 put(history+name,body);
}
const findingRaw=fs.readFileSync(path.join(work,'independent_finding.json'),'utf8'),finding=JSON.parse(findingRaw),findingPin=pin(findingRaw);
need('exact independent finding body',findingPin.bytes===2053&&findingPin.git_blob==='d624a3dbac7f329e6cbbb8fa364bb92a55683781'&&findingPin.sha256==='497ca83451521a46415468caaf42ca35037c3ca558426a5ac234c0e25c95adb9');
need('finding binds exact parent',finding.reviewed_commit===parent&&finding.path===coordinator&&finding.malformed_token===bad&&finding.required_token===good);
put(history+'independent_finding.json',findingRaw);
const previous=old(coordinator),previousPin=pin(previous);
need('exact reported coordinator source',previousPin.bytes===28827&&previousPin.git_blob==='50fff38e38b38c3f473e1005448c24a2bc99091f'&&previousPin.sha256==='af228e8d0c3c433cf87f4cc8b5b1dc7cc1f6fc68c7e47ac5ddc3a27042894c2e');
const positions=[];let cursor=0;
while((cursor=previous.indexOf(bad,cursor))!==-1){positions.push(cursor);cursor+=bad.length;}
need('exactly two malformed READY tokens',positions.length===2);
const lines=previous.split('\n');
const observedLines=lines.flatMap((line,i)=>line.includes(bad)?[{line:i+1,text:line}]:[]);
need('exact reported line positions and texts',json(observedLines)===json(finding.occurrences));
const current=previous.split(bad).join(good);
need('canonical READY token count after correction',current.split(good).length-1===2);
need('malformed READY token removed from current coordinator',!current.includes(bad));
need('exact byte reduction only',pin(current).bytes===previousPin.bytes-2*(bad.length-good.length));
let inverse=current;
const newPositions=positions.map((p,i)=>p+i*(good.length-bad.length));
for(let i=newPositions.length-1;i>=0;i--){
 const p=newPositions[i];
 need('new literal inverse occurrence '+i,inverse.slice(p,p+good.length)===good);
 inverse=inverse.slice(0,p)+bad+inverse.slice(p+good.length);
}
need('new literal delta restores exact previous bytes',inverse===previous);
const currentLines=current.split('\n');
need('coordinator retains every other line',currentLines.length===lines.length&&currentLines.every((line,i)=>line===lines[i]||finding.occurrences.some(x=>x.line===i+1)&&line===lines[i].replace(bad,good)));
put(coordinator,current);
const programDelta={from:bad,to:good,count:2,positions_before:positions,reason:'Canonical original READY-byte placeholder; independently reported source blocker'};
const cumulativeRaw=old('derivations/'+coordinator+'.json'),cumulative=JSON.parse(cumulativeRaw);
need('cumulative derivation previous endpoint',cumulative.derived.git_blob===previousPin.git_blob&&cumulative.derived.sha256===previousPin.sha256&&cumulative.derived.bytes===previousPin.bytes);
const priorOps=cumulative.operations,priorSubs=cumulative.substitutions;
cumulative.edits.push(programDelta);cumulative.operations+=1;cumulative.substitutions+=2;cumulative.derived=pin(current);
cumulative.current_child_delta={parent_commit:parent,parent_source:previousPin,operations:1,substitutions:2,
 forward_exact:true,inverse_exact:true,prior_derivation_replayed:false,
 independent_finding:findingPin,correction:'ready_placeholder_correction.json'};
need('cumulative only one new source operation',cumulative.operations===priorOps+1&&cumulative.substitutions===priorSubs+2&&json(cumulative.edits.slice(0,-1))===json(JSON.parse(cumulativeRaw).edits));
put('derivations/'+coordinator+'.json',json(cumulative));
const obligationsRaw=old('binding_obligations.json'),obligations=JSON.parse(obligationsRaw);
need('exact reported obligations',pin(obligationsRaw).git_blob==='dab2d11d468c3ff17a0b667931f66086b6cc4201'&&pin(obligationsRaw).sha256==='25129f7a552e75ed136a69164dea8a96127a8b2e8f2f14201267ef0e790f0103');
const removed=[];
obligations.template_tokens.forEach((row,index)=>{if(row.token===bad||row.token===obsolete)removed.push({index,row});});
need('exact two stale declared rows',removed.length===2&&removed.some(x=>x.row.token===bad)&&removed.some(x=>x.row.token===obsolete)&&removed.every(x=>x.row.value===null));
need('canonical READY and checkout obligations already present',obligations.template_tokens.filter(x=>x.token===good).length===1&&obligations.template_tokens.filter(x=>x.token==='__POOL_FINAL_CHECKOUT_MAXIMUM_BYTES__').length===1);
obligations.template_tokens=obligations.template_tokens.filter(x=>x.token!==bad&&x.token!==obsolete);
const attemptRow={path:'freeze_actual_plan.py.template',token:attempt,required_actual_field:'actual_compile_attempt',value:null};
need('compile-attempt provenance is genuinely absent before patch',!obligations.token_provenance.some(x=>x.path===attemptRow.path&&x.token===attempt));
need('actual compile-attempt field is explicitly null',Object.hasOwn(obligations.actual_bindings,'actual_compile_attempt')&&obligations.actual_bindings.actual_compile_attempt===null);
obligations.token_provenance.push(attemptRow);
const backObligations=JSON.parse(json(obligations));
backObligations.token_provenance.pop();
for(const x of removed.slice().sort((a,b)=>a.index-b.index))backObligations.template_tokens.splice(x.index,0,x.row);
need('metadata patch exact inverse',json(backObligations)===obligationsRaw);
need('all actual binding fields unchanged',json(obligations.actual_bindings)===json(JSON.parse(obligationsRaw).actual_bindings));
need('all actual binding fields remain null',Object.values(obligations.actual_bindings).every(x=>x===null));
const templateRows=parentRows.filter(x=>x.path.endsWith('.template')&&!x.path.startsWith('reference/')&&!x.path.startsWith('history/'));
const consumed=[];
for(const row of templateRows){
 const body=row.path===coordinator?current:old(row.path);
 for(const token of new Set(body.match(/__POOL_[A-Z0-9_]+__/g)||[]))consumed.push({path:row.path,token});
}
const consumedNames=[...new Set(consumed.map(x=>x.token))].sort(),declaredNames=obligations.template_tokens.map(x=>x.token).sort();
need('corrected declared token inventory equals actual current templates',json(consumedNames)===json(declaredNames));
need('obsolete checkout token absent from every current template',!consumedNames.includes(obsolete));
need('malformed READY token absent from every current template',!consumedNames.includes(bad));
for(const item of consumed){
 const matches=obligations.token_provenance.filter(x=>x.path===item.path&&x.token===item.token);
 need('complete null token provenance '+item.path+' '+item.token,matches.length===1&&matches[0].value===null);
}
put('binding_obligations.json',json(obligations));
const spans=JSON.parse(old('unchanged_function_spans.json'));
const affectedFunctions=['validate_official_result','execute'];
need('previously recorded unchanged function spans unaffected',!spans.spans.some(x=>x.path===coordinator&&affectedFunctions.includes(x.function)));
const summaryRaw=old('derivation.json'),summary=JSON.parse(summaryRaw);
const r=summary.records.find(x=>x.path===coordinator);
need('summary binds the prior source',r&&r.derived.git_blob===previousPin.git_blob);
r.derived=pin(current);r.operations=cumulative.operations;r.substitutions=cumulative.substitutions;
summary.operations+=1;summary.substitutions+=2;
summary.ready_placeholder_child_delta={parent_commit:parent,independent_finding:findingPin,
 program:coordinator,operations:1,substitutions:2,prior_source:previousPin,current_source:pin(current),
 prior_derivation_records_replayed:false,previous_comparisons_replayed:false};
put('derivation.json',json(summary));
const retainedReports=[
 {path:'history/positional_placeholder_correction_0002/validation/new_metadata_comparisons.json',reported_comparisons:652},
 {path:'validation/current_delta_comparisons.json',reported_comparisons:49}
].map(x=>({...x,...rowByPath.get(x.path),replayed:false}));
need('earlier exact comparison records remain inherited',retainedReports.every(x=>typeof x.git_blob==='string'&&typeof x.sha256==='string'&&!Object.hasOwn(changed,x.path)));
const noChangePaths=['inputs/NativeLookupPoolTransport.lean.txt','inputs/harness/import_inventory.json',
 'inputs/harness/execution_inputs.json','inputs/harness/endpoint_plan.json','reference/current_compile/requirements.json',
 'print_retained_diagnostics.py','decoder/decode_owned_official_stdout.js','decoder/decoder_contract.json',
 'freeze_actual_plan.py.template','run_first_replay.py.template','source_scope.py.inc.template',
 'restore_inputs.py.template','workflow_draft.yml','metadata/prospective_protection_mapping.json'];
for(const name of noChangePaths)need('explicit unchanged subject/protocol/input identity '+name,rowByPath.has(name)&&!Object.hasOwn(changed,name));
const correction={
 schema:'p196-pool-first-official-ready-placeholder-correction-v1',
 status:'READY_PLACEHOLDER_SOURCE_AND_NULL_PROVENANCE_CORRECTED_INDEPENDENT_REVIEW_PENDING',
 parent_commit:parent,parent_root_tree:rootTree,parent_owned_tree:ownedTree,prefix,
 independent_finding:findingPin,parent_source:previousPin,current_source:pin(current),
 program_delta:programDelta,program_operations:1,program_substitutions:2,
 program_delta_forward_exact:true,program_delta_inverse_exact:true,
 metadata_delta:{file:'binding_obligations.json',parent:pin(obligationsRaw),current:pin(json(obligations)),
 removed_declared_token_rows:removed,added_provenance:attemptRow,exact_inverse:true},
 current_template_files:templateRows.map(x=>x.path),current_token_names:consumedNames,
 all_current_token_provenance_rows_present:true,all_current_token_values_null:true,
 retained_prior_comparisons:retainedReports,prior_successful_validators_replayed:false,
 mathematical_source_unchanged:true,accepted_32_import_pairs_unchanged:true,
 prior_86_input_protections_unchanged:true,four_target_endpoints_unchanged:true,
 producer_and_decoder_bytes_unchanged:true,complete_actual_pool_strict_tuple:null,
 actual_pool_object:null,actual_pool_receipt:null,actual_pool_ready:null,
 actual_root_strict_adoption:null,actual_official_binding:null,
 source_program_evaluations:0,compiler_calls:0,decoder_calls:0,fixture_calls:0,
 runtime_calls:0,original_calls:0,proof_calls:0,ref_mutations:0,
 execution_authorized:false,activation_owner:'Root',P196:'UNRESOLVED'
};
put('ready_placeholder_correction.json',json(correction));
put('metadata/repair_ready_placeholders.mjs',fs.readFileSync(path.join(work,'repair_ready_placeholders.mjs'),'utf8'));
const result={schema:'p196-pool-first-official-ready-placeholder-new-delta-checks-v1',
 status:'PASS_NEW_READY_PLACEHOLDER_DELTA_COMPARISONS',parent_commit:parent,
 independent_finding:findingPin,comparisons:checks,passed:checks.filter(x=>x.pass).length,
 failed:checks.filter(x=>!x.pass).length,retained_prior_reports:retainedReports,
 no_prior_validator_or_subject_program_replayed:true,actual_strict_acceptance:null,
 execution_authorized:false,original_calls:0,proof_calls:0};
put('validation/ready_placeholder_correction_checks.json',json(result));
const nextRows=new Map(parentRows.map(x=>[x.path,x]));
for(const [name,text]of Object.entries(changed))nextRows.set(name,{path:name,...pin(text)});
manifest.files=[...nextRows.values()].filter(x=>!['source_manifest.json','review_request.json'].includes(x.path)).sort((a,b)=>a.path.localeCompare(b.path));
manifest.ready_placeholder_correction={parent_commit:parent,receipt:{path:'ready_placeholder_correction.json',...pin(changed['ready_placeholder_correction.json'])},
 new_comparisons:result.passed,prior_metadata_comparisons_replayed:false,
 malformed_ready_occurrences_corrected:2,stale_obligation_rows_removed:2,compile_attempt_provenance_rows_added:1};
put('source_manifest.json',json(manifest));
request.source_manifest=pin(changed['source_manifest.json']);
request.current_ready_placeholder_correction={...manifest.ready_placeholder_correction,
 checks:{path:'validation/ready_placeholder_correction_checks.json',...pin(changed['validation/ready_placeholder_correction_checks.json'])}};
Object.assign(request.required_fields,{
 ready_placeholder_repair_status:'PASS_NATIVE_LOOKUP_POOL_TRANSPORT_READY_PLACEHOLDER_CORRECTION',
 canonical_ready_bytes_guard_occurrences:2,current_declared_template_tokens_exact:true,
 compile_attempt_provenance_bound_to_null:true,previous_successful_validators_replayed:false});
put('review_request.json',json(request));
for(const [name,text]of Object.entries(changed))nextRows.set(name,{path:name,...pin(text)});
const rows=[...nextRows.values()].sort((a,b)=>a.path.localeCompare(b.path));
const preserved=parentRows.map(row=>({original:row.path,pin:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},
 retained_at:Object.hasOwn(changed,row.path)?history+row.path:row.path}));
if(!preserved.every(x=>nextRows.get(x.retained_at)?.git_blob===x.pin.git_blob))throw Error('Every old source identity must remain current or exact history');
const publication={schema:'p196-pool-first-official-ready-correction-publication-inputs-v1',
 repository:'taco-jpg/p196-algorithm',prefix,parent_commit:parent,parent_root_tree:rootTree,parent_owned_tree:ownedTree,
 rows,changed:Object.keys(changed).map(name=>({path:name,...pin(changed[name])})),retained_parent_identities:preserved,
 new_comparisons:result.passed,prior_comparisons_replayed:false,
 actual_pool_strict_tuple:null,execution_authorized:false};
fs.writeFileSync(path.join(work,'publication_inputs.json'),json(publication));
fs.writeFileSync(path.join(work,'changed_raw_bodies.json'),json(changed));
console.log(json({status:'NARROW_READY_CORRECTION_PREPARED',source_paths:rows.length,
 changed_or_new_paths:Object.keys(changed).length,new_comparisons:result.passed,
 prior_source_identities_preserved:preserved.length,
 coordinator:pin(current),obligations:pin(json(obligations)),
 request:pin(changed['review_request.json']),manifest:pin(changed['source_manifest.json']),
 correction:pin(changed['ready_placeholder_correction.json']),checks:pin(changed['validation/ready_placeholder_correction_checks.json'])}));
