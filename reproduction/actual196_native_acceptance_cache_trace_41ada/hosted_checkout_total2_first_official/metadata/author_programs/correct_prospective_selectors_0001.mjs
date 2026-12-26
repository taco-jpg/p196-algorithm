import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const P='/workspace/scratch/41adaf5a294f/cache_checkout_total2_official_preparation/packet';
const H='history/prospective_selector_correction_0001';
const raw=p=>fs.readFileSync(P+'/'+p,'utf8');
const json=p=>JSON.parse(raw(p));
const pin=s=>{const b=Buffer.from(s);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const put=(p,s)=>{fs.mkdirSync(path.dirname(P+'/'+p),{recursive:true});fs.writeFileSync(P+'/'+p,s)};
const save=(p,v)=>put(p,JSON.stringify(v,null,2)+'\n');
const changed=[];
function remember(p){const s=raw(p);put(H+'/'+p,s);return s;}
function edit(p,from,to,reason){const before=remember(p),count=before.split(from).length-1;if(count!==1)throw Error('Expected one correction: '+p);const after=before.replace(from,to);if(after.replace(to,from)!==before)throw Error('Exact inverse failure');put(p,after);changed.push({path:p,before:pin(before),after:pin(after),from,to,count,reason,forward_inverse:true});}
edit('decoder/decode_owned_official_stdout.js',"const GATE=D+'/official_gate';","const GATE=D+'/checkout_total2_official_gate';",'F01: preserve the donor parser and change the terminal GATE constant to the producer/contract path.');
edit('workflow_draft.yml','/elaboration_repair1_compile/official_gate\n','/elaboration_repair1_compile/checkout_total2_official_gate\n','F02: always-retained artifact selection must include the actual new official gate directory.');
const old=json('reference/current_compile/plan.json');
const seedRaw=remember('plan_seed.prospective.json'),seed=JSON.parse(seedRaw);
seed.compiler_sha256=old.runtime.compiler_sha256;seed.checker_sha256=old.runtime.checker_sha256;
save('plan_seed.prospective.json',seed);changed.push({path:'plan_seed.prospective.json',before:pin(seedRaw),after:pin(raw('plan_seed.prospective.json')),reason:'F03: current compile plan stores exact tool identities under runtime; initial top-level selectors were absent. No tool/source identity changes.',added_fields:{compiler_sha256:seed.compiler_sha256,checker_sha256:seed.checker_sha256}});
const progRaw=remember('metadata/program_pins.json'),prog=JSON.parse(progRaw);
for(const p of ['decoder/decode_owned_official_stdout.js','workflow_draft.yml'])prog[p]=pin(raw(p));
for(const p of ['download_bootstrap_artifacts.py','restore_runtime_portable.py']){const s=raw('helpers/'+p);put(p,s);prog[p]=pin(s);}
save('metadata/program_pins.json',prog);
const hpRaw=remember('hosted_plan.prospective.json'),hp=JSON.parse(hpRaw);
hp.workflow_sha256=prog['workflow_draft.yml'].sha256;hp.diagnostic_decoder_source_sha256=prog['decoder/decode_owned_official_stdout.js'].sha256;
hp.original_compile_artifact=null;hp.original_compile_custody_commit=null;
save('hosted_plan.prospective.json',hp);
for(const p of ['decoder/decoder_contract.json','stdout_export_contract.json','decoder/review_request.json']){
  const before=remember(p),j=JSON.parse(before);j.decoder=prog['decoder/decode_owned_official_stdout.js'];
  if(p==='decoder/review_request.json'){
    j.contract=pin(raw('decoder/decoder_contract.json'));j.required_review_fields.decoder_sha256=j.decoder.sha256;
    j.required_review_fields.decoder_bytes=j.decoder.bytes;j.required_review_fields.decoder_git_blob=j.decoder.git_blob;
    j.required_review_fields.decoder_contract_sha256=j.contract.sha256;
  }else if(p==='stdout_export_contract.json')j.decoder_contract=pin(raw('decoder/decoder_contract.json'));
  save(p,j);
}
const drRaw=remember('derivation.json'),dr=JSON.parse(drRaw);
dr.prepublication_correction={path:H+'/correction.json',prior_exact_derivation_preserved:true,
  original_program_operations:162,original_program_substitutions:252,new_program_operations:2,new_program_substitutions:2,
  cumulative_program_operations:164,cumulative_program_substitutions:254,old_program_comparisons_replayed:0,
  current_program_pins:'metadata/program_pins.json'};
save('derivation.json',dr);
const findings=[
  {id:'F01',finding:'The JS GATE constant ended at /official_gate and was not covered by the initial /official_gate/ replacement. Producer and contract already used the new checkout_total2 path.',resolution:'One literal constant correction, unchanged parser and helpers.'},
  {id:'F02',finding:'The workflow artifact directory ended at /official_gate and required the same terminal path correction.',resolution:'One artifact selection path correction; command, permission and resource boundaries unchanged.'},
  {id:'F03',finding:'The current Cache compile plan stores compiler/checker pins under runtime rather than donor top-level fields; JSON construction omitted both undefined keys.',resolution:'Add the exact existing runtime compiler/checker pins. No reconstruction or execution.'}
];
save(H+'/correction.json',{schema:'p196-cache-official-prospective-selector-correction-v1',status:'PREPUBLICATION_SOURCE_METADATA_FINDINGS_RESOLVED',findings,changed,
  dependent_paths:['metadata/program_pins.json','hosted_plan.prospective.json','decoder/decoder_contract.json','stdout_export_contract.json','decoder/review_request.json','derivation.json'],
  explicit_top_level_bootstrap_aliases:['download_bootstrap_artifacts.py','restore_runtime_portable.py'],
  actual_compile_and_official_slots_remain_null:true,source_only:true,subject_calls:0,decoder_calls:0,original_calls:0,old_validator_replays:0});
console.log(JSON.stringify({status:'THREE_PREPUBLICATION_FINDINGS_RETAINED_AND_RESOLVED',new_program_edits:2,new_tool_selector_fields:2,top_level_bootstrap_aliases:2,actual_object:null,actual_receipt:null}));
