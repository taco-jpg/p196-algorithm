'use strict';
// Source/data construction only. Never import or execute a subject program.
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const base = path.resolve(__dirname, '..');
const prior = path.join(base, 'recovered_exact_draft', 'packet');
const out = path.join(base, 'corrected_gate_packet', 'packet');
const history = 'history/prepublication_checkout_gate_correction_0001/';
const json = value => JSON.stringify(value, null, 2) + '\n';
const pin = raw => { const b = Buffer.from(raw, 'utf8'); return {bytes:b.length, sha256:crypto.createHash('sha256').update(b).digest('hex'), git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob ' + b.length + '\0'),b])).digest('hex')}; };
const read = name => fs.readFileSync(path.join(prior, name), 'utf8');
const put = (name, raw) => { const p=path.join(out,name); fs.mkdirSync(path.dirname(p),{recursive:true}); fs.writeFileSync(p,raw,{flag:'wx'}); return pin(raw); };
if(fs.existsSync(out)) throw Error('Never replace an already created source-correction packet');
fs.cpSync(prior, out, {recursive:true,errorOnExist:true,force:false});
const replaced = [];
const rewrite = (name, raw) => { const old=fs.readFileSync(path.join(out,name),'utf8'); put(history+name,old); fs.writeFileSync(path.join(out,name),raw); replaced.push({path:name,before:pin(old),after:pin(raw)}); };
const replaceExact = (raw, from, to, count) => { if(!from || !to) throw Error('Nonempty exact literal required'); const n=raw.split(from).length-1; if(n!==count) throw Error('Exact replacement multiplicity: '+from+' observed '+n); const next=raw.split(from).join(to); if(next.split(to).join(from)!==raw) throw Error('New literal inverse mismatch'); return next; };
const index=JSON.parse(read('checkout_payload_index.json'));
const actual={count:index.entries.length,total:index.entries.reduce((s,r)=>s+r.bytes,0),maximum:Math.max(...index.entries.map(r=>r.bytes))};
const ops=[
 {from:"len(index['entries']) == 55",to:"len(index['entries']) == "+actual.count,count:1},
 {from:"len(actual) == index['entry_count'] == 55",to:"len(actual) == index['entry_count'] == "+actual.count,count:1},
 {from:"index['total_payload_bytes'] == 6647199",to:"index['total_payload_bytes'] == "+actual.total,count:1}
];
const originalRestorer=read('restore_inputs.py');
let correctedRestorer=originalRestorer;
for(const op of ops) correctedRestorer=replaceExact(correctedRestorer,op.from,op.to,op.count);
rewrite('restore_inputs.py',correctedRestorer);
const oldPlan=JSON.parse(read('plan.json')), plan=JSON.parse(read('plan.json'));
plan.restorer_sha256=pin(correctedRestorer).sha256;
const planRaw=json(plan); rewrite('plan.json',planRaw);
const oldCoordinator=read('run_first_compile.py');
const coordinator=replaceExact(oldCoordinator,"PLAN_SHA = '"+pin(read('plan.json')).sha256+"'","PLAN_SHA = '"+pin(planRaw).sha256+"'",1);
rewrite('run_first_compile.py',coordinator);
const rd=JSON.parse(read('derivations/restore_inputs.py.json'));
rd.operations.push(...ops);rd.operation_count+=ops.length;rd.substitution_count+=ops.reduce((s,r)=>s+r.count,0);rd.derived=pin(correctedRestorer);
rd.retained_prior_derivative={operation_count:10,substitution_count:14,comparisons_replayed:false};
rd.new_delta={operation_count:3,substitution_count:3,exact_forward:true,exact_inverse:true};
rewrite('derivations/restore_inputs.py.json',json(rd));
const cd=JSON.parse(read('derivations/coordinator_source_spans.json'));
let patchChanges=0;
for(const row of cd.patches){const from="PLAN_SHA = '"+pin(read('plan.json')).sha256+"'";if(row.new.includes(from)){row.new=replaceExact(row.new,from,"PLAN_SHA = '"+pin(planRaw).sha256+"'",1);patchChanges++;}}
if(patchChanges!==1) throw Error('One existing source-span patch must carry the coordinator plan pin');
cd.derived=pin(coordinator);cd.current_pin_correction={same_length_only:true,old_plan_sha256:pin(read('plan.json')).sha256,new_plan_sha256:pin(planRaw).sha256,accepted_derivative_replayed:false};
rewrite('derivations/coordinator_source_spans.json',json(cd));
const dispatch=JSON.parse(read('activation_dispatch_contract.json'));
dispatch.digest_bindings.restorer_sha256=pin(correctedRestorer).sha256;
dispatch.digest_bindings.plan_sha256=pin(planRaw).sha256;
dispatch.digest_bindings.coordinator_sha256=pin(coordinator).sha256;
rewrite('activation_dispatch_contract.json',json(dispatch));
const notes=JSON.parse(read('history/preparation_notes.json'));
notes.records.push({id:'META006',phase:'Additional executable literal-to-current-fixture review before publication',finding:'Two checkout count literals still required 55 and the total-byte literal required 6647199 although the exact current index requires 63 and 6970644.',limited_prior_results:{source_data_comparisons:1962,current_consumer_comparisons:410,failed:0,coverage_gap:'Those completed comparisons did not compare these three executable predicates with the current index. They remain preserved historical results, not evidence for the corrected literals.',replayed:false},resolution:'Three exact literal substitutions in the restorer plus only dependent plan/coordinator/metadata pins. Maximum size 3154488, all input records, source, dependencies and resource limits remain unchanged.',operations:ops,old:pin(originalRestorer),new:pin(correctedRestorer),subject_calls:0,restoration_calls:0,original_calls:0,provider_mutations:0});
rewrite('history/preparation_notes.json',json(notes));
put(history+'prior_publication_plan.json',fs.readFileSync(path.join(base,'recovered_exact_draft/PUBLICATION_PLAN.json'),'utf8'));
put(history+'prior_consumer_records.json',fs.readFileSync(path.join(base,'recovered_exact_draft/companion/current_consumer_records.json'),'utf8'));
put(history+'prior_consumer_summary.json',fs.readFileSync(path.join(base,'recovered_exact_draft/companion/current_consumer_summary.json'),'utf8'));
const priorCoverage={schema:'p196-finite-label-retained-metadata-coverage-v1',source_only:true,old_source_data:{records:'metadata/validation_records.json',summary:'metadata/validation_summary.json',input:'metadata/validation_input.json',program:'metadata/validate_current_source.js',comparisons:1962,retained_unmodified:true,replayed:false},old_consumer:{records:history+'prior_consumer_records.json',summary:history+'prior_consumer_summary.json',comparisons:410,retained_unmodified:true,replayed:false},disclosed_uncovered_executable_gates:ops.map(o=>o.from),current_executable_gate_review:'Separate new metadata-only comparisons are required; none of the retained historical results is relabeled as a current executable-gate check.',execution_authorized:false,all_subject_calls:0};
put('metadata/retained_validation_scope_notice.json',json(priorCoverage));
const delta={schema:'p196-finite-label-checkout-gate-source-delta-v1',source_only:true,prior_never_published:true,prior_restorer:pin(originalRestorer),current_restorer:pin(correctedRestorer),actual_current_index:pin(read('checkout_payload_index.json')),actual_index_values:actual,operations:ops,operation_count:3,substitution_count:3,exact_forward:true,exact_inverse:true,dependency_pin_changes:replaced,source_and_all_input_records_unchanged:true,accepted_comparison_replays:0,subject_calls:0,compiler_calls:0,decoder_calls:0,original_calls:0,provider_calls:0,ref_mutations:0};
put('derivations/checkout_executable_gate_correction_0001.json',json(delta));
put('metadata/prepare_checkout_gate_correction.js',fs.readFileSync(__filename,'utf8'));
console.log(json({status:'NEW_SOURCE_DELTA_PREPARED_ONLY',actual,restorer:pin(correctedRestorer),plan:pin(planRaw),coordinator:pin(coordinator),out,changed_paths:replaced.map(r=>r.path),all_subject_calls:0}));
