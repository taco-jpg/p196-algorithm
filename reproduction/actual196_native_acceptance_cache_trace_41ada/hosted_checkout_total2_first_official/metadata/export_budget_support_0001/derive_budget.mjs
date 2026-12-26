import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

// New JSON/length arithmetic only. No producer, decoder, subject, fixture, runtime,
// Python parser, compiler, proof or previously accepted validator is evaluated.
const R='/workspace/scratch/41adaf5a294f/cache_checkout_total2_official_preparation';
const P=R+'/packet',O=R+'/budget_support_0001';
fs.mkdirSync(O,{recursive:true});
if(fs.existsSync(O+'/export_budget.json'))throw Error('Budget already produced; retain, do not replay');
const raw=p=>fs.readFileSync(P+'/'+p);
const json=p=>JSON.parse(raw(p).toString('utf8'));
const pin=b=>{b=Buffer.isBuffer(b)?b:Buffer.from(b);return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')}};
const save=(name,obj)=>fs.writeFileSync(O+'/'+name,JSON.stringify(obj,null,2)+'\n');
const inputs=['print_retained_diagnostics.py','decoder/decode_owned_official_stdout.js','decoder/decoder_contract.json','expected_official_plan.json','plan.json','requirements.json','metadata/expected_full_protection_map.json','run_first_replay.py.template','replay_owned_module.py','run_first_official.py','freeze_actual_plan.py','original_compile_evidence/native_runtime_ready.json'];
const inputPins=inputs.map(p=>({path:p,...pin(raw(p))}));
const contract=json('decoder/decoder_contract.json'),expected=json('expected_official_plan.json'),plan=json('plan.json'),req=json('requirements.json');
const map=json('metadata/expected_full_protection_map.json').protected_files;
const closure=expected.closures.NativeAcceptanceCacheTrace;
const restoredMap=Object.fromEntries(req.destinations.map(row=>[row.path,row.sha256]));
const prettyBytes=x=>Buffer.byteLength(JSON.stringify(x,null,2)+'\n');
const stats={plan_file_count:Object.keys(expected.files).length,restoration_paths:req.destinations.length,wrapper_protection_keys:Object.keys(map).length,closure_modules:Object.keys(closure).length,expected_plan_bytes:raw('expected_official_plan.json').length,closure_pretty_bytes:prettyBytes(closure),full_map_pretty_bytes:prettyBytes(map),restored_map_pretty_bytes:prettyBytes(restoredMap),maximum_role_bytes:Math.max(...contract.fixed_roles.map(r=>Buffer.byteLength(r.role))),maximum_path_bytes:Math.max(...contract.fixed_roles.map(r=>Buffer.byteLength(r.path)))};
const checks=[];
const check=(id,condition,details)=>{checks.push({id,pass:!!condition,...details});if(!condition)throw Error(id)};
check('current_scope_for_budget',stats.plan_file_count===299&&stats.restoration_paths===299&&stats.wrapper_protection_keys===367&&stats.closure_modules===35,{observed:stats});
check('fixed_roles25',contract.fixed_roles.length===25,{observed:contract.fixed_roles.length});
check('source_caps_as_frozen',contract.maximum_file_bytes===4194304&&contract.maximum_total_bytes===16777216&&contract.chunk_bytes===3072&&contract.maximum_input_utf8_bytes===67108864,{observed:{file:contract.maximum_file_bytes,total:contract.maximum_total_bytes,chunk:contract.chunk_bytes,log:contract.maximum_input_utf8_bytes}});
const absent=new Set(['coordinator_failure','restoration_failure','new_runtime_failed']);
const originalReadyBytes=raw('original_compile_evidence/native_runtime_ready.json').length;
const auditSourceBytes=Buffer.byteLength('import '+plan.module+'\n'+plan.endpoints.map(x=>'#print axioms '+x).join('\n')+'\n');
const invocationModel=2*(stats.full_map_pretty_bytes+4*(stats.wrapper_protection_keys+2))+stats.closure_pretty_bytes+65536;
const stageModel=2*(stats.closure_pretty_bytes+4*(stats.closure_modules+2))+65536;
const reportModel=stats.closure_pretty_bytes+65536;
const restoredModel=stats.restored_map_pretty_bytes+4*(stats.restoration_paths+2)+16384;
const envelopes={
 coordinator_context:[1048576,'Assumed ceiling for the three provider metadata responses, dispatch and review bindings; source has no one-MiB API-response cap.'],
 official_started:[8192,'Allowance for fixed metadata and future run/source digits.'],
 restoration_driver_log:[16384,'Assumed successful restoration driver output ceiling, not enforced by that child process.'],
 restoration_started:[8192,'Allowance for fixed status/hash/counters.'],
 runtime_restoration_log:[131072,'Assumed successful runtime-only restoration output ceiling.'],
 runtime_layout_receipt:[16384,'Allowance for fixed runtime pins and bounded successful tool-probe records; actual bytes remain unknown.'],
 download_receipt:[32768,'Assumed ceiling for the two declared artifact download result records.'],
 restored_inputs:[restoredModel,'Exact current 299-row absolute path/hash map serialization plus indentation and 16-KiB scalar/trace-identity allowance.'],
 new_runtime_ready:[131072,'Assumed successful fresh runtime READY record ceiling; actual body remains unknown.'],
 original_runtime_ready:[originalReadyBytes,'Exact retained original READY bytes; no future generation.','EXACT_RETAINED_BODY'],
 actual_plan_freeze_log:[8192,'Allowance for the fixed-source freezer metadata receipt printed once.'],
 actual_freeze_receipt:[8192,'Allowance for fixed-source plan/wrapper/input hash descriptors and counts.'],
 official_invocation_started:[8192,'Allowance for fixed hashes, future source/run identity and zero recompilation counters.'],
 official_wrapper_log:[stageModel+65536,'Successful helper prints its receipt and imported audit text; allowance based on the stage-receipt model plus 64 KiB.'],
 official_invocation:[invocationModel,'Two exact 367-key protection-map serializations, one 35-pair closure, indentation allowances and 64 KiB of scalar/path/audit metadata.'],
 official_stage_receipt:[stageModel,'Two exact 35-pair closure serializations, indentation allowances and 64 KiB for fixed commands/environment, hashes, endpoints and numeric timing fields.'],
 official_kernel_log:[4096,'Expected success is the single replaying-module line; whitespace/output allowance is assumed, not a proven tool-output bound.'],
 imported_axiom_log:[16384,'Assumed allowance for four ordered allowed-axiom statements and whitespace; exact content is validated only after the real run.'],
 imported_axiom_source:[auditSourceBytes,'Exact literal import plus four qualified #print axioms lines from the frozen plan.','EXACT_SOURCE_DERIVED_BYTES'],
 official_execution_report:[reportModel,'One exact 35-pair closure plus 64 KiB of frozen bindings, four axiom rows and future identity fields.'],
 coordinator_completion:[8192,'Allowance for fixed completion hashes/status and zero-repeat counters.'],
 actual_official_plan:[stats.expected_plan_bytes,'Exact reviewed expected plan bytes, required equal to the future freezer output.','EXACT_SOURCE_DERIVED_BYTES']
};
const rows=contract.fixed_roles.map(({role,path})=>{
 if(absent.has(role))return {role,path,success_presence:'ABSENT_EXPECTED_ON_SUCCESS',modeled_raw_bytes:0,modeled_base64_bytes:0,modeled_chunks:0,basis:'Only failure records are expected absent; absence itself is not proof acceptance.'};
 const e=envelopes[role];if(!e)throw Error('Unmodeled role '+role);
 return {role,path,success_presence:'PRESENT_REQUIRED_FOR_COMPLETE_SUCCESS_CUSTODY',model_kind:e[2]??'CONDITIONAL_SIZE_ALLOWANCE',modeled_raw_bytes:e[0],modeled_base64_bytes:4*Math.ceil(e[0]/3),modeled_chunks:Math.ceil(e[0]/3072),basis:e[1]};
});
for(const row of rows)check('per_role_envelope_fits.'+row.role,row.modeled_raw_bytes<=contract.maximum_file_bytes,{raw:row.modeled_raw_bytes,cap:contract.maximum_file_bytes});
const rawSum=rows.reduce((n,r)=>n+r.modeled_raw_bytes,0),base64Sum=rows.reduce((n,r)=>n+r.modeled_base64_bytes,0),chunkSum=rows.reduce((n,r)=>n+r.modeled_chunks,0);
const present=rows.filter(r=>r.success_presence.startsWith('PRESENT')).length;
const modelFrames=2+2*present+absent.size+chunkSum;
check('success_model22present3absent',present===22&&absent.size===3,{present,absent:absent.size});
check('aggregate_success_envelope_fits',rawSum<=contract.maximum_total_bytes,{raw_sum:rawSum,total_cap:contract.maximum_total_bytes});
check('3072chunks_add_no_internal_base64_padding',3072%3===0,{chunk_bytes:3072});
check('independent_padding_not_global_rounding',base64Sum>=4*Math.ceil(rawSum/3),{per_file_base64:base64Sum,one_global_rounding:4*Math.ceil(rawSum/3),difference:base64Sum-4*Math.ceil(rawSum/3)});
const maximumPresent=25,totalCap=16777216,wholeCap=67108864;
const chunksBound=Math.ceil(totalCap/3072)+(maximumPresent-1);
const base64Bound=4*Math.ceil(totalCap/3)+4*(maximumPresent-1);
const framesBound=chunksBound+2*maximumPresent+2;
const frameOverheadBudget=2048,terminalInventoryBudget=65536;
const protocolBound=base64Bound+framesBound*frameOverheadBudget+terminalInventoryBudget;
// Frozen ASCII role/path spellings, 128-char error_class, at-most-16-digit safe
// integer sizes and 64-character digests fit the deliberately loose budgets.
const headerScalarAndPunctuationAllowance=512;
const individualHeaderBound=stats.maximum_path_bytes+stats.maximum_role_bytes+128+16+64+headerScalarAndPunctuationAllowance;
const terminalRecordsBound=25*individualHeaderBound+2048;
check('individual_fixed_frame_metadata_budget',individualHeaderBound<=frameOverheadBudget,{estimated_explicit_field_bound:individualHeaderBound,budget:frameOverheadBudget});
check('terminal_inventory_metadata_budget',terminalRecordsBound<=terminalInventoryBudget,{bounded_records_and_overhead:terminalRecordsBound,budget:terminalInventoryBudget});
check('protocol_cap_leaves_provider_allowance',protocolBound<wholeCap,{protocol_bound:protocolBound,whole_log_cap:wholeCap,unallocated_bytes:wholeCap-protocolBound});
const modelProtocol=base64Sum+modelFrames*frameOverheadBudget+terminalInventoryBudget;
const budget={
 schema:'p196-cache-checkout-total2-first-official-export-budget-v1',status:'SOURCE_AND_CURRENT_MAP_BUDGET_ONLY_UNEXECUTED',
 author_support_only:true,final_independent_operations_review:false,input_records:inputPins,current_map_statistics:stats,
 enforced_caps:{per_file_raw_bytes:4194304,total_exported_raw_bytes:16777216,chunk_bytes:3072,decoder_complete_original_UTF8_bytes:67108864},
 success_model:{rows,expected_present_roles:present,expected_absent_roles:[...absent],modeled_raw_bytes:rawSum,modeled_base64_bytes:base64Sum,modeled_chunks:chunkSum,modeled_frames:modelFrames,modeled_protocol_bytes_with_loose_metadata_budgets:modelProtocol,raw_cap_margin:totalCap-rawSum,largest_modeled_body:Math.max(...rows.map(x=>x.modeled_raw_bytes)),largest_file_cap_margin:4194304-Math.max(...rows.map(x=>x.modeled_raw_bytes)),conditional_on_every_allowance:true},
 conservative_frozen_producer_envelope:{maximum_exported_files:maximumPresent,maximum_chunk_frames:chunksBound,maximum_base64_bytes:base64Bound,maximum_protocol_frames:framesBound,per_frame_nonpayload_bytes_budget:frameOverheadBudget,terminal_inventory_additional_bytes_budget:terminalInventoryBudget,total_protocol_UTF8_bytes_bound:protocolBound,remaining_whole_log_bytes_for_provider_prefixes_and_unrelated_output:wholeCap-protocolBound,padding_formula:'sum_i 4*ceil(n_i/3) <= 4*ceil(total_raw_cap/3) + 4*(25-1); each 3072-byte nonfinal chunk is divisible by 3',chunk_formula:'sum_i ceil(n_i/3072) <= ceil(total_raw_cap/3072) + (25-1)',frame_formula:'chunks + 2*present_files + absent_files + 2 <= chunks_bound + 2*25 + 2',provider_bytes_included:false,scope:'Frozen producer output satisfying the existing decoder numeric/error-class limits and the reviewed fixed role paths; actual complete log still must satisfy its own 64-MiB preparse gate.'},
 limitations:[
 'Future provider context, tool output, runtime READY and timing encodings have not been observed. Their per-role allowances are estimates, not new source-enforced limits.',
 'A file above 4 MiB or beyond the remaining 16-MiB raw aggregate is not exported; the producer labels that absence. A complete successful result review must reject missing essential evidence rather than infer success.',
 'Provider timestamp prefixes and unrelated Actions output are not bounded by the producer. They must fit the stated remaining whole-log allowance; the decoder rejects any complete input above 64 MiB before line splitting or JSON parsing.',
 'No mathematical success, runtime readiness, capture authenticity or FULL acceptance follows from this size calculation.',
 'The same 652088-byte object is restored from its original immutable custody and is deliberately absent from the 25 official diagnostic roles; the original compile receipt/object provenance remains protected by the plan.'
 ],
 actual_official_body_sizes:null,actual_official_log_size:null,actual_official_run:null,
 producer_calls:0,decoder_calls:0,fixture_calls:0,Python_calls:0,compiler_calls:0,proof_calls:0,original_calls:0,provider_calls:0,old_validator_replays:0,source_only:true
};
save('export_budget.json',budget);
save('new_budget_comparisons.json',{schema:'p196-cache-official-new-budget-arithmetic-comparisons-v1',checks,passed:checks.length,failed:0,source_only:true,subject_calls:0});
save('input_pins.json',{schema:'p196-cache-official-budget-input-pins-v1',inputs:inputPins,all_local_inputs_only:true,provider_calls:0});
const files=['derive_budget.mjs','export_budget.json','new_budget_comparisons.json','input_pins.json'];
save('HANDOFF.json',{schema:'p196-cache-official-budget-support-handoff-v1',status:'NEW_UNEXECUTED_BUDGET_SUPPORT_COMPLETE',files:files.map(file=>({file,...pin(fs.readFileSync(O+'/'+file))})),new_comparisons:checks.length,source_scope:'Author budget support only; Root final independent source acceptance remains separate.',known_blockers:[],limits_not_closed:['Future provider context and unrelated output bytes remain unobserved; actual complete log must fit 64 MiB.'],provider_calls:0,subject_calls:0});
console.log(JSON.stringify({status:budget.status,raw_model:rawSum,base64_model:base64Sum,model_frames:modelFrames,conservative_protocol_bound:protocolBound,whole_log_allowance:wholeCap-protocolBound,new_comparisons:checks.length,files:files.map(file=>({file,...pin(fs.readFileSync(O+'/'+file))}))}));
