function constructRepair2Operations(s,H) {
const clone=v=>JSON.parse(JSON.stringify(v));
const json=H.jsonRaw;
const pin=raw=>H.identifyRaw(raw);
const put=(path,raw)=>{s.raw[path]=raw;s.rows[path]={path,...pin(raw)};return s.rows[path];};
const desc=path=>{const r=s.rows[path];if(!r)throw Error('Missing descriptor '+path);return {path,sha256:r.sha256,bytes:r.bytes};};
const meta=(path,value,from=path)=>{
 const raw=json(value);put(path,raw);
 if(s.donor[from]!==undefined){
  const old=JSON.parse(s.donor[from]),ops=[];
  for(const k of Object.keys(old))if(!(k in value))ops.push({op:'delete',key:k,before:old[k]});
  for(const k of Object.keys(value))if(!(k in old)||JSON.stringify(old[k])!==JSON.stringify(value[k]))ops.push({op:'set',key:k,had_previous:k in old,before:k in old?old[k]:null,after:value[k]});
  const v={schema:'p196-ordered-json-source-derivative-v1',parent_commit:s.config.donor_commit,parent_path:s.config.donor_prefix+'/'+from,input:pin(s.donor[from]),output:pin(raw),input_key_order:Object.keys(old),output_key_order:Object.keys(value),operations:ops,subject_calls:0};
  const dp='derivations/metadata_'+path.replaceAll('/','_')+'.json';put(dp,json(v));s.json_derivations.push(dp);
 }
 return value;
};
const replace=(path,changes,from=path)=>{
 let raw=s.donor[from];if(typeof raw!=='string')throw Error('Missing source '+from);const ops=[];
 for(const [label,a,b] of changes){if(!a||a===b)throw Error('Invalid replacement '+label);const count=raw.split(a).length-1;if(!count)throw Error('No replacement '+path+':'+label);raw=raw.split(a).join(b);ops.push({label,from:a,to:b,count});}
 let inverse=raw;for(const op of [...ops].reverse())inverse=inverse.split(op.to).join(op.from);if(inverse!==s.donor[from])throw Error('Nonexact inverse '+path);
 put(path,raw);
 const v={schema:'p196-exact-source-derivative-v1',parent_commit:s.config.donor_commit,parent_path:s.config.donor_prefix+'/'+from,input:pin(s.donor[from]),output:pin(raw),operations:ops,operation_count:ops.length,substitution_count:ops.reduce((n,x)=>n+x.count,0),forward_exact:true,inverse_exact:true,subject_calls:0};
 const dp='derivations/'+path.replaceAll('/','_')+'.json';put(dp,json(v));s.derivations.push(dp);return raw;
};


// initialize
{
const C=s.config;
s.raw={};s.rows={};s.derivations=[];s.json_derivations=[];s.publication={};s.aliases=[];
for(const row of s.donor_manifest.files)s.rows[row.path]={...row};
const donorAll=[...s.donor_manifest.files,
 {path:'source_manifest.json',...H.identifyRaw(s.donor['source_manifest.json'])},
 {path:'review_request.json',...H.identifyRaw(s.donor['review_request.json'])}];
for(const row of donorAll){const path=C.history+'/'+row.path;s.rows[path]={...row,path};}

}

// source_aliases_inputs
{
const C=s.config,oldPlan=JSON.parse(s.donor['plan.json']),D=C.root+'/'+C.relative_d;
const source=pin(s.source_raw['ProfileFactoredNumericCorrespondence.lean.txt']);
const review=pin(s.source_review_raw);s.source=source;s.source_review=review;s.module=oldPlan.module;s.endpoints=oldPlan.endpoints;
put('compile_source/ProfileFactoredNumericCorrespondence.lean.txt',s.source_raw['ProfileFactoredNumericCorrespondence.lean.txt']);
put('compile_source/independent_lookup_repair_source_API_review.json',s.source_review_raw);
put('history/independent_source_api_review.json',s.source_review_raw);
put('reference/accepted_operations_source_review.json',s.donor['source_operations_review.json']);
put('reference/accepted_decoder_source_review.json',s.donor['decoder_source_review.json']);
function alias(packagePath,destination,raw,known,origin){
 const p=raw!==undefined?pin(raw):known;
 if(!p||!p.git_blob||!p.sha256||!Number.isInteger(p.bytes))throw Error('Alias identity missing '+packagePath);
 if(raw!==undefined)put(packagePath,raw);else s.rows[packagePath]={path:packagePath,sha256:p.sha256,bytes:p.bytes,git_blob:p.git_blob};
 s.aliases.push({destination,package:desc(packagePath),origin:{kind:'git_blob',repository:C.repository,commit:origin.commit,path:origin.path,blob:p.git_blob,sha256:p.sha256,bytes:p.bytes}});
}
alias('elaboration_repair_evidence/source_API_review.json',D+'/source_api_review.json',s.source_review_raw,null,{commit:C.source_review_commit,path:C.source_review_prefix+'/source_API_review.json'});
for(const name of ['source_record.json','source_derivation.json','dependency_inventory.json','source_manifest.json','review_request.json','declaration_progress_contract.json','resource_limits.json','diagnostic_edit_mapping.json']){
 alias('elaboration_repair_evidence/'+name,D+'/elaboration_repair_evidence/'+name,s.source_raw[name],null,{commit:C.source_commit,path:C.source_prefix+'/'+name});
}
alias('elaboration_repair_evidence/source_publication_readback.json',D+'/elaboration_repair_evidence/source_publication_readback.json',s.source_readback_raw,null,{commit:C.source_readback_commit,path:C.source_prefix+'_readback/publication_readback.json'});
const fp=C.project+'/original_lookup_repair_compile_51997610796';
for(const [name,key,commit,path] of [
 ['root_failure_verification.json','root_failure_verification.json',C.failure_verification,fp+'/root_failure_verification/failure_verification.json'],
 ['root_diagnosis.json','root_diagnosis.json',C.failure_verification,fp+'/root_failure_verification/diagnosis.json'],
 ['compiler_receipt.json','compiler_receipt.json',C.failure_custody,fp+'/original_custody/raw/compiler_stage_receipt.json'],
 ['compiler_log.log','compiler_log.log',C.failure_custody,fp+'/original_custody/raw/compiler_stage_log.log'],
 ['actual_binding.json','actual_binding.json',C.failure_custody,fp+'/original_custody/actual_binding.json'],
 ['decoded_inventory.json','decoded_inventory.json',C.failure_custody,fp+'/original_custody/decoded_inventory.json']
])alias('latest_failure/'+name,D+'/elaboration_repair_evidence/latest_failure/'+name,s.evidence[key],null,{commit,path});
const oldSource=s.source_rows.find(r=>r.path==='reference/previous_source.lean.txt');
alias('latest_failure/failed_source.lean.txt',D+'/elaboration_repair_evidence/latest_failure/failed_source.lean.txt',undefined,oldSource,{commit:C.failure_custody,path:fp+'/original_custody/raw/compiler_stage_source_snapshot.lean'});
for(const [name,path] of [
 ['plan.json','plan.json'],['requirements.json','requirements.json'],
 ['execution_inputs.json','compile_source/harness/execution_inputs.json'],
 ['acceptance_contracts.json','acceptance_contracts.json'],
 ['source_review.json','source_operations_review.json']
]){
 const origin=path==='source_operations_review.json'?{commit:C.prior_accepted_peer,path:C.project+'/lookup_repair_composed_independent_reviews/operations_review.json'}:{commit:C.donor_commit,path:C.donor_prefix+'/'+path};
 alias('previous_operations/'+name,D+'/elaboration_repair_evidence/previous_operations/'+name,s.donor[path],null,origin);
}
const requirements=clone(JSON.parse(s.donor['requirements.json']));
for(const a of s.aliases){
 const p=s.rows[a.package.path];if(requirements.destinations.some(r=>r.path===a.destination))throw Error('Historical destination collision');
 requirements.destinations.push({path:a.destination,sha256:p.sha256,bytes:p.bytes,content_key:p.sha256});
 if(requirements.contents[p.sha256])throw Error('New alias unexpectedly reuses content key');
 requirements.contents[p.sha256]=a.origin;
}
Object.assign(requirements,{
 compile_preparation_commit:C.source_commit,required_paths:requirements.destinations.length,
 distinct_payloads:Object.keys(requirements.contents).length,
 required_bytes:requirements.destinations.reduce((n,r)=>n+r.bytes,0),
 unique_bytes:Object.values(requirements.contents).reduce((n,r)=>n+r.bytes,0),
 new_runtime_destination:D+'/hosted_runtime',
 new_resource_repair_source_review:{commit:C.source_review_commit,...review},
 repair_index:4,material_source_repair_index:4,lookup_key_meaning_repair_index:2,
 previous_checkout_requirements_sha256:pin(s.donor['requirements.json']).sha256,
 previous_checkout_destinations_preserved:2398,previous_checkout_payload_locators_preserved:1422,
 additional_lookup_repair_evidence_destinations:s.aliases.length,previous_target_compiler_calls:4,
 original_2398_destinations_and_1422_payloads_unchanged:true,latest_failed_original_custody:C.failure_custody,
 latest_failed_original_verification:C.failure_verification,new_source_compiler_calls:0,old_source_retry:false,original_intakes_closed:true
});
meta('requirements.json',requirements);s.requirements=requirements;
put('restoration_additions.json',json({schema:'p196-factored-elaboration-repair2-restoration-additions-v1',previous_operations:C.donor_commit,previous_destinations:2398,previous_payload_locators:1422,added_aliases:s.aliases,source_only:true,subject_calls:0,original_calls:0}));
const inventory=clone(JSON.parse(s.donor['compile_source/harness/import_inventory.json']));
Object.assign(inventory,{source_sha256:source.sha256,source_bytes:source.bytes,resource_repair_source_commit:C.source_commit,repair_index:4,lookup_key_meaning_repair_index:2,source_dependency_inventory_sha256:pin(s.source_raw['dependency_inventory.json']).sha256,source_API_review_sha256:review.sha256});
meta('compile_source/harness/import_inventory.json',inventory);s.inventory=inventory;
const inputs=clone(JSON.parse(s.donor['compile_source/harness/execution_inputs.json']));
Object.assign(inputs,{source_sha256:source.sha256,import_inventory_sha256:s.rows['compile_source/harness/import_inventory.json'].sha256,requirements_sha256:s.rows['requirements.json'].sha256,protected_files:requirements.destinations.map(({path,sha256,bytes})=>({path,sha256,bytes})),resource_repair_source_review_sha256:review.sha256,repair_index:4,lookup_key_meaning_repair_index:2,original_2398_inputs_unchanged:true,latest_elaboration_failure_verification_sha256:pin(s.evidence['root_failure_verification.json']).sha256,latest_elaboration_failure_receipt_sha256:pin(s.evidence['compiler_receipt.json']).sha256,latest_elaboration_failure_log_sha256:pin(s.evidence['compiler_log.log']).sha256,previous_failed_target_compiler_calls:4});
meta('compile_source/harness/execution_inputs.json',inputs);s.inputs=inputs;
const endpoints=clone(JSON.parse(s.donor['compile_source/harness/endpoint_plan.json']));
Object.assign(endpoints,{source_sha256:source.sha256,source_bytes:source.bytes,actual_source_review:{commit:C.source_review_commit,...review},root_source_adoption:{commit:C.source_review_commit,...review},source_endpoint_plan_sha256:pin(s.source_raw['endpoint_plan.json']).sha256,latest_original_failure_commit:C.failure_verification,repair_index:4,lookup_key_meaning_repair_index:2});
meta('compile_source/harness/endpoint_plan.json',endpoints);s.endpoint_plan=endpoints;
const pi=clone(JSON.parse(s.donor['history/parent_source_inventory.json']));
Object.assign(pi,{commit:C.source_commit,prefix:C.source_prefix,files:s.source_rows.map(r=>({path:r.path,git_blob:r.git_blob,sha256:r.sha256,bytes:r.bytes})),source_manifest_sha256:pin(s.source_raw['source_manifest.json']).sha256,source_files:s.source_rows.length});
meta('history/parent_source_inventory.json',pi);

}

// current_acceptance_binding
{
const C=s.config;
const binding=clone(JSON.parse(s.donor['dependency_binding.json']));
Object.assign(binding,{source_sha256:s.source.sha256,resource_repair_source_commit:C.source_commit,repair_index:4,lookup_key_meaning_repair_index:2,latest_original_failure_commit:C.failure_verification});
meta('dependency_binding.json',binding);
const accepted=clone(JSON.parse(s.donor['acceptance_contracts.json']));
Object.assign(accepted,{source_sha256:s.source.sha256,source_bytes:s.source.bytes,source_boundary_commit:C.source_commit,source_API_review:{...desc('compile_source/independent_lookup_repair_source_API_review.json'),git_blob:s.source_review.git_blob},root_source_adoption:{commit:C.source_review_commit,...desc('elaboration_repair_evidence/source_API_review.json')},repair_index:4,lookup_key_meaning_repair_index:2,latest_original_failure_commit:C.failure_verification});
meta('acceptance_contracts.json',accepted);
const prior=JSON.parse(s.evidence['compiler_receipt.json']);
const contract={
 schema:'p196-factored-elaboration-repair2-compile-binding-v1',
 status:'BOUND_REVIEWED_ELABORATION_REPAIR2_OLD_INTAKES_CLOSED',
 module:s.module,module_count:1,endpoint_count:4,endpoints:s.endpoints,
 source_commit:C.source_commit,source:s.source,previous_source_sha256:prior.source_sha256,
 repair_index:4,lookup_key_meaning_repair_index:2,
 source_API_commit:C.source_review_commit,root_source_adoption_commit:C.source_review_commit,
 source_API:desc('elaboration_repair_evidence/source_API_review.json'),
 source_record:desc('elaboration_repair_evidence/source_record.json'),
 source_inventory:desc('elaboration_repair_evidence/dependency_inventory.json'),
 source_derivation:desc('elaboration_repair_evidence/source_derivation.json'),
 source_preparation_manifest:desc('elaboration_repair_evidence/source_manifest.json'),
 source_review_request:desc('elaboration_repair_evidence/review_request.json'),
 source_readback:desc('elaboration_repair_evidence/source_publication_readback.json'),
 progress:desc('elaboration_repair_evidence/declaration_progress_contract.json'),
 resource_limits:desc('elaboration_repair_evidence/resource_limits.json'),
 diagnostic_edit_mapping:desc('elaboration_repair_evidence/diagnostic_edit_mapping.json'),
 required_source_API_fields:JSON.parse(s.source_raw['review_request.json']).required_review_fields,
 previous_operations_commit:C.donor_commit,
 previous_operations_plan:desc('previous_operations/plan.json'),
 previous_operations_requirements:desc('previous_operations/requirements.json'),
 previous_operations_inputs:desc('previous_operations/execution_inputs.json'),
 previous_operations_contracts:desc('previous_operations/acceptance_contracts.json'),
 previous_operations_source_peer:desc('previous_operations/source_review.json'),
 previous_operations_source_peer_commit:C.prior_accepted_peer,
 previous_operations_gate_package:C.history,
 previous_operations_plan_sha256:pin(s.donor['plan.json']).sha256,
 original_failure_custody_commit:C.failure_custody,
 original_failure_verification_commit:C.failure_verification,
 original_failure_verification:desc('latest_failure/root_failure_verification.json'),
 original_failure_diagnosis:desc('latest_failure/root_diagnosis.json'),
 original_failure_receipt:desc('latest_failure/compiler_receipt.json'),
 original_failure_log:desc('latest_failure/compiler_log.log'),
 original_failure_source:desc('latest_failure/failed_source.lean.txt'),
 original_failure_binding:desc('latest_failure/actual_binding.json'),
 original_decoded_inventory:desc('latest_failure/decoded_inventory.json'),
 original_source_commit:'9bb3e15871371e3ccefca19640876f8a6a0c6c77',
 original_run_id:51997610796,original_job_id:160770028702,original_attempt:1,
 original_command:prior.command,original_failure_status:'COMPILER_ERROR',original_returncode:1,
 original_failed_target_compiler_calls:4,original_transport_failure_compiler_calls:0,
 original_log_requests:1,original_decoder_invocations:1,original_intake_closed:true,original_artifact_reads:0,
 rejected_error_generated_axiom:'sorryAx',accepted_endpoints_from_failed_run:0,
 accepted_dependencies:87,target_closure:88,previous_protected_paths:2398,previous_payload_locators:1422,
 previous_compile_protections:2399,protected_paths:s.requirements.required_paths,
 payload_locators:s.requirements.distinct_payloads,prospective_compile_protections:s.requirements.required_paths+1,
 current_requirements_sha256:s.rows['requirements.json'].sha256,
 current_execution_inputs_sha256:s.rows['compile_source/harness/execution_inputs.json'].sha256,
 added_protections:s.aliases,limits:JSON.parse(s.source_raw['resource_limits.json']),
 progress_markers:24,maximum_progress_raw_bytes:1062,new_target_compiler_limit:1,current_source_compiler_calls:0,
 accepted_import_compiles:0,accepted_import_replays:0,original_retries:0,
 actual_compile:null,actual_object:null,actual_official_acceptance:null,
 source_only:true,execution_authorized:false,subject_calls:0
};
meta('material_source_repair_contract.json',contract);s.contract=contract;

}

// current_guard
{
put('metadata/elaboration_guard_append.py.inc',s.guard_append);
replace('require_actual_dependencies.py',[["historical_entry_point","def require_dependencies(package, plan):","def require_previous_dependencies(package, plan):"],["new_current_gate_append","UP_REPAIR_BINDING',\n            'accepted_dependency_modules': 87, 'complete_target_closure': 88,\n            'protected_paths': len(actual), 'accepted_module_pins': pairs,\n            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}\n","UP_REPAIR_BINDING',\n            'accepted_dependency_modules': 87, 'complete_target_closure': 88,\n            'protected_paths': len(actual), 'accepted_module_pins': pairs,\n            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}\n\n\ndef require_dependencies(package, plan):\n    historical_package = package / 'history/accepted_lookup_key_meaning_repair1_operations'\n    historical_plan = pinned_json(historical_package, 'plan.json',\n                                  '54d79a7d1d9f02afa5255a11945cc265e31d9800c8388ff275daa009e9e3d850')\n    accepted = require_previous_dependencies(historical_package, historical_plan)\n    contract = pinned_json(package, 'material_source_repair_contract.json',\n                           plan['material_source_repair_contract_sha256'])\n    need(contract['schema'] == 'p196-factored-elaboration-repair2-compile-binding-v1' and\n         contract['status'] == 'BOUND_REVIEWED_ELABORATION_REPAIR2_OLD_INTAKES_CLOSED' and\n         contract['module'] == plan['module'] == MODULE and\n         contract['module_count'] == plan['module_count'] == 1 and\n         contract['endpoint_count'] == plan['endpoint_count'] == 4 and\n         contract['endpoints'] == plan['endpoints'] and\n         contract['source_commit'] == plan['compile_preparation_commit'] ==\n         '59f3e4ddc147d02cb8015c9c101a6ffba58be34d' and\n         contract['source']['sha256'] == plan['source_sha256'] ==\n         '77bb13f15bf9a0b4f6ce2902b0db589078beaf1ca41f9c1055780c040de8f723' and\n         contract['source']['bytes'] == plan['source_bytes'] == 22937 and\n         contract['repair_index'] == plan['repair_index'] == 4 and\n         contract['lookup_key_meaning_repair_index'] == plan['lookup_key_meaning_repair_index'] == 2,\n         'Only the independently reviewed new elaboration repair is current')\n    review = json.loads(read(package, contract['source_API']))\n    request = json.loads(read(package, contract['source_review_request']))\n    need(contract['required_source_API_fields'] == request['required_review_fields'] and\n         len(contract['required_source_API_fields']) == 66,\n         'All exact current source API consumer fields are retained')\n    for key, value in contract['required_source_API_fields'].items():\n        need(key in review and canonical(review[key]) == canonical(value), 'Current source API field: ' + key)\n    need(review['reviewed_commit'] == contract['source_commit'] and\n         contract['source_API_commit'] == contract['root_source_adoption_commit'] ==\n         plan['root_source_adoption_commit'] == '0de945932f2f58fa80e4ebb78a527dc8b58f3660' and\n         contract['source_API']['sha256'] == plan['source_api_review_sha256'] ==\n         plan['root_source_adoption_sha256'] and review['all_checks_pass'] is True,\n         'The genuine immutable Root source API verdict is bound')\n    inventory = pinned_json(package, 'compile_source/harness/import_inventory.json', plan['inventory_sha256'])\n    inputs = pinned_json(package, 'compile_source/harness/execution_inputs.json', plan['execution_inputs_sha256'])\n    requirements = pinned_json(package, 'requirements.json', plan['requirements_sha256'])\n    contracts = pinned_json(package, 'acceptance_contracts.json', plan['acceptance_contracts_sha256'])\n    binding = pinned_json(package, 'dependency_binding.json', plan['dependency_binding_sha256'])\n    old_inventory = pinned_json(historical_package, 'compile_source/harness/import_inventory.json',\n                                historical_plan['inventory_sha256'])\n    old_requirements = json.loads(read(package, contract['previous_operations_requirements']))\n    old_inputs = json.loads(read(package, contract['previous_operations_inputs']))\n    need(historical_plan == json.loads(read(package, contract['previous_operations_plan'])) and\n         contract['previous_operations_commit'] == 'b3da51d3a420cca49d0d060fc50a9da56ed4ee29' and\n         contract['previous_operations_gate_package'] ==\n         'history/accepted_lookup_key_meaning_repair1_operations' and\n         accepted['accepted_dependency_modules'] == inventory['accepted_dependency_modules'] ==\n         binding['dependency_count'] == contracts['dependency_count'] == 87 and\n         accepted['complete_target_closure'] == inventory['prospective_total_module_closure'] ==\n         binding['complete_closure_count'] == contracts['target_closure'] == 88 and\n         accepted['protected_paths'] == old_requirements['required_paths'] ==\n         len(old_requirements['destinations']) == len(old_inputs['protected_files']) == 2398 and\n         len(old_requirements['contents']) == old_requirements['distinct_payloads'] == 1422 and\n         canonical(inventory['modules']) == canonical(old_inventory['modules']),\n         'The entire accepted dependency gate and all 87 accepted pairs remain exact')\n    record = json.loads(read(package, contract['source_record']))\n    source_inventory = json.loads(read(package, contract['source_inventory']))\n    source = read(package, {'path': 'compile_source/ProfileFactoredNumericCorrespondence.lean.txt',\n                           'sha256': plan['source_sha256'], 'bytes': 22937})\n    need(record['source']['sha256'] == source_inventory['source_sha256'] == digest(source) and\n         source_inventory['source_bytes'] == 22937 and source_inventory['accepted_dependency_modules'] == 87 and\n         source_inventory['prospective_total_module_closure'] == 88 and\n         canonical(source_inventory['modules']) == canonical(inventory['modules']) and\n         record['four_endpoint_statements_byte_identical'] is True and\n         record['all_existing_definitions_byte_identical'] is True and\n         record['original_87_import_rows_exact'] is True and\n         record['same_M_rc_z_last_ids_assignment_retained'] is True and\n         record['actual_numeric_interpretation_remains_required'] is True and\n         record['current_new_source_compiler_calls'] == 0 and\n         contracts['source_sha256'] == binding['source_sha256'] == plan['source_sha256'] and\n         contracts['source_API_review']['sha256'] == contract['source_API']['sha256'],\n         'Current mathematical source and precise conditional scope are retained')\n    progress = json.loads(read(package, contract['progress']))\n    limits = json.loads(read(package, contract['resource_limits']))\n    fixed_limits = {'wall_seconds': 60, 'address_space_bytes': 8589934592, 'jobs': 1, 'stack_kib': 262144,\n                    'max_rec_depth': 10000, 'max_heartbeats': 4000000,\n                    'warning_as_error': True, 'limits_increased': False}\n    need(canonical(limits) == canonical(contract['limits']) == canonical(review['limits']) ==\n         canonical(record['resource_limits']) == canonical(fixed_limits) and\n         progress['source']['sha256'] == plan['source_sha256'] and\n         progress['source']['bytes'] == 22937 and progress['maximum_calls'] == len(progress['markers']) == 24 and\n         progress['maximum_raw_marker_bytes'] == 1062 and progress['mode'] == 'EXISTING_STDERR_STREAM' and\n         progress['fixed_path'] is None and progress['actual_emission_observed'] is False and\n         contract['progress_markers'] == plan['progress_markers'] == 24 and\n         contract['maximum_progress_raw_bytes'] == plan['maximum_progress_raw_bytes'] == 1062,\n         'All progress markers and the original strict resource limits remain fixed')\n    old_map = {row['path']: row['sha256'] for row in old_inputs['protected_files']}\n    need(old_map == {row['path']: row['sha256'] for row in old_requirements['destinations']} and\n         all(row in requirements['destinations'] for row in old_requirements['destinations']) and\n         all(canonical(requirements['contents'][key]) == canonical(value)\n             for key, value in old_requirements['contents'].items()) and\n         canonical(requirements['runtime']) == canonical(old_requirements['runtime']) and\n         canonical(requirements['artifacts']) == canonical(old_requirements['artifacts']),\n         'All 2398 original destinations, 1422 locators and runtime/artifact descriptors remain exact')\n    prior = json.loads(read(package, contract['original_failure_receipt']))\n    failure = json.loads(read(package, contract['original_failure_verification']))\n    intake = json.loads(read(package, contract['original_failure_binding']))\n    decoded = json.loads(read(package, contract['original_decoded_inventory']))\n    log = read(package, contract['original_failure_log'])\n    snapshot = read(package, contract['original_failure_source'])\n    expected = dict(old_map)\n    target = ROOT / 'anchored_successor_normalization/native/lean' / Path(*MODULE.split('.')).with_suffix('.lean')\n    expected[str(target)] = contract['previous_source_sha256']\n    need(prior['schema'] == 'p196-owned-new-module-local-compile-v2' and\n         prior['module'] == failure['module'] == MODULE and\n         prior['status'] == failure['compiler_status'] == contract['original_failure_status'] == 'COMPILER_ERROR' and\n         prior['returncode'] == failure['returncode'] == contract['original_returncode'] == 1 and\n         prior['source_sha256'] == failure['source_sha256'] == historical_plan['source_sha256'] ==\n         contract['previous_source_sha256'] == '252b86c23759212c343112569307aade5e4d6fd9c71a9a3c0efe20c019af1218' and\n         digest(snapshot) == contract['previous_source_sha256'] and len(snapshot) == 22687 and\n         prior['compiler_sha256'] == COMPILER and prior['harness_sha256'] == historical_plan['harness_sha256'] and\n         prior['command'] == contract['original_command'] and prior['timeout_seconds'] == 60 and\n         prior['virtual_memory_limit_bytes'] == 8589934592 and\n         prior['protected_inputs_before'] == prior['protected_inputs_after'] == expected and\n         len(expected) == contract['previous_compile_protections'] == 2399 and\n         prior['protected_inputs_unchanged'] is True and prior['official_replay'] is False and\n         prior['old_import_build'] is False and 'object_sha256' not in prior and 'object_bytes' not in prior and\n         prior['compiler_log_sha256'] == contract['original_failure_log']['sha256'] == digest(log),\n         'The exact failed original has no accepted object or endpoint')\n    need(failure['status'] == 'VERIFIED_GENUINE_COMPILER_ERROR_NO_ACCEPTED_PROOF' and\n         failure['failed'] == 0 and failure['target_compiled'] is False and failure['full_kernel_acceptance'] is False and\n         failure['new_theorems_accepted'] == 0 and failure['protected_prior_paths'] == 2398 and\n         failure['protected_compile_paths'] == 2399 and failure['progress_markers'] == 24 and\n         failure['ordinary_Lean_errors'] == 4 and\n         failure['activation'] == intake['source_commit'] == contract['original_source_commit'] ==\n         '9bb3e15871371e3ccefca19640876f8a6a0c6c77' and\n         failure['run_id'] == intake['run_id'] == contract['original_run_id'] == 51997610796 and\n         failure['job_id'] == intake['job_id'] == contract['original_job_id'] == 160770028702 and\n         failure['attempt'] == intake['attempt'] == contract['original_attempt'] == 1 and\n         failure['original_intake_closed'] is intake['original_intake_closed'] is True and\n         intake['closed'] is True and failure['original_log_requests'] == intake['original_log_requests'] == 1 and\n         failure['decoder_invocations'] == intake['decoder_invocations'] == 1 and\n         failure['artifact_reads'] == intake['original_artifact_reads'] == 0 and\n         contract['original_failed_target_compiler_calls'] == 4 and\n         contract['original_transport_failure_compiler_calls'] == 0,\n         'The actual failed run and its permanently closed original intake are bound')\n    need(type(decoded) is list and len(decoded) == 23 and\n         len({row['role'] for row in decoded}) == 23 and\n         all(next(row for row in decoded if row['role'] == role)['status'] == 'ABSENT_FROM_THIS_EXECUTION'\n             for role in ['compiler_stage_object', 'compiled_only_report']),\n         'Published role metadata confirms no object or compiled-only report')\n    additions = {}\n    for row in contract['added_protections']:\n        read(package, row['package'])\n        add_protected(additions, {row['destination']: row['package']['sha256']})\n    need(len(additions) == 22 and not set(additions).intersection(old_map),\n         'Exactly twenty-two new evidence aliases use fresh destinations')\n    actual = {row['path']: row['sha256'] for row in requirements['destinations']}\n    joined = dict(old_map)\n    joined.update(additions)\n    need(actual == joined == {row['path']: row['sha256'] for row in inputs['protected_files']} and\n         len(actual) == len(requirements['destinations']) == requirements['required_paths'] ==\n         len(inputs['protected_files']) == plan['protected_paths'] == contract['protected_paths'] == 2420 and\n         len(requirements['contents']) == requirements['distinct_payloads'] == plan['distinct_payloads'] ==\n         contract['payload_locators'] == 1444 and\n         contract['prospective_compile_protections'] == plan['prospective_compile_protection_entries'] == 2421 and\n         contract['current_requirements_sha256'] == plan['requirements_sha256'] and\n         contract['current_execution_inputs_sha256'] == plan['execution_inputs_sha256'],\n         'The complete current restoration and compiler protection maps agree')\n    for row in requirements['destinations']:\n        content = requirements['contents'][row['content_key']]\n        need(row['sha256'] == row['content_key'] == content['sha256'] and\n             type(row['bytes']) is int and row['bytes'] == content['bytes'],\n             'Every current destination has the exact retained content locator')\n    need(str(target.with_suffix('.olean')) not in actual and\n         contract['new_target_compiler_limit'] == plan['hosted_target_compile_limit'] == 1 and\n         contract['current_source_compiler_calls'] == contract['accepted_import_compiles'] ==\n         contract['accepted_import_replays'] == contract['original_retries'] == 0 and\n         contract['actual_compile'] is contract['actual_object'] is contract['actual_official_acceptance'] is None,\n         'Only one future changed-source compile is permitted; no existing object is recompiled')\n    for descriptor in (contract['source_derivation'], contract['source_preparation_manifest'], contract['source_readback'],\n                       contract['diagnostic_edit_mapping'], contract['previous_operations_contracts'],\n                       contract['previous_operations_source_peer'], contract['original_failure_diagnosis']):\n        read(package, descriptor)\n    return {'status': 'PASS_ACTUAL_NUMERIC_CLAUSE_SEMANTICS_AND_LOOKUP_REPAIR_BINDING',\n            'accepted_dependency_modules': 87, 'complete_target_closure': 88,\n            'protected_paths': len(actual), 'accepted_module_pins': accepted['accepted_module_pins'],\n            'compiler_calls': 0, 'checker_calls': 0, 'old_proof_replays': 0}\n"]]);

}

// checkout_protocol_compile_sources
{
const C=s.config,oldPlan=JSON.parse(s.donor['plan.json']);
const ci=clone(JSON.parse(s.donor['checkout_payload_index.json']));
const byKey=Object.fromEntries(ci.entries.map(r=>[r.sha256,r]));
for(const a of s.aliases){const p=s.rows[a.package.path];byKey[p.sha256]={sha256:p.sha256,git_blob:p.git_blob,bytes:p.bytes};}
ci.entries=Object.values(byKey).sort((a,b)=>a.sha256.localeCompare(b.sha256));
let treeParts=[];
for(const r of ci.entries){
 const prefix=Array.from(H.utf8Bytes('100644 '+r.sha256+'\0'));
 const id=r.git_blob.match(/../g).map(x=>parseInt(x,16));
 treeParts.push(...prefix,...id);
 s.rows['checkout_payloads/'+r.sha256]={path:'checkout_payloads/'+r.sha256,sha256:r.sha256,bytes:r.bytes,git_blob:r.git_blob};
}
const treeBody=Uint8Array.from(treeParts),head=H.utf8Bytes('tree '+treeBody.length+'\0'),combined=new Uint8Array(head.length+treeBody.length);combined.set(head);combined.set(treeBody,head.length);
Object.assign(ci,{origin_requirements:pin(s.raw['requirements.json']),git_tree:H.sha1Metadata(combined),entry_count:ci.entries.length,total_payload_bytes:ci.entries.reduce((n,r)=>n+r.bytes,0),maximum_payload_bytes:Math.max(...ci.entries.map(r=>r.bytes))});
meta('checkout_payload_index.json',ci);s.checkout=ci;
const transport=clone(JSON.parse(s.donor['checkout_transport_contract.json']));
Object.assign(transport,{schema:'p196-factored-lookup-key-meaning-repair2-immutable-checkout-transport-v1',
 source_sha256:s.source.sha256,source_bytes:s.source.bytes,original_requirements:pin(s.donor['requirements.json']),current_requirements:pin(s.raw['requirements.json']),
 current_records:{original_protected_paths:2398,original_payload_locators:1422,protected_paths:s.requirements.required_paths,distinct_payload_locators:s.requirements.distinct_payloads,added_metadata_aliases:s.aliases.length,all_original_rows_and_payloads_unchanged:true},
 checkout:{...transport.checkout,git_tree:ci.git_tree,index:{...desc('checkout_payload_index.json'),git_blob:s.rows['checkout_payload_index.json'].git_blob},unique_payloads:ci.entry_count,total_bytes:ci.total_payload_bytes,maximum_payload_bytes:ci.maximum_payload_bytes},
 immediate_accepted_operations_parent:C.donor_commit,immediate_accepted_operations_peer:C.prior_accepted_peer,immediate_accepted_root_adoption:'06175ec04b2fea59e649f288a305e54763c04134'});
meta('checkout_transport_contract.json',transport);
replace('compile_source/harness/compile_new_module.py',[
 ['fresh_paths','lookup_key_meaning_repair1','lookup_key_meaning_repair2'],
 ['current_execution_inputs',oldPlan.execution_inputs_sha256,s.rows['compile_source/harness/execution_inputs.json'].sha256]
]);
replace('workflow.yml.draft',[
 ['fresh_paths','lookup_key_meaning_repair1','lookup_key_meaning_repair2'],
 ['fresh_owned_branch_and_artifact','lookup-key-meaning-repair1','lookup-key-meaning-repair2']
]);
replace('print_retained_diagnostics.py',[
 ['fresh_paths','lookup_key_meaning_repair1','lookup_key_meaning_repair2'],
 ['fresh_protocol','lookup-key-meaning-repair1','lookup-key-meaning-repair2']
]);
replace('decoder/decode_owned_compile_stdout.js',[
 ['fresh_function_name','LookupKeyMeaningRepair1','LookupKeyMeaningRepair2'],
 ['fresh_paths','lookup_key_meaning_repair1','lookup_key_meaning_repair2'],
 ['fresh_protocol','lookup-key-meaning-repair1','lookup-key-meaning-repair2']
]);
const exportContract=JSON.parse(s.donor['stdout_export_contract.json'].replaceAll('lookup_key_meaning_repair1','lookup_key_meaning_repair2').replaceAll('lookup-key-meaning-repair1','lookup-key-meaning-repair2').replaceAll('LookupKeyMeaningRepair1','LookupKeyMeaningRepair2'));
Object.assign(exportContract,{producer_sha256:s.rows['print_retained_diagnostics.py'].sha256,producer_git_blob:s.rows['print_retained_diagnostics.py'].git_blob,producer_bytes:s.rows['print_retained_diagnostics.py'].bytes,
 source_sha256:s.source.sha256,source_bytes:s.source.bytes,
 matching_decoder_source_sha256:s.rows['decoder/decode_owned_compile_stdout.js'].sha256,
 matching_decoder_source_git_blob:s.rows['decoder/decode_owned_compile_stdout.js'].git_blob,
 matching_decoder_source_bytes:s.rows['decoder/decode_owned_compile_stdout.js'].bytes});
meta('stdout_export_contract.json',exportContract);s.export_contract=exportContract;
const roleProjection={schema:'p196-factored-owned-diagnostic-role-projection-v1',workspace:'/home/runner/work/p196-algorithm/p196-algorithm',protocol:exportContract.protocol_schema,roles:exportContract.fixed_roles.map(({role,path},index)=>({index,role,path:path.replace('{GITHUB_WORKSPACE}','/home/runner/work/p196-algorithm/p196-algorithm')})),producer_sha256:s.rows['print_retained_diagnostics.py'].sha256,decoder_sha256:s.rows['decoder/decode_owned_compile_stdout.js'].sha256,source_only:true,subject_calls:0,decoder_invocations:0};
put('decoder/role_projection.json',json(roleProjection));s.role_projection=roleProjection;
const cc=clone(JSON.parse(s.donor['compile_source/first_compile_contract.json']));
Object.assign(cc,{source_boundary_commit:C.source_commit,source_review_commit:C.source_review_commit,source_review_sha256:s.source_review.sha256,
 source_sha256:s.source.sha256,source_bytes:s.source.bytes,harness_sha256:s.rows['compile_source/harness/compile_new_module.py'].sha256,
 execution_inputs_sha256:s.rows['compile_source/harness/execution_inputs.json'].sha256,inventory_sha256:s.rows['compile_source/harness/import_inventory.json'].sha256,
 endpoint_plan_sha256:s.rows['compile_source/harness/endpoint_plan.json'].sha256,protected_paths:s.requirements.required_paths,
 command:oldPlan.compiler_command.map(v=>typeof v==='string'?v.replaceAll('lookup_key_meaning_repair1','lookup_key_meaning_repair2'):v),
 original_protected_paths_preserved:2398,prior_failed_target_compilations:4,repair_index:4,lookup_key_meaning_repair_index:2,
 declaration_progress_contract_sha256:pin(s.source_raw['declaration_progress_contract.json']).sha256,
 additional_material_repair_evidence_paths:s.aliases.length,material_source_repair_contract_sha256:s.rows['material_source_repair_contract.json'].sha256,
 latest_failed_checkout_custody:C.failure_custody,latest_failed_checkout_verification:C.failure_verification,
 latest_failed_checkout_compile_receipt_sha256:pin(s.evidence['compiler_receipt.json']).sha256,
 latest_failed_checkout_log_sha256:pin(s.evidence['compiler_log.log']).sha256,root_source_adoption_sha256:s.source_review.sha256});
meta('compile_source/first_compile_contract.json',cc);s.compile_contract=cc;
replace('install_new_source.py',[
 ['fresh_paths','lookup_key_meaning_repair1','lookup_key_meaning_repair2'],
 ['current_compile_contract',oldPlan.compile_contract_sha256,s.rows['compile_source/first_compile_contract.json'].sha256],
 ['current_source_commit',oldPlan.compile_preparation_commit,C.source_commit],
 ['current_source_API',oldPlan.source_api_review_sha256,s.source_review.sha256],
 ['current_protected_count',"contract['protected_paths']==2398","contract['protected_paths']==2420"],
 ['current_source',oldPlan.source_sha256,s.source.sha256]
]);
const previousIndex=JSON.parse(s.donor['checkout_payload_index.json']);
replace('restore_inputs.py',[
 ['fresh_paths','lookup_key_meaning_repair1','lookup_key_meaning_repair2'],
 ['current_requirements',oldPlan.requirements_sha256,s.rows['requirements.json'].sha256],
 ['current_checkout_index',oldPlan.checkout_payload_index_sha256,s.rows['checkout_payload_index.json'].sha256],
 ['current_index_bytes','CHECKOUT_INDEX_BYTES = '+pin(s.donor['checkout_payload_index.json']).bytes,'CHECKOUT_INDEX_BYTES = '+s.rows['checkout_payload_index.json'].bytes],
 ['current_checkout_tree',previousIndex.git_tree,ci.git_tree],
 ['current_checkout_count','== 1309','== '+ci.entry_count],
 ['current_checkout_total','== 97512876','== '+ci.total_payload_bytes],
 ['current_destination_count',"int('2398')","int('2420')"],
 ['current_contents_count',"int('1422')","int('1444')"]
]);

}

// current_plan_coordinator_intake
{
const C=s.config,old=JSON.parse(s.donor['plan.json']),plan=clone(old);
const changes={
 branch:C.branch,workflow_path:'.github/workflows/research-41ada-profile-factored-numeric-correspondence-lookup-key-meaning-repair2-compile.yml',
 workflow_sha256:s.rows['workflow.yml.draft'].sha256,package:C.prefix,
 parent_source_prefix:C.source_prefix,compile_preparation_commit:C.source_commit,
 parent_source_inventory_sha256:s.rows['history/parent_source_inventory.json'].sha256,parent_source_files:s.source_rows.length,
 source_sha256:s.source.sha256,source_bytes:s.source.bytes,source_api_review_sha256:s.source_review.sha256,
 source_preparation_review_sha256:s.source_review.sha256,harness_sha256:s.rows['compile_source/harness/compile_new_module.py'].sha256,
 execution_inputs_sha256:s.rows['compile_source/harness/execution_inputs.json'].sha256,
 inventory_sha256:s.rows['compile_source/harness/import_inventory.json'].sha256,
 endpoint_plan_sha256:s.rows['compile_source/harness/endpoint_plan.json'].sha256,
 compile_contract_sha256:s.rows['compile_source/first_compile_contract.json'].sha256,
 dependency_guard_sha256:s.rows['require_actual_dependencies.py'].sha256,
 dependency_binding_sha256:s.rows['dependency_binding.json'].sha256,
 acceptance_contracts_sha256:s.rows['acceptance_contracts.json'].sha256,
 requirements_sha256:s.rows['requirements.json'].sha256,restorer_sha256:s.rows['restore_inputs.py'].sha256,
 installer_sha256:s.rows['install_new_source.py'].sha256,
 compile_source_files:['first_compile_contract.json','harness/compile_new_module.py','harness/endpoint_plan.json','harness/execution_inputs.json','harness/import_inventory.json','independent_lookup_repair_source_API_review.json','ProfileFactoredNumericCorrespondence.lean.txt'].map(path=>({path,sha256:s.rows['compile_source/'+path].sha256,bytes:s.rows['compile_source/'+path].bytes})),
 protected_paths:s.requirements.required_paths,distinct_payloads:s.requirements.distinct_payloads,prospective_compile_protection_entries:s.requirements.required_paths+1,
 compiler_command:s.compile_contract.command,required_review_status:'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_LOOKUP_KEY_MEANING_REPAIR2_FIRST_COMPILE_PACKET',
 required_compile_status:'PASS_PROFILE_FACTORED_NUMERIC_CORRESPONDENCE_LOOKUP_KEY_MEANING_REPAIR2_FIRST_COMPILE_SOURCE',
 dispatch_schema:'p196-profile-factored-numeric-correspondence-lookup-key-meaning-repair2-reviewed-dispatch-v1',
 stdout_diagnostic:{...old.stdout_diagnostic,schema:s.export_contract.protocol_schema,sha256:s.rows['print_retained_diagnostics.py'].sha256,producer_sha256:s.rows['print_retained_diagnostics.py'].sha256,producer_git_blob:s.rows['print_retained_diagnostics.py'].git_blob,producer_bytes:s.rows['print_retained_diagnostics.py'].bytes},
 source_preparation_review_role:'Genuine Root source/API delta review of the three-edit elaboration repair; target uncompiled.',
 operations_parent_commit:C.donor_commit,operations_parent_review_commit:C.prior_accepted_peer,
 operations_parent_review_sha256:pin(s.donor['source_operations_review.json']).sha256,
 operations_parent_review_git_blob:pin(s.donor['source_operations_review.json']).git_blob,
 operations_parent_review_path:'reference/accepted_operations_source_review.json',
 original_protected_paths_preserved:2398,original_payloads_preserved:1422,original_failed_target_compilations:4,repair_index:4,
 declaration_progress_contract:{...desc('elaboration_repair_evidence/declaration_progress_contract.json'),git_blob:s.rows['elaboration_repair_evidence/declaration_progress_contract.json'].git_blob},
 checkout_payload_index_sha256:s.rows['checkout_payload_index.json'].sha256,
 checkout_transport_contract_sha256:s.rows['checkout_transport_contract.json'].sha256,
 stdout_export_contract_sha256:s.rows['stdout_export_contract.json'].sha256,
 checkout_payload_tree:s.checkout.git_tree,checkout_payload_count:s.checkout.entry_count,
 checkout_total_payload_bytes:s.checkout.total_payload_bytes,checkout_maximum_payload_bytes:s.checkout.maximum_payload_bytes,
 lookup_key_meaning_repair_index:2,material_source_repair_contract_sha256:s.rows['material_source_repair_contract.json'].sha256,
 root_source_adoption_commit:C.source_review_commit,root_source_adoption_sha256:s.source_review.sha256,
 material_source_record_sha256:pin(s.source_raw['source_record.json']).sha256,
 material_source_derivation_sha256:pin(s.source_raw['source_derivation.json']).sha256,
 additional_material_source_evidence_paths:s.aliases.length,
 latest_failed_source_sha256:s.contract.previous_source_sha256,
 latest_failed_source_activation:s.contract.original_source_commit,latest_failed_source_run_id:s.contract.original_run_id,
 latest_failed_source_job_id:s.contract.original_job_id,latest_failure_custody_commit:C.failure_custody,
 latest_failure_verification_commit:C.failure_verification,
 latest_failure_verification_sha256:pin(s.evidence['root_failure_verification.json']).sha256,
 latest_failure_receipt_sha256:pin(s.evidence['compiler_receipt.json']).sha256,
 latest_failure_log_sha256:pin(s.evidence['compiler_log.log']).sha256,
 decoder_source_sha256:s.rows['decoder/decode_owned_compile_stdout.js'].sha256,
 decoder_source_git_blob:s.rows['decoder/decode_owned_compile_stdout.js'].git_blob,
 decoder_function:s.export_contract.matching_decoder_function,
 preserved_historical_gate_package:C.history,
 current_elaboration_repair_source_API_status:JSON.parse(s.source_review_raw).status,
 latest_failed_compiler_status:'COMPILER_ERROR',latest_failed_compiler_returncode:1,
 source_API_review_is_not_compile_acceptance:true,actual_new_binding_required:true
};
Object.assign(plan,changes);meta('plan.json',plan);s.plan=plan;
replace('run_first_compile.py',[
 ['fresh_paths','lookup_key_meaning_repair1','lookup_key_meaning_repair2'],
 ['current_plan',pin(s.donor['plan.json']).sha256,s.rows['plan.json'].sha256],
 ['complete_input_count',"PROTECTED_COUNT = int('2398')","PROTECTED_COUNT = int('2420')"],
 ['current_source_size',', 22687)',', 22937)'],
 ['current_preparation_path_count',"len(parent_inventory['files']) == 149","len(parent_inventory['files']) == 177"],
 ['current_preparation_description','All 149 reviewed material lookup-repair source-preparation files','All 177 reviewed material lookup-repair source-preparation files']
]);
const original=JSON.parse(s.donor['original_intake_binding_contract.json'].replaceAll('lookup_key_meaning_repair1','lookup_key_meaning_repair2').replaceAll('lookup-key-meaning-repair1','lookup-key-meaning-repair2'));
Object.assign(original,{prepared_mathematical_source:s.source,prepared_source_commit:C.source_commit,operations_plan:{...desc('plan.json'),git_blob:s.rows['plan.json'].git_blob},expected_branch:C.branch,expected_workflow:plan.workflow_path,
 fixed_role_projection:{...desc('decoder/role_projection.json'),git_blob:s.rows['decoder/role_projection.json'].git_blob},
 decoder:{...desc('decoder/decode_owned_compile_stdout.js'),git_blob:s.rows['decoder/decode_owned_compile_stdout.js'].git_blob},
 producer:{...desc('print_retained_diagnostics.py'),git_blob:s.rows['print_retained_diagnostics.py'].git_blob},
 export_contract:{...desc('stdout_export_contract.json'),git_blob:s.rows['stdout_export_contract.json'].git_blob}});
meta('original_intake_binding_contract.json',original);
const decoderContract={
 schema:'p196-factored-lookup-key-meaning-repair2-owned-compile-decoder-source-contract-v1',
 status:'SOURCE_ONLY_NEW_DECODER_INDEPENDENT_REVIEW_AND_ACTUAL_BINDING_PENDING',
 decoder_function:plan.decoder_function,decoder:pin(s.raw['decoder/decode_owned_compile_stdout.js']),
 producer:pin(s.raw['print_retained_diagnostics.py']),export_contract:pin(s.raw['stdout_export_contract.json']),
 parent_decoder_source_commit:'21bb1e58e4b09c7964be8757d457b4660f96d55f',
 parent_decoder_source:pin(s.donor['decoder/decode_owned_compile_stdout.js']),
 parent_decoder_review_commit:C.prior_accepted_peer,parent_decoder_review:pin(s.donor['decoder_source_review.json']),
 parent_producer_commit:C.donor_commit,parent_producer:pin(s.donor['print_retained_diagnostics.py']),
 prepared_operations_commit:null,prepared_operations_prefix:C.prefix,prepared_plan:pin(s.raw['plan.json']),
 prepared_mathematical_source_commit:C.source_commit,prepared_mathematical_source:s.source,
 exact_roles:s.role_projection.roles,protocol:s.export_contract.protocol_schema,
 maximum_input_utf8_bytes:67108864,maximum_file_bytes:2097152,maximum_total_bytes:8388608,chunk_bytes:3072,
 unpaired_utf16_surrogates_refused:true,input_bound_before_split_and_json:true,
 required_actual_tuple:original.required_actual_tuple,actual_source_commit:null,actual_run_id:null,actual_job_id:null,
 actual_run_attempt:null,actual_workspace:null,actual_original_log_sha256:null,actual_original_log_bytes:null,
 actual_artifact_id:null,independent_source_review:null,independent_operations_review:null,independent_actual_binding_review:null,
 original_log_acquisition_limit:1,decoder_invocation_limit:1,source_evaluations:0,decoder_invocations:0,
 original_log_requests:0,fixture_calls:0,proof_calls:0,compiler_calls:0,
 original_intake_owner:'Root',activation_owner:'Root',source_only:true,execution_authorized:false,
 proof_acceptance:false,original_proof_stage_status:'NOT_INFERRED',P196:'UNRESOLVED'
};
put('decoder/new_source_contract.json',json(decoderContract));
const boundary=clone(JSON.parse(s.donor['source_only_boundary.json']));
Object.assign(boundary,{schema:'p196-factored-lookup-key-meaning-repair2-source-only-boundary-v1',
 mathematical_source:{commit:C.source_commit,...s.source,source_API_commit:C.source_review_commit,source_API:s.source_review,root_adoption_commit:C.source_review_commit,root_adoption:s.source_review},
 prior_mathematical_source_compiler_calls:4,
 latest_failure:{source_commit:s.contract.original_source_commit,run_id:s.contract.original_run_id,job_id:s.contract.original_job_id,attempt:1,custody_commit:C.failure_custody,verification_commit:C.failure_verification,status:'COMPILER_ERROR',source_sha256:s.contract.previous_source_sha256,original_log_requests:1,decoder_invocations:1,artifact_reads:0,accepted_endpoints:0,object:null,compiled_report:null,all_progress_markers_observed:24,error_generated_sorryAx_reports_rejected:true},
 source_delta:{private_helper_parenthesization_corrected:true,both_native_key_equalities_explicit:true,four_public_statement_bytes_unchanged:true,all_existing_definitions_unchanged:true,later_source_from_marker07_unchanged:true,progress_markers:24,maximum_progress_raw_bytes:1062},
 preservation:{original_destinations:2398,original_payload_locators:1422,added_evidence_aliases:s.aliases.length,restored_paths:s.requirements.required_paths,payload_locators:s.requirements.distinct_payloads,prospective_compiler_protections:s.requirements.required_paths+1},
 fresh_scope:{package:C.prefix,relative_workspace:C.relative_d,stage:'/tmp/p196_profile_factored_numeric_correspondence_lookup_key_meaning_repair2_compile_staging',branch:C.branch,workflow_draft:plan.workflow_path},
 current_decoder:{source_sha256:plan.decoder_source_sha256,producer_sha256:s.rows['print_retained_diagnostics.py'].sha256,protocol:s.export_contract.protocol_schema,source_review:null,actual_binding:null,required_before_original_intake:true}});
meta('source_only_boundary.json',boundary);
s.dispatch_fields=[...s.raw['run_first_compile.py'].slice(s.raw['run_first_compile.py'].indexOf("bindings = {"),s.raw['run_first_compile.py'].indexOf("    for key, value in bindings.items():")).matchAll(/'([a-z_]+_sha256)'\s*:/g)].map(m=>m[1]);

}

// explicit_source_workflow_path_correction
{
const history='history/author_prepublication_workflow_prefix_0001';
for(const path of ['workflow.yml.draft','plan.json','run_first_compile.py','derivations/workflow.yml.draft.json','derivations/metadata_plan.json.json','derivations/run_first_compile.py.json']){
 put(history+'/'+path,s.raw[path]);
}
replace('workflow.yml.draft',[
 ['fresh_paths','lookup_key_meaning_repair1','lookup_key_meaning_repair2'],
 ['fresh_owned_branch_and_artifact','lookup-key-meaning-repair1','lookup-key-meaning-repair2'],
 ['current_source_preparation_path','source_lookup_key_meaning_repair_0001','source_lookup_key_meaning_repair_0002']
]);
s.plan.workflow_sha256=s.rows['workflow.yml.draft'].sha256;
meta('plan.json',s.plan);
replace('run_first_compile.py',[
 ['fresh_paths','lookup_key_meaning_repair1','lookup_key_meaning_repair2'],
 ['current_plan',pin(s.donor['plan.json']).sha256,s.rows['plan.json'].sha256],
 ['complete_input_count',"PROTECTED_COUNT = int('2398')","PROTECTED_COUNT = int('2420')"],
 ['current_source_size',', 22687)',', 22937)'],
 ['current_preparation_path_count',"len(parent_inventory['files']) == 149","len(parent_inventory['files']) == 177"],
 ['current_preparation_description','All 149 reviewed material lookup-repair source-preparation files','All 177 reviewed material lookup-repair source-preparation files']
]);
const intake=JSON.parse(s.raw['original_intake_binding_contract.json']);
intake.operations_plan={...desc('plan.json'),git_blob:s.rows['plan.json'].git_blob};meta('original_intake_binding_contract.json',intake);
const dc=JSON.parse(s.raw['decoder/new_source_contract.json']);dc.prepared_plan=pin(s.raw['plan.json']);put('decoder/new_source_contract.json',json(dc));
put(history+'/correction.json',json({schema:'p196-new-source-prepublication-metadata-correction-v1',reason:'The complete project sparse checkout already covered the new preparation, but the explicit source subdirectory retained the old suffix. Replace that redundant path with the current immutable preparation in checkout and artifact declarations.',changed_source_path:'workflow.yml.draft',program_logic_changed:false,subject_calls:0,old_validator_calls:0,previous_validation_result:null,current_validation_pending:true}));
s.derivations=[...new Set(s.derivations)];s.json_derivations=[...new Set(s.json_derivations)];

}
return s;
}
return constructRepair2Operations;
