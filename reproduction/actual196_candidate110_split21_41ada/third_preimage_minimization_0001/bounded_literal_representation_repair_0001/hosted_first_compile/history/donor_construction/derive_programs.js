function deriveThirdPartitionRepairPrograms(input,donor,H,checkpoint){
 const clone=x=>JSON.parse(JSON.stringify(x)),s=clone(input),f=s.files,o=s.objects,c=s.config,old=donor["metadata/current_construction_config.json"].data,oldPlan=donor["plan.json"].data;
 const raw=(p,t)=>(f[p]={raw:t,pin:H.pinText(t)},f[p].pin),json=(p,x)=>(o[p]=x,raw(p,JSON.stringify(x,null,2)+"\n")),pin=p=>f[p].pin,sha=p=>pin(p).sha256,desc=p=>({path:p,...pin(p)}),J=p=>clone(donor[p].data||JSON.parse(donor[p].raw));
 const mappings=[
 [old.package,c.package],[old.source_prefix,c.source_prefix],[old.staging,c.staging],[old.runtime,c.runtime],
 [old.workflow_path,c.workflow_path],[old.branch,c.branch],[old.branch.replace("research/","research-"),c.branch.replace("research/","research-")],
 [old.decoder_function,c.decoder_function],[old.protocol,c.protocol],[old.base_schema,c.base_schema],
 [old.source.sha256,c.source.sha256],[old.source.git_blob,c.source.git_blob],[old.source_commit,c.source_commit],
 [old.operations_status,c.operations_status],[old.compile_status,c.compile_status],[old.decoder_status,c.decoder_status],
 [old.source_API_status,c.source_API_status],[old.Root_source_API_status,c.Root_source_API_status],
 [old.source_API.record.sha256,c.source_API.sha256],[old.Root_source_API.record.sha256,c.Root_source_API.sha256],
 [old.Root_source_API_commit,c.Root_source_API_commit],[old.source_API_schema,c.source_API_schema],[old.Root_source_API_schema,c.Root_source_API_schema]
 ];
 const transform=x=>typeof x==="string"?mappings.reduce((a,[b,d])=>b===d?a:a.split(b).join(d),x):Array.isArray(x)?x.map(transform):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,transform(v)])):x;
 s.mappings=mappings;s.derivations=[];
 function derive(path,extra){
  const source=donor[path];if(typeof source?.raw!=="string")throw Error("Missing exact donor "+path);let text=source.raw;const operations=[];
  function edit(label,from,to,count=null){if(from===to)return;const n=text.split(from).length-1;if(count!==null&&n!==count)throw Error(path+" selector "+label+" expected "+count+" got "+n);if(!n)return;const before=H.pinText(text),parts=text.split(from),offsets=[];let next=parts[0];for(let i=1;i<parts.length;i++){offsets.push(next.length);next+=to+parts[i];}let inverse=next;for(let i=offsets.length-1;i>=0;i--)inverse=inverse.slice(0,offsets[i])+from+inverse.slice(offsets[i]+to.length);if(inverse!==text)throw Error("Inverse mismatch "+path);text=next;operations.push({label,from,to,count:n,result_offsets:offsets,before,after:H.pinText(text)});}
  for(const[a,b]of mappings)edit("Current exact source authority and distinct repair scope",a,b);
  const oldBytes=String(old.source.bytes),n=text.split(oldBytes).length-1,bounded=(text.match(new RegExp("\\b"+oldBytes+"\\b","g"))||[]).length;if(n!==bounded)throw Error("Ambiguous numeric source size "+path);if(n)edit("Exact current source and checkout maximum",oldBytes,String(c.source.bytes),n);
  if(extra)extra(edit,()=>text);
  raw(path,text);s.derivations.push({path,donor:source.pin,donor_commit:c.donor.commit,result:pin(path),operations,exact_forward_and_positional_inverse:true,subject_executed:false});if(checkpoint)checkpoint(s);
 }
 const diagnostic={source_declared_progress_markers:32,progress_markers_may_be_partial_or_absent:true,compiler_log_is_opaque_raw_bytes:true,all_markers_required_for_custody:false,marker_presence_is_not_proof_acceptance:true,marker_absence_is_not_failure_localization:true,truncated_last_line_preserved:true,actual_failure_receipts_preserved:true,decoder_never_evaluates_or_classifies_compiler_log:true,compiler_progress_separate_from_fresh_imported_axiom_audit:true};
 const axiomPolicy={allowed_axioms:["propext","Classical.choice","Quot.sound"],actual_axioms:null,allowance_is_not_exact_prediction:true,forbidden_axioms:["sorryAx","Lean.ofReduceBool"],fresh_ordered_endpoint_audit_required:true};
 Object.assign(o["compile_source/harness/endpoint_plan.json"],{expected_axioms_policy_is_allowance:true,exact_predicted_axiom_lists:null,forbidden_axioms:axiomPolicy.forbidden_axioms,progress_messages_are_not_endpoint_audits:true});json("compile_source/harness/endpoint_plan.json",o["compile_source/harness/endpoint_plan.json"]);
 derive("compile_source/harness/compile_new_module.py",e=>{
  e("Current accepted-import receipt",oldPlan.accepted_import_receipt_sha256,sha("accepted_imports.json"),1);
  e("Current protected execution inputs",oldPlan.execution_inputs_sha256,sha("compile_source/harness/execution_inputs.json"),1);
 });
 derive("restore_inputs.py",e=>{
  e("Current restoration requirements",oldPlan.requirements_sha256,sha("requirements.json"),2);
  e("Current checkout index",oldPlan.checkout_payload_index_sha256,sha("checkout_payload_index.json"),1);
  e("Current checkout tree",oldPlan.checkout_payload_tree,c.checkout.tree,1);
  e("Current checkout index byte size","CHECKOUT_INDEX_BYTES = "+donor["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,1);
  e("Current checkout total byte bound","index['total_payload_bytes'] == "+oldPlan.checkout_payload_bytes,"index['total_payload_bytes'] == "+c.checkout.bytes,1);
 });
 derive("official/replay_owned_module.py");
 derive("official/run_same_object.py",e=>e("Current same-object helper",oldPlan.official_helper_sha256,sha("official/replay_owned_module.py"),1));
 derive("print_retained_diagnostics.py");
 derive("owned_decoder/decode_owned_original.js");
 derive("workflow.yml.draft",e=>e("Distinct repair title",c.name+" first compile and same-object verification",c.name+" partition repair1 compile and same-object verification",1));
 derive("require_actual_dependencies.py",(e,get)=>{
  e("Separate current source commit from genuine peer review commit","plan['compile_preparation_commit'] == plan['source_api_review_commit'], 'Exact independent source/API subject'","plan['compile_preparation_commit'] == source_review['source_commit'], 'Exact independent source/API subject'",1);
  const start="    root_review_raw = (package / 'reference/current_Root_source_API_review.json').read_bytes()";
  const end="    need(verification['schema']";
  const a=get().indexOf(start),b=get().indexOf(end,a);if(a<0||b<0)throw Error("Exact current API span");
  const block=[
   start,
   "    need(contracts['source_API_roles_alias_one_exact_Root_record'] is False and",
   "         binding['source_API_roles_alias_one_exact_Root_record'] is False and",
   "         plan['source_API_roles_alias_one_exact_Root_record'] is False and",
   "         plan['source_API_unique_authority_count'] == 2 and root_review_raw != source_review_raw and",
   "         source_review['schema'] == '"+c.source_API_schema+"' and",
   "         root_review['schema'] == '"+c.Root_source_API_schema+"' and",
   "         source_review['status'] == '"+c.source_API_status+"' and",
   "         root_review['status'] == '"+c.Root_source_API_status+"' and",
   "         root_review['peer_publication']['commit'] == plan['source_api_review_commit'] == '"+c.source_API_commit+"' and",
   "         root_review['peer_review']['sha256'] == plan['source_api_review_sha256'] and",
   "         root_review['peer_review']['git_blob'] == source_review_identity['git_blob'] and",
   "         root_review['peer_review']['bytes'] == source_review_identity['bytes'] and",
   "         source_review['source_commit'] == root_review['source']['commit'] == plan['compile_preparation_commit'] == '"+c.source_commit+"' and",
   "         root_review['source']['sha256'] == source_review['source']['sha256'] == plan['source_sha256'] and",
   "         root_review['source']['git_blob'] == source_review['source']['git_blob'] == plan['source_git_blob'] and",
   "         root_review['source']['bytes'] == source_review['source']['bytes'] == plan['source_bytes'] == "+c.source.bytes+" and",
   "         root_review['module'] == source_review['module'] == MODULE and",
   "         source_review['namespace'] == root_review['namespace'] == '"+c.namespace+"' and",
   "         source_review['direct_imports'] == ['"+c.direct_import+"'] and",
   "         root_review['accepted_dependencies'] == source_review['accepted_imports'] == 13 and",
   "         root_review['target_closure'] == source_review['total_closure'] == 14 and",
   "         root_review['pending_FULL_dependencies'] == source_review['pending_FULL_imports'] == 0 and",
   "         source_review['endpoint_count'] == root_review['endpoint_count'] == 2 and",
   "         root_review['endpoints'] == source_review['public_endpoints'] == plan['endpoints'] and",
   "         root_review['source_status'] == source_review['proof_status'] == 'UNCOMPILED' and",
   "         source_review['source_changed'] is True and",
   "         root_review['literal_arrays_exact'] is root_review['public_statements_exact'] is source_review['public_statements_exact'] is True and",
   "         source_review['new_private_abbreviations'] == 1 and source_review['new_private_block_theorems'] == root_review['block_count'] == 31 and",
   "         root_review['block_width'] == 256 and root_review['last_block_size'] == 197 and",
   "         root_review['accepted_consumer']['input_alphabet'] == 'Fin 19' and",
   "         root_review['accepted_consumer']['progress_markers'] == 32 and",
   "         root_review['proposed_limits'] == source_review['proposed_limits'] == {'compile_seconds': 600, 'same_object_kernel_seconds': 600, 'fresh_axiom_audit_seconds': 60, 'address_space_bytes': 8589934592, 'threads': 1, 'stack_kib': 262144, 'warnings_fatal': True} and",
   "         root_review['axiom_policy'] == {'allowance': ['propext', 'Classical.choice', 'Quot.sound'], 'actual': None, 'forbidden': ['sorryAx', 'Lean.ofReduceBool'], 'fresh_ordered_two_endpoint_audit_required': True} and",
   "         source_review['axiom_policy']['policy_is_allowance_not_exact_prediction'] is True and",
   "         root_review['current_compiler_calls'] == root_review['current_kernel_calls'] == root_review['current_finite_evaluations'] == 0 and",
   "         source_review['subject_calls'] == source_review['compiler_calls'] == source_review['kernel_calls'] == source_review['finite_evaluations'] == 0 and",
   "         root_review['actual_object'] is None and source_review['accepted_endpoints'] == 0 and",
   "         root_review['full_kernel_acceptance'] is source_review['full_acceptance'] is False and",
   "         root_review['execution_authorized'] is source_review['execution_authorized'] is False and",
   "         root_review['old_actual_scope_permanently_closed'] is True and",
   "         root_review['P196'] == source_review['P196'] == 'UNRESOLVED',",
   "         'Exact partition/abbrev source/API, Core13 closure, closed old timeout and finite repair budget')",
   ""
  ].join("\n");
  e("Current partition repair peer and Root typed schemas",get().slice(a,b),block,1);
 });
 const resources={compiler_timeout_seconds:600,same_object_kernel_timeout_seconds:600,fresh_imported_axiom_timeout_seconds:60,official_timeout_by_stage:{official_kernel_replay:600,imported_axiom_audit:60},scheduled_proof_stage_budget_seconds:1260,compile_child_outer_timeout_seconds:660,official_child_outer_timeout_seconds:720,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true};
 const contract=transform(J("compile_source/first_compile_contract.json"));
 Object.assign(contract,{source_bytes:c.source.bytes,source_boundary_commit:c.source_commit,source_review_status:c.source_API_status,harness_sha256:sha("compile_source/harness/compile_new_module.py"),execution_inputs_sha256:sha("compile_source/harness/execution_inputs.json"),inventory_sha256:sha("compile_source/harness/import_inventory.json"),endpoint_plan_sha256:sha("compile_source/harness/endpoint_plan.json"),requirements_sha256:sha("requirements.json"),accepted_import_receipt_sha256:sha("accepted_imports.json"),source_review_sha256:c.source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_API_review_sha256:c.Root_source_API.sha256,target_axiom_print_commands:2,first_timeout_seconds:600,...resources,diagnostic_progress_policy:diagnostic,axiom_policy:axiomPolicy});
 json("compile_source/first_compile_contract.json",contract);
 derive("install_new_source.py",e=>e("Current compile contract",oldPlan.compile_contract_sha256,sha("compile_source/first_compile_contract.json"),1));
 const lineage={...clone(c.donor),accepted_checks_replayed:0,subject_programs_executed:false};
 const projection=transform(J("owned_decoder/role_projection.json"));Object.assign(projection,{module:c.module,protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),decoder:desc("owned_decoder/decode_owned_original.js")});json("owned_decoder/role_projection.json",projection);
 const decoder=transform(J("owned_decoder/binding_contract.json"));
 Object.assign(decoder,{function_name:c.decoder_function,decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),protocol:c.protocol,scope:{module:c.module,source:c.source,endpoint_count:2,endpoints:c.endpoints,accepted_dependencies:13,prospective_target_closure:14,pending_FULL_dependencies:0},accepted_donor:{commit:c.donor.commit,source:donor["owned_decoder/decode_owned_original.js"].pin,source_operations_acceptance:c.donor.accepted_operations,accepted_checks_replayed:0},reviewed_immediate_template:lineage,current_role_projection:desc("owned_decoder/role_projection.json"),current_dependency_guard_sha256:sha("require_actual_dependencies.py"),branch:c.branch,workflow_path:c.workflow_path,package:c.package,runtime:"/workspace/scratch/41adaf5a294f/"+c.runtime,staging:c.staging,diagnostic_progress_policy:diagnostic,axiom_policy:axiomPolicy});
 json("owned_decoder/binding_contract.json",decoder);
 const stdout=transform(J("stdout_export_contract.json"));Object.assign(stdout,{protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),source:{module:c.module,...c.source},endpoint_count:2,endpoints:c.endpoints,current_genuine_FULL_dependencies:13,source_stages:{target_compiler:1,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:2},diagnostic_progress_policy:diagnostic});json("stdout_export_contract.json",stdout);
 const intake=transform(J("original_intake_contract.json"));Object.assign(intake,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),module:c.module,source:c.source,source_commit:c.source_commit,endpoint_count:2,endpoints:c.endpoints,protocol:c.protocol,fixed_role_projection:desc("owned_decoder/role_projection.json"),prior_subject_originals:"The original 1,442,482-byte ThirdPreimage TIMEOUT scope is permanently closed. The current partition/abbrev source has no actual attempt, object or original.",prior_failed_scope:c.closed_prior_target_scopes[0],closed_prior_scopes:c.closed_prior_target_scopes,prior_failed_scope_closed:true,diagnostic_progress_policy:diagnostic,axiom_policy:axiomPolicy});json("original_intake_contract.json",intake);
 const budget={schema:c.base_schema+"-finite-first-attempt-budget-v1",status:"ROOT_RESERVED_UNMEASURED_CHANGED_SOURCE_FIRST_COMPILE",source:c.source,Root_budget:c.Root_budget,declared_source_bytes:c.source.bytes,declared_original_states:7877,declared_quotient_states:5817,alphabet:"Fin 19",ordered_public_endpoints:2,source_finite_certificate_sites:31,source_progress_markers:32,finite_certificate_evaluations:0,table_or_transition_evaluations:0,...resources,workflow_timeout_minutes:75,restoration_outer_timeout_seconds:1800,source_maxHeartbeats_unchanged:4000000,source_maxRecDepth_unchanged:10000,harness_per_file_safety_ceiling_seconds:1200,resource_measurements:null,old_actual_failure:c.closed_prior_target_scopes[0],profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,rationale:"The changed partition/abbrev certificate keeps the accepted 600/600/60 finite limits. Thirty-one private blocks and balanced assembly are source changes, not a measured speedup. Partial compiler progress is retained without attributing the old empty-log timeout to a declaration.",oversized_object:"Retain whole artifact and exact output metadata; do not recompile to replace missing object transport."};json("metadata/first_attempt_budget.json",budget);
 const plan=transform(J("plan.json"));
 Object.assign(plan,{package:c.package,branch:c.branch,workflow_path:c.workflow_path,module:c.module,source_sha256:c.source.sha256,source_git_blob:c.source.git_blob,source_bytes:c.source.bytes,compile_preparation_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:c.parent_source_files,parent_source_inventory_sha256:sha("history/parent_source_inventory.json"),checkout_payload_count:c.checkout.count,checkout_payload_bytes:c.checkout.bytes,checkout_maximum_payload_bytes:c.checkout.maximum,checkout_payload_tree:c.checkout.tree,source_api_review_commit:c.source_API_commit,source_api_review_sha256:c.source_API.sha256,source_preparation_review_sha256:c.source_API.sha256,source_Root_API_adoption_sha256:c.Root_source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_api_review_sha256:c.Root_source_API.sha256,source_API_roles_alias_one_exact_Root_record:false,source_API_unique_authority_count:2,required_review_status:c.operations_status,required_compile_status:c.compile_status,required_decoder_status:c.decoder_status,old_target_attempts:1,current_source_attempts:0,source_proof_status:c.source_proof_status,prospective_current_source_API_required_status:c.source_API_status,donor_operations:lineage,reviewed_immediate_template:lineage,accepted_source_object_pairs_unchanged:true,prior_target_execution_known:true,prior_target_failure_claimed:true,closed_prior_scopes:c.closed_prior_target_scopes,current_source_API_schema:c.source_API_schema,current_Root_source_API_schema:c.Root_source_API_schema,target_axiom_print_commands:2,first_timeout_seconds:600,...resources,per_attempt_maximum_seconds:4500,workflow_timeout_minutes:75,Root_finite_budget_reservation:c.Root_budget,resource_measurements:null,diagnostic_progress_policy:diagnostic,axiom_policy:axiomPolicy,source_certificate_blocks:31,source_progress_markers:32});
 const digestPaths={restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
 for(const[k,p]of Object.entries(digestPaths))plan[k]=sha(p);
 plan.compile_source_files=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json",c.name+".lean.txt"].map(p=>({path:p,...pin("compile_source/"+p)}));
 plan.owned_stdout_decoder={...desc("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function};
 plan.stdout_diagnostic={...plan.stdout_diagnostic,schema:c.protocol,source:"print_retained_diagnostics.py",sha256:sha("print_retained_diagnostics.py")};json("plan.json",plan);
 derive("run_first_compile.py",e=>{
  e("Current plan",donor["plan.json"].pin.sha256,sha("plan.json"),1);
  e("Current19-file canonical source inventory","len(parent_inventory['files']) == 23","len(parent_inventory['files']) == 19",1);
  e("Current canonical source inventory description","Twenty-three exact canonical source/API custody inputs","Nineteen exact partition/abbrev source custody inputs",1);
  e("Correct descriptive inherited axiom print count","'target_axiom_print_commands': 4","'target_axiom_print_commands': 2",1);
 });
 s.lineage=lineage;s.digest_paths=digestPaths;s.resources=resources;s.diagnostic_progress_policy=diagnostic;s.axiom_policy=axiomPolicy;s.source_program_evaluations=0;if(checkpoint)checkpoint(s);return s;
}
return deriveThirdPartitionRepairPrograms;
