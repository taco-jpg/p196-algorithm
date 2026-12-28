function derivePositiveRepair2Programs(input,donor,H,checkpoint){
 const s=JSON.parse(JSON.stringify(input)),f=s.files,o=s.objects,c=s.config,old=JSON.parse(donor["metadata/current_construction_config.json"].raw),oldPlan=JSON.parse(donor["plan.json"].raw),J=p=>JSON.parse(donor[p].raw),clone=x=>JSON.parse(JSON.stringify(x));
 const raw=(p,t)=>(f[p]={raw:t,pin:H.pinText(t)},f[p].pin),json=(p,x)=>(o[p]=x,raw(p,JSON.stringify(x,null,2)+"\n")),pin=p=>f[p].pin,sha=p=>pin(p).sha256,desc=p=>({path:p,...pin(p)});
 const mappings=[
 [old.package,c.package],[old.source_prefix,c.source_prefix],[old.staging,c.staging],[old.runtime,c.runtime],
 [old.workflow_path,c.workflow_path],[old.branch,c.branch],[old.branch.replace("research/","research-"),c.branch.replace("research/","research-")],
 [old.decoder_function,c.decoder_function],[old.protocol,c.protocol],
 [old.base_schema,c.base_schema],
 [old.source_commit,c.source_commit],[old.source.sha256,c.source.sha256],[old.source.git_blob,c.source.git_blob],
 [old.operations_status,c.operations_status],[old.compile_status,c.compile_status],[old.decoder_status,c.decoder_status],
 [old.source_API_status,c.source_API_status],[old.source_API_commit,c.source_API_commit],[old.Root_source_API_commit,c.Root_source_API_commit],
 [old.source_API.record.sha256,c.source_API.sha256],[old.Root_source_API.record.sha256,c.Root_source_API.sha256]
 ];
 function transform(x){
  if(typeof x==="string"){for(const[a,b]of mappings)if(a!==b)x=x.split(a).join(b);return x;}
  if(Array.isArray(x))return x.map(transform);
  if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,transform(v)]));
  return x;
 }
 s.mappings=mappings;s.derivations=[];
 function derive(path,extra,unchanged=false){
  const source=donor[path];if(!source||typeof source.raw!=="string")throw Error("Missing exact donor source "+path);
  let text=source.raw;const operations=[];
  function edit(label,from,to,count=null){
   if(from===to)return;
   const n=text.split(from).length-1;
   if(count!==null&&n!==count)throw Error(path+" selector "+label+" expected "+count+" got "+n);
   if(!n)return;
   const before=H.pinText(text),parts=text.split(from),offsets=[];let next=parts[0];
   for(let i=1;i<parts.length;i++){offsets.push(next.length);next+=to+parts[i];}
   let inverse=next;for(let i=offsets.length-1;i>=0;i--)inverse=inverse.slice(0,offsets[i])+from+inverse.slice(offsets[i]+to.length);
   if(inverse!==text)throw Error("Nonreversible current source delta "+path);
   text=next;operations.push({label,from,to,count:n,result_offsets:offsets,before,after:H.pinText(text)});
  }
  if(!unchanged){
   for(const[a,b]of mappings)edit("current repair scope and exact identity",a,b);
   const oldBytes=String(old.source.bytes), all=text.split(oldBytes).length-1,bounded=(text.match(new RegExp("\\b"+oldBytes+"\\b","g"))||[]).length;
   if(all!==bounded)throw Error("Ambiguous source-byte literal "+path);
   if(bounded)edit("exact current source byte count",oldBytes,String(c.source.bytes),bounded);
   if(extra)extra(edit,()=>text);
  }
  raw(path,text);if(unchanged)f[path].existing_blob=true;
  s.derivations.push({path,donor:source.pin,donor_commit:c.donor.commit,result:pin(path),operations,exact_forward_and_positional_inverse:true,subject_executed:false});
  if(checkpoint)checkpoint(s);
 }
 derive("compile_source/harness/compile_new_module.py",e=>{
  e("current accepted-import receipt",oldPlan.accepted_import_receipt_sha256,sha("accepted_imports.json"),1);
  e("current protected input descriptor",oldPlan.execution_inputs_sha256,sha("compile_source/harness/execution_inputs.json"),1);
 });
 derive("restore_inputs.py",e=>{
  e("current restoration requirements",oldPlan.requirements_sha256,sha("requirements.json"),2);
  e("current checkout index",oldPlan.checkout_payload_index_sha256,sha("checkout_payload_index.json"),1);
  e("current checkout tree",oldPlan.checkout_payload_tree,c.checkout.tree,1);
  e("current checkout index byte count","CHECKOUT_INDEX_BYTES = "+donor["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,1);
  e("current checkout byte total","index['total_payload_bytes'] == "+oldPlan.checkout_payload_bytes,"index['total_payload_bytes'] == "+c.checkout.bytes,1);
 });
 derive("official/replay_owned_module.py",null,true);
 derive("official/run_same_object.py");
 derive("print_retained_diagnostics.py");
 derive("owned_decoder/decode_owned_original.js");
 derive("workflow.yml.draft",e=>e("distinct repaired workflow title",c.name+" elaboration repair1 compile and same-object verification",c.name+" elaboration repair2 compile and same-object verification",1));
 derive("require_actual_dependencies.py",(e,get)=>{
  const start="    root_review_raw = (package / 'reference/current_Root_source_API_review.json').read_bytes()";
  const end="         'Exact distinct repair source/API records; four repaired sites and permanently closed failed scope')";
  const a=get().indexOf(start),b=get().indexOf(end,a);if(a<0||b<0)throw Error("Exact donor repair1 API block missing");
  const block=[
   start,
   "    need(contracts['source_API_roles_alias_one_exact_Root_record'] is False and",
   "         binding['source_API_roles_alias_one_exact_Root_record'] is False and",
   "         plan['source_API_roles_alias_one_exact_Root_record'] is False and",
   "         plan['source_API_unique_authority_count'] == 2 and",
   "         plan['source_api_review_commit'] == '"+c.source_API_commit+"' and",
   "         plan['Root_source_API_commit'] == '"+c.Root_source_API_commit+"' and",
   "         root_review_raw != source_review_raw and",
   "         source_review['schema'] == '"+c.source_API_schema+"' and",
   "         root_review['schema'] == '"+c.Root_source_API_schema+"' and",
   "         source_review['status'] == '"+c.source_API_status+"' and",
   "         root_review['status'] == '"+c.Root_source_API_status+"' and",
   "         root_review['source_commit'] == source_review['reviewed_commit'] == plan['compile_preparation_commit'] and",
   "         root_review['source_sha256'] == source_review['source_sha256'] == plan['source_sha256'] and",
   "         root_review['source_git_blob'] == source_review['source_git_blob'] == plan['source_git_blob'] and",
   "         root_review['source_bytes'] == source_review['source_bytes'] == plan['source_bytes'] == 13860 and",
   "         root_review['source']['sha256'] == source_review['current_source']['sha256'] == plan['source_sha256'] and",
   "         root_review['source']['git_blob'] == source_review['current_source']['git_blob'] == plan['source_git_blob'] and",
   "         root_review['source']['bytes'] == source_review['current_source']['bytes'] == plan['source_bytes'] and",
   "         root_review['source']['path'] == source_review['current_source']['path'] == 'CertifiedPositivePrefixIsolation0001.lean' and",
   "         root_review['module'] == source_review['module'] == MODULE and",
   "         root_review['namespace'] == source_review['namespace'] == 'Agent104.DFASafety.NativeRefinements.CertifiedPositivePrefixIsolation0001' and",
   "         root_review['direct_imports'] == source_review['direct_imports'] == ['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'] and",
   "         root_review['accepted_imports'] == source_review['accepted_imports'] == 13 and",
   "         root_review['total_closure'] == source_review['total_closure'] == 14 and",
   "         source_review['pending_FULL_imports'] == 0 and",
   "         root_review['endpoint_count'] == source_review['endpoint_count'] == 4 and",
   "         root_review['endpoints'] == source_review['endpoints'] == plan['endpoints'] and",
   "         root_review['source_declarations'] == source_review['source_declarations'] == 21 and",
   "         root_review['source_definitions'] == source_review['source_definitions'] == 8 and",
   "         root_review['source_theorems'] == source_review['source_theorems'] == 13 and",
   "         root_review['independent_review']['commit'] == plan['source_api_review_commit'] and",
   "         root_review['independent_review']['record']['sha256'] == plan['source_api_review_sha256'] and",
   "         root_review['independent_review']['record']['git_blob'] == source_review_identity['git_blob'] and",
   "         root_review['independent_review']['record']['bytes'] == source_review_identity['bytes'] and",
   "         root_review['proof_status'] == root_review['source_status'] == source_review['proof_status'] == 'UNCOMPILED' and",
   "         source_review['changed_proof_sites'] == 1 and source_review['removed_bytes'] == 8 and",
   "         root_review['source_changes']['proof'] == source_review['changed_proof'] == 'trie_edges_checked' and",
   "         root_review['source_changes']['removed_bytes'] == 8 and",
   "         root_review['source_changes']['other_source_bytes_unchanged'] is True and",
   "         root_review['source_changes']['underlying_auxiliary_exception_unconfirmed'] is True and",
   "         source_review['all_definition_bodies_unchanged'] is True and",
   "         source_review['all_theorem_statements_unchanged'] is True and",
   "         source_review['other_theorem_bodies_unchanged'] is True and",
   "         source_review['forward_delta_exact'] is source_review['inverse_delta_exact'] is True and",
   "         source_review['local_constructive_match_instance_unchanged'] is True and",
   "         source_review['plain_decide_only'] is True and",
   "         source_review['native_decide_not_introduced'] is True and",
   "         source_review['Classical_decider_not_introduced'] is True and",
   "         source_review['axioms_not_introduced'] is True and",
   "         source_review['new_source_compile_observed'] is False and",
   "         source_review['failed_sorryAx_not_accepted'] is True and",
   "         source_review['old_original_decoder_scopes_closed'] is True and",
   "         root_review['failed_actual']['commit'] == source_review['failed_actual']['Root_commit'] == '72f4bfbff50f9d06944cebf53dd96a392893ef72' and",
   "         root_review['failed_actual']['source_bytes'] == 13868 and",
   "         root_review['failed_actual']['permanently_closed'] is True and",
   "         root_review['failed_actual']['original'] == root_review['failed_actual']['observer'] == root_review['failed_actual']['decoder'] == 1 and",
   "         root_review['failed_actual']['archive'] == root_review['failed_actual']['accepted_endpoints'] == 0 and",
   "         root_review['actual_compile'] is None and source_review['actual_compile'] is None and",
   "         root_review['actual_object'] is None and source_review['actual_object'] is None and",
   "         root_review['full_kernel_acceptance'] is False and source_review['full_kernel_acceptance'] is False and",
   "         root_review['execution_authorized'] is False and source_review['activation_authorized'] is False and",
   "         root_review['P196'] == source_review['P196'] == 'UNRESOLVED',",
   "         'Exact distinct repair2 source/API records; one eight-byte deletion and permanently closed repair1 failure')"
  ].join("\n");
  e("current repair2 schema, scalar selectors and closed failure",get().slice(a,b+end.length),block,1);
 });
 const contract=transform(J("compile_source/first_compile_contract.json"));
 Object.assign(contract,{source_bytes:c.source.bytes,source_boundary_commit:c.source_commit,source_review_status:c.source_API_status,harness_sha256:sha("compile_source/harness/compile_new_module.py"),execution_inputs_sha256:sha("compile_source/harness/execution_inputs.json"),inventory_sha256:sha("compile_source/harness/import_inventory.json"),endpoint_plan_sha256:sha("compile_source/harness/endpoint_plan.json"),requirements_sha256:sha("requirements.json"),accepted_import_receipt_sha256:sha("accepted_imports.json"),source_review_sha256:c.source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_API_review_sha256:c.Root_source_API.sha256});
 json("compile_source/first_compile_contract.json",contract);
 derive("install_new_source.py",e=>e("exact current compile contract",oldPlan.compile_contract_sha256,sha("compile_source/first_compile_contract.json"),1));
 const lineage={...clone(c.donor),accepted_checks_replayed:0,subject_programs_executed:false};
 const projection=transform(J("owned_decoder/role_projection.json"));Object.assign(projection,{module:c.module,protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),decoder:desc("owned_decoder/decode_owned_original.js")});json("owned_decoder/role_projection.json",projection);
 const decoder=transform(J("owned_decoder/binding_contract.json"));Object.assign(decoder,{function_name:c.decoder_function,decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),protocol:c.protocol,scope:{module:c.module,source:c.source,endpoint_count:4,endpoints:c.endpoints,accepted_dependencies:13,prospective_target_closure:14,pending_FULL_dependencies:0},accepted_donor:{commit:c.donor.commit,source:donor["owned_decoder/decode_owned_original.js"].pin,source_operations_acceptance:c.donor.accepted_operations,accepted_checks_replayed:0},reviewed_immediate_template:lineage,current_role_projection:desc("owned_decoder/role_projection.json"),current_dependency_guard_sha256:sha("require_actual_dependencies.py"),branch:c.branch,workflow_path:c.workflow_path,package:c.package,runtime:"/workspace/scratch/41adaf5a294f/"+c.runtime,staging:c.staging});json("owned_decoder/binding_contract.json",decoder);
 const stdout=transform(J("stdout_export_contract.json"));Object.assign(stdout,{protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),source:{module:c.module,...c.source},endpoint_count:4,endpoints:c.endpoints,current_genuine_FULL_dependencies:13,source_stages:{target_compiler:1,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:4}});json("stdout_export_contract.json",stdout);
 const intake=transform(J("original_intake_contract.json"));Object.assign(intake,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),module:c.module,source:c.source,source_commit:c.source_commit,endpoint_count:4,endpoints:c.endpoints,protocol:c.protocol,fixed_role_projection:desc("owned_decoder/role_projection.json"),prior_subject_originals:"The distinct failed 13511-byte and 13868-byte source scopes remain permanently CLOSED. The immediate 13868-byte attempt has one original, one bounded observer, one decoder and zero archives. This current 13860-byte source has no activation, original, decoder, compiler or object yet.",prior_failed_scope:clone(c.failed_scope),closed_prior_scopes:clone(c.closed_prior_scopes),prior_failed_scope_closed:true});json("original_intake_contract.json",intake);
 const budget={schema:"p196.positive_isolation26.elaboration_repair2.first_attempt_budget.v1",status:"SOURCE_ONLY_UNMEASURED_REPAIRED_SOURCE_FIRST_ATTEMPT",source:c.source,retained_workload:{finite_trie_certificate_cases:494,domain:"Fin 26 x Fin 19",ordered_public_endpoints:4,finite_checker_executed:0,physical_checks_executed:0},first_compile_timeout_seconds:120,same_object_kernel_timeout_seconds:120,fresh_imported_axiom_timeout_seconds:60,scheduled_proof_stage_budget_seconds:300,compile_child_outer_timeout_seconds:180,official_child_outer_timeout_seconds:240,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,source_maxHeartbeats_unchanged:4000000,source_maxRecDepth_unchanged:10000,rationale:"Keep the accepted donor 120/120/60 limits for the genuine one-site eight-byte tactic-suffix repair. The closed old compile failed during elaboration; its measured duration is historical and does not certify the revised workload.",prior_target_failure_claimed:true,prior_failed_actual:clone(c.failed_scope),profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null};json("metadata/first_attempt_budget.json",budget);
 const plan=transform(J("plan.json"));
 Object.assign(plan,{package:c.package,branch:c.branch,workflow_path:c.workflow_path,module:c.module,source_sha256:c.source.sha256,source_git_blob:c.source.git_blob,source_bytes:c.source.bytes,compile_preparation_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:c.parent_source_files,parent_source_inventory_sha256:sha("history/parent_source_inventory.json"),checkout_payload_count:c.checkout.count,checkout_payload_bytes:c.checkout.bytes,checkout_maximum_payload_bytes:c.checkout.maximum,checkout_payload_tree:c.checkout.tree,source_api_review_commit:c.source_API_commit,source_api_review_sha256:c.source_API.sha256,source_preparation_review_sha256:c.source_API.sha256,source_Root_API_adoption_sha256:c.Root_source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_api_review_sha256:c.Root_source_API.sha256,source_API_roles_alias_one_exact_Root_record:false,source_API_unique_authority_count:2,required_review_status:c.operations_status,required_compile_status:c.compile_status,required_decoder_status:c.decoder_status,old_target_attempts:c.old_target_attempts,current_source_attempts:0,source_proof_status:"CURRENT_REPAIR_SOURCE_API_REVIEWED_UNCOMPILED",prospective_current_source_API_required_status:c.source_API_status,donor_operations:lineage,reviewed_immediate_template:lineage,accepted_source_object_pairs_unchanged:true,prior_target_execution_known:true,prior_failed_scope:clone(c.failed_scope),closed_prior_scopes:clone(c.closed_prior_scopes),current_source_API_schema:c.source_API_schema,current_Root_source_API_schema:c.Root_source_API_schema});
 const digestPaths={restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
 for(const[k,p]of Object.entries(digestPaths))plan[k]=sha(p);
 plan.compile_source_files=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json",c.name+".lean.txt"].map(p=>({path:p,...pin("compile_source/"+p)}));
 plan.owned_stdout_decoder={...desc("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function};
 plan.stdout_diagnostic={...plan.stdout_diagnostic,schema:c.protocol,source:"print_retained_diagnostics.py",sha256:sha("print_retained_diagnostics.py")};
 json("plan.json",plan);
 derive("run_first_compile.py",e=>{
  e("exact current plan",oldPlan?donor["plan.json"].pin.sha256:"",sha("plan.json"),1);
  e("current twenty-four-file parent custody","len(parent_inventory['files']) == 19","len(parent_inventory['files']) == "+c.parent_source_files,1);
  e("current source-directory description","Nineteen exact published repair source custody inputs","Twenty-four exact published repair source custody inputs",1);
 });
 s.lineage=lineage;s.digest_paths=digestPaths;s.source_program_evaluations=0;if(checkpoint)checkpoint(s);return s;
}
return derivePositiveRepair2Programs;