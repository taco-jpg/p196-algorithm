function deriveUniformResidueParityPrograms(input,donor,H,checkpoint){
 const s=JSON.parse(JSON.stringify(input)),f=s.files,o=s.objects,c=s.config,old=JSON.parse(donor["metadata/current_construction_config.json"].raw),oldPlan=JSON.parse(donor["plan.json"].raw),J=p=>JSON.parse(donor[p].raw),clone=x=>JSON.parse(JSON.stringify(x));
 const raw=(p,t)=>(f[p]={raw:t,pin:H.pinText(t)},f[p].pin),json=(p,x)=>(o[p]=x,raw(p,JSON.stringify(x,null,2)+"\n")),pin=p=>f[p].pin,sha=p=>pin(p).sha256,desc=p=>({path:p,...pin(p)});
 const mappings=[
 [old.package,c.package],[old.source_prefix,c.source_prefix],[old.staging,c.staging],[old.runtime,c.runtime],
 [old.workflow_path,c.workflow_path],[old.branch,c.branch],[old.branch.replace("research/","research-"),c.branch.replace("research/","research-")],
 [old.decoder_function,c.decoder_function],[old.protocol,c.protocol],
 ["p196-certified-positive-prefix-isolation-0001-first-compile",c.base_schema],[old.name,c.name],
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
   for(const[a,b]of mappings)edit("current Uniform source scope and exact identity",a,b);
   const all=text.split("13511").length-1,bounded=(text.match(/\b13511\b/g)||[]).length;
   if(all!==bounded)throw Error("Ambiguous source-byte literal "+path);
   if(bounded)edit("exact current source byte count","13511",String(c.source.bytes),bounded);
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
 derive("official/run_same_object.py",e=>{
  e("one ordered endpoint descriptor","endpoint['endpoint_count'] == 4","endpoint['endpoint_count'] == 1",1);
  e("one reviewed endpoint","review['endpoint_count'] == 4","review['endpoint_count'] == 1",1);
  const oldShort=JSON.stringify(old.endpoints.map(x=>x.split(".").pop())).replaceAll(",",", ");
  e("one exact short endpoint list",oldShort,JSON.stringify(c.short_endpoints),2);
  e("one invocation endpoint counter","fresh_endpoint_audits=4","fresh_endpoint_audits=1",1);
  e("one report endpoint counter","'fresh_endpoint_audits': 4","'fresh_endpoint_audits': 1",1);
  e("current endpoint description","audit four endpoints","audit one endpoint",1);
 });
 derive("print_retained_diagnostics.py");
 derive("owned_decoder/decode_owned_original.js");
 derive("workflow.yml.draft");
 derive("require_actual_dependencies.py",(e,get)=>{
  const start="    root_review_raw = (package / 'reference/current_Root_source_API_review.json').read_bytes()";
  const end="         'Two genuine current whole-source records; unchanged uncompiled target; no invented prior failure')";
  const a=get().indexOf(start),b=get().indexOf(end,a);if(a<0||b<0)throw Error("Exact donor source/API block missing");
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
   "         source_review['subject_commit'] == source_review['source']['commit'] == plan['compile_preparation_commit'] and",
   "         root_review['Root_literal_review']['commit'] == plan['compile_preparation_commit'] and",
   "         root_review['source'] ==",
   "         {'sha256': plan['source_sha256'], 'git_blob': plan['source_git_blob'], 'bytes': plan['source_bytes']} and",
   "         all(source_review['source'][key] == root_review['source'][key] for key in ('sha256', 'git_blob', 'bytes')) and",
   "         root_review['module'] == source_review['module'] == MODULE and",
   "         root_review['accepted_imports'] == source_review['accepted_imports'] == 13 and",
   "         root_review['target_closure'] == source_review['total_closure'] == 14 and",
   "         root_review['endpoint_count'] == len(source_review['ordered_audit_endpoints']) == 1 and",
   "         root_review['ordered_audit_endpoints'] == source_review['ordered_audit_endpoints'] == plan['endpoints'] and",
   "         root_review['source_imports'] == source_review['source_imports'] == ['P196.FoldedDFAMonitor.FinitePrefixCertificate.Core'] and",
   "         root_review['public_declarations'] == source_review['public_declarations'] and",
   "         len(source_review['public_declarations']) == 5 and",
   "         source_review['adopted_literal_shape']['public_definitions'] == 4 and",
   "         source_review['adopted_literal_shape']['public_theorems'] == 1 and",
   "         root_review['independent_review']['commit'] == plan['source_api_review_commit'] and",
   "         root_review['independent_review']['record']['sha256'] == plan['source_api_review_sha256'] and",
   "         root_review['independent_review']['record']['git_blob'] == source_review_identity['git_blob'] and",
   "         root_review['independent_review']['record']['bytes'] == source_review_identity['bytes'] and",
   "         root_review['source_status'] == source_review['proof_status'] == 'UNCOMPILED' and",
   "         root_review['source_code_changed'] is False and source_review['source_code_changed'] is False and",
   "         root_review['novel_mathematical_claim'] is False and source_review['novel_mathematical_claim'] is False and",
   "         root_review['actual_axioms'] is None and source_review['actual_axioms'] is None and",
   "         source_review['actual_source_commit'] is source_review['actual_run_id'] is source_review['actual_job_id'] is None and",
   "         root_review['target_compiler_calls'] == root_review['kernel_calls'] == root_review['finite_check_calls'] == 0 and",
   "         source_review['compiler_or_kernel_acceptance'] is False and",
   "         root_review['full_kernel_acceptance'] is False and source_review['full_kernel_acceptance'] is False and",
   "         root_review['first_compile_permitted_after_separate_operations_review'] is True and",
   "         source_review['activation_authorized'] is False and",
   "         root_review['Root_current_checks'] == 24 and root_review['failures'] == 0 and",
   "         source_review['current_static_checks']['passed'] == 38 and source_review['current_static_checks']['failed'] == 0 and",
   "         root_review['P196'] == source_review['P196'] == 'UNRESOLVED',",
   "         'Exact current Uniform source/API records; one finite parity endpoint and no target acceptance')"
  ].join("\n");
  e("genuine Uniform schemas and exact unchanged source predicates",get().slice(a,b+end.length),block,1);
 });
 const contract=transform(J("compile_source/first_compile_contract.json"));
 Object.assign(contract,{endpoint_count:c.endpoint_count,endpoints:c.endpoints,planned_fresh_endpoint_count:c.endpoint_count,target_axiom_print_commands:c.endpoint_count,source_bytes:c.source.bytes,source_boundary_commit:c.source_commit,source_review_status:c.source_API_status,harness_sha256:sha("compile_source/harness/compile_new_module.py"),execution_inputs_sha256:sha("compile_source/harness/execution_inputs.json"),inventory_sha256:sha("compile_source/harness/import_inventory.json"),endpoint_plan_sha256:sha("compile_source/harness/endpoint_plan.json"),requirements_sha256:sha("requirements.json"),accepted_import_receipt_sha256:sha("accepted_imports.json"),source_review_sha256:c.source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_API_review_sha256:c.Root_source_API.sha256});
 json("compile_source/first_compile_contract.json",contract);
 derive("install_new_source.py",e=>e("exact current compile contract",oldPlan.compile_contract_sha256,sha("compile_source/first_compile_contract.json"),1));
 const lineage={...clone(c.donor),accepted_checks_replayed:0,subject_programs_executed:false};
 const projection=transform(J("owned_decoder/role_projection.json"));Object.assign(projection,{module:c.module,protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),decoder:desc("owned_decoder/decode_owned_original.js")});json("owned_decoder/role_projection.json",projection);
 const decoder=transform(J("owned_decoder/binding_contract.json"));Object.assign(decoder,{function_name:c.decoder_function,decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),protocol:c.protocol,scope:{module:c.module,source:c.source,endpoint_count:c.endpoint_count,endpoints:c.endpoints,accepted_dependencies:13,prospective_target_closure:14,pending_FULL_dependencies:0},accepted_donor:{commit:c.donor.commit,source:donor["owned_decoder/decode_owned_original.js"].pin,source_operations_acceptance:c.donor.accepted_operations,accepted_checks_replayed:0},reviewed_immediate_template:lineage,current_role_projection:desc("owned_decoder/role_projection.json"),current_dependency_guard_sha256:sha("require_actual_dependencies.py"),branch:c.branch,workflow_path:c.workflow_path,package:c.package,runtime:"/workspace/scratch/41adaf5a294f/"+c.runtime,staging:c.staging});json("owned_decoder/binding_contract.json",decoder);
 const stdout=transform(J("stdout_export_contract.json"));Object.assign(stdout,{protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),source:{module:c.module,...c.source},endpoint_count:c.endpoint_count,endpoints:c.endpoints,current_genuine_FULL_dependencies:13,source_stages:{target_compiler:1,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:c.endpoint_count}});json("stdout_export_contract.json",stdout);
 const intake=transform(J("original_intake_contract.json"));Object.assign(intake,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),module:c.module,source:c.source,source_commit:c.source_commit,endpoint_count:c.endpoint_count,endpoints:c.endpoints,protocol:c.protocol,fixed_role_projection:desc("owned_decoder/role_projection.json"),prior_subject_originals:"This unchanged Uniform source has no target activation, original, decoder, compiler or object yet. Other targets and their closed prior scopes are not reopened by this first-compile packet."});json("original_intake_contract.json",intake);
 const budget={schema:"p196.uniform_residue_parity.first_attempt_budget.v1",status:"SOURCE_ONLY_UNMEASURED_FIRST_TARGET_ATTEMPT",source:c.source,retained_workload:{public_literal_definitions:4,coordinate_literal_count:994,transition_literal_rows:994,transition_row_width:19,unit_mask_literal_count:9,ordered_public_endpoints:1,endpoint:"Two fixed list-length parity inequalities; table correctness is not asserted.",finite_checker_executed:0,physical_checks_executed:0},first_compile_timeout_seconds:120,same_object_kernel_timeout_seconds:120,fresh_imported_axiom_timeout_seconds:60,scheduled_proof_stage_budget_seconds:300,compile_child_outer_timeout_seconds:180,official_child_outer_timeout_seconds:240,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,rationale:"Root-selected120/120/60 limits retained from accepted Core-only operations. The existing literal declarations and sole endpoint have no measured target runtime in this packet.",prior_target_failure_claimed:false,profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null};json("metadata/first_attempt_budget.json",budget);
 const plan=transform(J("plan.json"));
 Object.assign(plan,{endpoint_count:c.endpoint_count,endpoints:c.endpoints,planned_fresh_endpoint_count:c.endpoint_count,target_axiom_print_commands:c.endpoint_count,fresh_imported_audit_query:"import "+c.module+"\n"+c.endpoints.map(ep=>"#print axioms "+ep).join("\n")+"\n",package:c.package,branch:c.branch,workflow_path:c.workflow_path,module:c.module,source_sha256:c.source.sha256,source_git_blob:c.source.git_blob,source_bytes:c.source.bytes,compile_preparation_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:c.parent_source_files,parent_source_inventory_sha256:sha("history/parent_source_inventory.json"),checkout_payload_count:c.checkout.count,checkout_payload_bytes:c.checkout.bytes,checkout_maximum_payload_bytes:c.checkout.maximum,checkout_payload_tree:c.checkout.tree,source_api_review_commit:c.source_API_commit,source_api_review_sha256:c.source_API.sha256,source_preparation_review_sha256:c.source_API.sha256,source_Root_API_adoption_sha256:c.Root_source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_api_review_sha256:c.Root_source_API.sha256,source_API_roles_alias_one_exact_Root_record:false,source_API_unique_authority_count:2,required_review_status:c.operations_status,required_compile_status:c.compile_status,required_decoder_status:c.decoder_status,old_target_attempts:0,current_source_attempts:0,source_proof_status:"EXISTING_SOURCE_API_REVIEWED_UNCOMPILED",prospective_current_source_API_required_status:c.source_API_status,donor_operations:lineage,reviewed_immediate_template:lineage,accepted_source_object_pairs_unchanged:true,prior_target_execution_known:false,current_source_API_schema:c.source_API_schema,current_Root_source_API_schema:c.Root_source_API_schema});
 const digestPaths={restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
 for(const[k,p]of Object.entries(digestPaths))plan[k]=sha(p);
 plan.compile_source_files=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json",c.name+".lean.txt"].map(p=>({path:p,...pin("compile_source/"+p)}));
 plan.owned_stdout_decoder={...desc("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function};
 plan.stdout_diagnostic={...plan.stdout_diagnostic,schema:c.protocol,source:"print_retained_diagnostics.py",sha256:sha("print_retained_diagnostics.py")};
 json("plan.json",plan);
 derive("run_first_compile.py",e=>{
  e("exact current plan",oldPlan?donor["plan.json"].pin.sha256:"",sha("plan.json"),1);
  e("current four-file parent custody","len(parent_inventory['files']) == 3","len(parent_inventory['files']) == "+c.parent_source_files,1);
  e("current source-directory description","Three exact published prerequisite-repair source custody inputs","Four exact published existing-source custody inputs",1);
  e("one independent endpoint","review['endpoint_count'] == 4","review['endpoint_count'] == 1",1);
  e("one planned endpoint","plan['endpoint_count'] == 4","plan['endpoint_count'] == 1",1);
  e("one actual endpoint","official['fresh_endpoint_audits'] == 4","official['fresh_endpoint_audits'] == 1",1);
  e("one report endpoint","'fresh_endpoint_audits': 4","'fresh_endpoint_audits': 1",1);
  e("one source axiom command","'target_axiom_print_commands': 4","'target_axiom_print_commands': 1",1);
  e("exact current qualified endpoint list",JSON.stringify(old.endpoints.map(x=>x.replace(old.name,c.name))),JSON.stringify(c.endpoints),1);
  e("one endpoint description","four exact endpoints","one exact endpoint",1);
 });
 s.lineage=lineage;s.digest_paths=digestPaths;s.source_program_evaluations=0;if(checkpoint)checkpoint(s);return s;
}
return deriveUniformResidueParityPrograms;