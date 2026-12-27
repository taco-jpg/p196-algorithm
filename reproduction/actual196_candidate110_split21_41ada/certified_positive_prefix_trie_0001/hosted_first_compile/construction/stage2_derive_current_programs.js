function constructPositiveIsolationPrograms(input,donor,resourceDonor,H,checkpoint){
 const state=JSON.parse(JSON.stringify(input)),f=state.files,o=state.objects,c=state.config,old=JSON.parse(donor["metadata/current_construction_config.json"].raw),base="p196-certified-positive-prefix-isolation-0001-first-compile";
 const clone=x=>JSON.parse(JSON.stringify(x)),J=p=>JSON.parse(donor[p].raw),pin=p=>f[p].pin,sha=p=>pin(p).sha256,desc=p=>({path:p,...pin(p)});
 const raw=(p,t)=>(f[p]={raw:t,pin:H.pinText(t)},f[p].pin);
 const json=(p,x)=>(o[p]=x,raw(p,JSON.stringify(x,null,2)+"\n"));
 const mappings=[
 [old.package,c.package],[old.source_prefix,c.source_prefix],[old.staging,c.staging],[old.runtime,c.runtime],
 [old.workflow_path,c.workflow_path],[old.branch,c.branch],[old.branch.replace("research/","research-"),c.branch.replace("research/","research-")],
 [old.decoder_function,c.decoder_function],[old.protocol,c.protocol],
 ["p196-generic-length-modulo-memory-0001-elaboration-repair1",base],
 [old.source_commit,c.source_commit],[old.source.sha256,c.source.sha256],[old.source.git_blob,c.source.git_blob],
 [old.operations_status,c.operations_status],[old.compile_status,c.compile_status],[old.decoder_status,c.decoder_status],
 [old.source_API_status,c.source_API_status],[old.name,c.name]];
 function transform(x){if(typeof x==="string"){for(const[a,b]of mappings)x=x.split(a).join(b);return x;}if(Array.isArray(x))return x.map(transform);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,transform(v)]));return x;}
 const records=[];state.derivations=records;
 function derive(path,extra,source=donor[path]){
  let text=source.raw,operations=[];
  function edit(label,from,to,count=null){
   const n=text.split(from).length-1;if(count!==null&&n!==count)throw Error(path+" "+label+" expected "+count+" got "+n);
   if(!n||from===to)return;
   const before=H.pinText(text),parts=text.split(from),offsets=[];let next=parts[0];
   for(let i=1;i<parts.length;i++){offsets.push(next.length);next+=to+parts[i];}
   let inv=next;for(let i=offsets.length-1;i>=0;i--)inv=inv.slice(0,offsets[i])+from+inv.slice(offsets[i]+to.length);
   if(inv!==text)throw Error("exact inverse "+path+" "+label);
   text=next;operations.push({label,from,to,count:n,result_offsets:offsets,before,after:H.pinText(text)});
  }
  for(const[a,b]of mappings)edit("current exact identity/path binding",a,b);
  if(extra)extra(edit,()=>text);
  raw(path,text);records.push({path,donor:source.pin,donor_commit:source.commit||c.donor.commit,result:pin(path),operations,operation_count:operations.length,substitutions:operations.reduce((n,x)=>n+x.count,0),exact_inverse:true,subject_executed:false});
  if(checkpoint)checkpoint(state);
 }
 derive("compile_source/harness/compile_new_module.py",e=>{
  e("current accepted-import receipt digest",J("plan.json").accepted_import_receipt_sha256,sha("accepted_imports.json"),1);
  e("current execution-input digest",J("plan.json").execution_inputs_sha256,sha("compile_source/harness/execution_inputs.json"),1);
  e("current default compile budget",'ap.add_argument("--seconds",type=int,default=60)','ap.add_argument("--seconds",type=int,default=120)',1);
 });
 derive("restore_inputs.py",e=>{
  e("current requirements including origin",J("plan.json").requirements_sha256,sha("requirements.json"),2);
  e("current checkout index digest",J("plan.json").checkout_payload_index_sha256,sha("checkout_payload_index.json"),1);
  e("current checkout tree",J("plan.json").checkout_payload_tree,c.checkout.tree,1);
  e("current checkout index bytes","CHECKOUT_INDEX_BYTES = "+donor["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,1);
  e("current checkout list count","len(index['entries']) == 19","len(index['entries']) == "+c.checkout.count,1);
  e("current checkout entry count","index['entry_count'] == 19","index['entry_count'] == "+c.checkout.count,1);
  e("current checkout exact byte total","index['total_payload_bytes'] == 1237667","index['total_payload_bytes'] == "+c.checkout.bytes,1);
  e("current distinct payload count","len(contents) == int('34')","len(contents) == int('"+c.distinct_payloads+"')",1);
 });
 derive("official/replay_owned_module.py",null,resourceDonor["official/replay_owned_module.py"]);
 derive("official/run_same_object.py",e=>{
  e("four endpoint names",JSON.stringify(old.short_endpoints).replaceAll(",",", "),JSON.stringify(c.short_endpoints).replaceAll(",",", "),2);
  e("four endpoint count","['endpoint_count'] == 5","['endpoint_count'] == 4",2);
  e("four endpoint description","five endpoints","four endpoints",1);
  e("four accepted endpoint description","five endpoint statements","four endpoint statements",1);
  e("current exact source bytes","SOURCE_BYTES = 6892","SOURCE_BYTES = "+c.source.bytes,1);
  e("accepted separate-bounds helper",J("plan.json").official_helper_sha256,sha("official/replay_owned_module.py"),1);
  e("compiler 120-second budget","cr['timeout_seconds'] == 60","cr['timeout_seconds'] == 120",1);
  const marker="             'Only the two ordered original proof stages')";
  e("check actual stage-specific receipt timeout",marker,marker+"\n        need(step['timeout_seconds'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}[kind],\n             'Exact original step-specific timeout')",1);
  e("retain exact step-specific timeout","'timeout_seconds': 60, 'address_space_limit_bytes'","'timeout_seconds': step['timeout_seconds'], 'address_space_limit_bytes'",1);
  e("exact separate official plan limits","plan['official_timeout_per_step'] == 60","plan['official_timeout_by_stage'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}",1);
  e("exact separate helper limits","rec['timeout_per_step'] == 60","rec['timeout_by_stage'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}",1);
  e("four actual invocation endpoint audits","fresh_endpoint_audits=5","fresh_endpoint_audits=4",1);
  e("four reported endpoint audits","'fresh_endpoint_audits': 5","'fresh_endpoint_audits': 4",1);
 });
 derive("print_retained_diagnostics.py");
 derive("owned_decoder/decode_owned_original.js");
 derive("workflow.yml.draft",e=>{e("new first-compile description",c.name+" repair1 compile and same-object verification",c.name+" first compile and same-object verification",1);});
 derive("require_actual_dependencies.py",(e,get)=>{
  e("current target bytes","== 6892","== "+c.source.bytes,2);
  e("actual independent source subject selector","source_review['source_commit']","source_review['subject_commit']",1);
  const start="    root_review_raw = (package / 'reference/current_Root_source_API_review.json').read_bytes()";
  const end="         'One genuine current Root repair source/API record supplies both roles; prior failed scope closed')";
  const a=get().indexOf(start),b=get().indexOf(end,a);if(a<0||b<0)throw Error("source API block boundaries");
  const after=[
   start,
   "    need(contracts['source_API_roles_alias_one_exact_Root_record'] is False and",
   "         binding['source_API_roles_alias_one_exact_Root_record'] is False and",
   "         plan['source_API_roles_alias_one_exact_Root_record'] is False and",
   "         plan['source_API_unique_authority_count'] == 2 and",
   "         plan['source_api_review_commit'] == '"+c.source_API_commit+"' and",
   "         plan['Root_source_API_commit'] == '"+c.Root_source_API_commit+"' and",
   "         root_review_raw != source_review_raw and",
   "         source_review['schema'] == '"+c.source_API_selectors.schema+"' and",
   "         root_review['schema'] == '"+c.Root_source_API_selectors.schema+"' and",
   "         source_review['status'] == root_review['status'] == '"+c.source_API_status+"' and",
   "         root_review['source_commit'] == source_review['subject_commit'] == plan['compile_preparation_commit'] and",
   "         root_review['source'] == source_review['source'] ==",
   "         {'sha256': plan['source_sha256'], 'git_blob': plan['source_git_blob'], 'bytes': plan['source_bytes']} and",
   "         root_review['module'] == source_review['module'] == MODULE and",
   "         root_review['accepted_imports'] == source_review['accepted_imports'] == 13 and",
   "         root_review['total_closure'] == source_review['total_closure'] == 14 and",
   "         root_review['endpoint_count'] == source_review['endpoint_count'] == 4 and",
   "         root_review['endpoints'] == source_review['ordered_endpoints'] == plan['endpoints'] and",
   "         root_review['source_declarations'] == source_review['actual_declaration_count'] == 21 and",
   "         root_review['source_definitions'] == source_review['definition_count'] == 8 and",
   "         root_review['independent_review']['commit'] == plan['source_api_review_commit'] and",
   "         root_review['independent_review']['sha256'] == plan['source_api_review_sha256'] and",
   "         root_review['independent_review']['git_blob'] == source_review_identity['git_blob'] and",
   "         root_review['independent_review']['bytes'] == source_review_identity['bytes'] and",
   "         root_review['source_status'] == source_review['source_status'] == 'SOURCE_API_REVIEWED_UNCOMPILED' and",
   "         root_review['actual_compile'] is None and source_review['actual_compile'] is None and",
   "         root_review['actual_object'] is None and source_review['actual_object'] is None and",
   "         root_review['full_kernel_acceptance'] is False and source_review['full_kernel_acceptance'] is False and",
   "         root_review['execution_authorized'] is False and source_review['activation_authorized'] is False and",
   "         root_review['P196'] == source_review['P196'] == 'UNRESOLVED',",
   "         'Two genuine current whole-source records; unchanged uncompiled target; no invented prior failure')"
  ].join("\n");
  e("bind independent whole API and genuine Root adoption",get().slice(a,b+end.length),after,1);
  e("current distinct immutable payloads","len(contents) == 34","len(contents) == "+c.distinct_payloads,1);
  e("current git payload count","len(git_rows) == 19","len(git_rows) == "+c.checkout.count,1);
  e("current checkout entry count","len(index['entries']) == 19","len(index['entries']) == "+c.checkout.count,1);
  e("current transport payload count","transport['checkout']['unique_payloads'] == 19","transport['checkout']['unique_payloads'] == "+c.checkout.count,1);
 });
 const contract=transform(J("compile_source/first_compile_contract.json"));
 Object.assign(contract,{source_bytes:c.source.bytes,source_boundary_commit:c.source_commit,source_review_status:c.source_API_status,accepted_dependencies:13,target_closure:14,protected_paths:35,prospective_compile_protection_entries:36,prospective_official_protection_entries:58,endpoint_count:4,endpoints:c.endpoints,planned_fresh_endpoint_count:4,target_axiom_print_commands:4,harness_sha256:sha("compile_source/harness/compile_new_module.py"),execution_inputs_sha256:sha("compile_source/harness/execution_inputs.json"),inventory_sha256:sha("compile_source/harness/import_inventory.json"),endpoint_plan_sha256:sha("compile_source/harness/endpoint_plan.json"),requirements_sha256:sha("requirements.json"),accepted_import_receipt_sha256:sha("accepted_imports.json"),source_review_sha256:c.source_API.sha256,Root_source_API_review_sha256:c.Root_source_API.sha256,source_API_roles_alias_one_exact_Root_record:false,first_timeout_seconds:120,official_timeout_by_stage:{official_kernel_replay:120,imported_axiom_audit:60}});
 delete contract.official_timeout_per_step;json("compile_source/first_compile_contract.json",contract);
 derive("install_new_source.py",e=>e("current compile contract",J("plan.json").compile_contract_sha256,sha("compile_source/first_compile_contract.json"),1));
 const lineage={...clone(c.donor),accepted_checks_replayed:0,subject_programs_executed:false};
 const projection=transform(J("owned_decoder/role_projection.json"));Object.assign(projection,{module:c.module,protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),decoder:desc("owned_decoder/decode_owned_original.js")});json("owned_decoder/role_projection.json",projection);
 const decoder=transform(J("owned_decoder/binding_contract.json"));Object.assign(decoder,{function_name:c.decoder_function,decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),protocol:c.protocol,scope:{module:c.module,source:c.source,endpoint_count:4,endpoints:c.endpoints,accepted_dependencies:13,prospective_target_closure:14,pending_FULL_dependencies:0},accepted_donor:{commit:c.donor.commit,source:donor["owned_decoder/decode_owned_original.js"].pin,source_operations_acceptance:c.donor.accepted_operations,accepted_checks_replayed:0},reviewed_immediate_template:lineage,current_role_projection:desc("owned_decoder/role_projection.json"),current_dependency_guard_sha256:sha("require_actual_dependencies.py"),branch:c.branch,workflow_path:c.workflow_path,package:c.package,runtime:"/workspace/scratch/41adaf5a294f/"+c.runtime,staging:c.staging});json("owned_decoder/binding_contract.json",decoder);
 const stdout=transform(J("stdout_export_contract.json"));Object.assign(stdout,{protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),source:{module:c.module,...c.source},endpoint_count:4,endpoints:c.endpoints,current_genuine_FULL_dependencies:13,source_stages:{target_compiler:1,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:4}});json("stdout_export_contract.json",stdout);
 const intake=transform(J("original_intake_contract.json"));Object.assign(intake,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),module:c.module,source:c.source,source_commit:c.source_commit,endpoint_count:4,endpoints:c.endpoints,protocol:c.protocol,fixed_role_projection:desc("owned_decoder/role_projection.json"),prior_subject_originals:"No current target compilation or original-log acquisition is known. All donor or other subject scopes remain permanently separate; this preparation opens none."});delete intake.prior_failed_scope_closed;json("original_intake_contract.json",intake);
 const budget={schema:"p196.positive_isolation26.first_attempt_budget.v1",status:"SOURCE_ONLY_UNMEASURED_BOUNDED_FIRST_ATTEMPT",source:c.source,retained_workload:{finite_trie_certificate_cases:494,domain:"Fin 26 x Fin 19",ordered_public_endpoints:4,finite_checker_executed:0,physical_checks_executed:0},first_compile_timeout_seconds:120,same_object_kernel_timeout_seconds:120,fresh_imported_axiom_timeout_seconds:60,scheduled_proof_stage_budget_seconds:300,compile_child_outer_timeout_seconds:180,official_child_outer_timeout_seconds:240,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,source_maxHeartbeats_unchanged:4000000,source_maxRecDepth_unchanged:10000,rationale:"Exact 13511-byte Core-only generic source, including its new Fin26 x Fin19 trie certificate. Root and independent whole-source APIs propose 120/120/60 as an unmeasured bounded first attempt. The accepted separate-stage helper preserves 120 seconds for the same-object kernel and 60 seconds for the fresh four-endpoint audit.",prior_target_failure_claimed:false,profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null};json("metadata/first_attempt_budget.json",budget);
 const plan=transform(J("plan.json"));
 Object.assign(plan,{package:c.package,branch:c.branch,workflow_path:c.workflow_path,module:c.module,endpoint_count:4,endpoints:c.endpoints,source_sha256:c.source.sha256,source_git_blob:c.source.git_blob,source_bytes:c.source.bytes,compile_preparation_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:3,parent_source_inventory_sha256:sha("history/parent_source_inventory.json"),accepted_dependencies:13,required_dependencies:13,pending_full_dependencies:0,target_closure:14,physical_import_paths:26,protected_paths:35,distinct_payloads:c.distinct_payloads,prospective_compile_protection_entries:36,prospective_official_protection_entries:58,checkout_payload_count:c.checkout.count,checkout_payload_bytes:c.checkout.bytes,checkout_maximum_payload_bytes:c.checkout.maximum,checkout_payload_tree:c.checkout.tree,source_api_review_commit:c.source_API_commit,source_api_review_sha256:c.source_API.sha256,source_preparation_review_sha256:c.source_API.sha256,source_Root_API_adoption_sha256:c.Root_source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_api_review_sha256:c.Root_source_API.sha256,source_API_roles_alias_one_exact_Root_record:false,source_API_unique_authority_count:2,required_review_status:c.operations_status,required_compile_status:c.compile_status,required_decoder_status:c.decoder_status,planned_fresh_endpoint_count:4,target_axiom_print_commands:4,old_target_attempts:0,current_source_attempts:0,source_proof_status:"SOURCE_API_REVIEWED_UNCOMPILED",prospective_current_source_API_required_status:c.source_API_status,mathematical_pending_imports:[],donor_operations:lineage,reviewed_immediate_template:lineage,accepted_source_object_pairs_unchanged:true,first_timeout_seconds:120,official_timeout_by_stage:{official_kernel_replay:120,imported_axiom_audit:60},scheduled_proof_stage_budget_seconds:300,compile_child_outer_timeout_seconds:180,official_child_outer_timeout_seconds:240,prior_target_execution_known:false});
 delete plan.prior_failed_scope;delete plan.official_timeout_per_step;
 plan.compiler_command=plan.compiler_command.map((v,i,a)=>a[i-1]==="--seconds"?"120":v);
 const digestPaths={restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
 for(const[k,p]of Object.entries(digestPaths))plan[k]=sha(p);
 plan.compile_source_files=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json",c.name+".lean.txt"].map(p=>({path:p,...pin("compile_source/"+p)}));
 plan.owned_stdout_decoder={...desc("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function};
 plan.stdout_diagnostic={...plan.stdout_diagnostic,schema:c.protocol,source:"print_retained_diagnostics.py",sha256:sha("print_retained_diagnostics.py")};
 plan.fresh_imported_audit_query="import "+c.module+"\n"+c.endpoints.map(ep=>"#print axioms "+ep).join("\n")+"\n";
 json("plan.json",plan);
 derive("run_first_compile.py",(e,get)=>{
  e("current exact plan",/PLAN_SHA = '([^']+)'/.exec(donor["run_first_compile.py"].raw)[1],sha("plan.json"),1);
  e("current source API pin",old.source_API.record.sha256,c.source_API.sha256,1);
  e("current source byte guards","== 6892","== "+c.source.bytes,2);
  e("current source snapshots",", 6892)",", "+c.source.bytes+")",3);
  e("three parent source files","len(parent_inventory['files']) == 21","len(parent_inventory['files']) == 3",1);
  e("exact source-directory description","Twenty-one exact published current mathematical-source custody inputs","Three exact published prerequisite-repair source custody inputs",1);
  const transformedEndpoints=old.endpoints.map(x=>x.replaceAll(old.name,c.name));
  e("four exact ordered endpoints",JSON.stringify(transformedEndpoints),JSON.stringify(c.endpoints),1);
  e("four endpoint guards","['endpoint_count'] == 5","['endpoint_count'] == 4",2);
  e("four fresh actual audit count","['fresh_endpoint_audits'] == 5","['fresh_endpoint_audits'] == 4",1);
  e("four final receipt audit count","'fresh_endpoint_audits': 5","'fresh_endpoint_audits': 4",1);
  e("four source axiom prints","'target_axiom_print_commands': 5","'target_axiom_print_commands': 4",1);
  e("four endpoint description","five-endpoint audit","four-endpoint audit",1);
  e("four exact endpoint description","five exact endpoints","four exact endpoints",1);
  e("compile exact timeout","cr['timeout_seconds'] == 60","cr['timeout_seconds'] == 120",1);
  e("explicit separate plan stage budgets","plan['first_timeout_seconds'] == 60 and plan['official_timeout_per_step'] == 60","plan['first_timeout_seconds'] == 120 and\n         plan['official_timeout_by_stage'] == {'official_kernel_replay': 120, 'imported_axiom_audit': 60}",1);
  e("compiler-helper exact argument","'--seconds', '60'","'--seconds', '120'",1);
  e("official child outer timeout","STATE / 'official_wrapper.log', 180, sanitized_environment()","STATE / 'official_wrapper.log', 240, sanitized_environment()",1);
 });
 state.lineage=lineage;state.digest_paths=digestPaths;state.source_program_evaluations=0;
 if(checkpoint)checkpoint(state);return state;
}
return constructPositiveIsolationPrograms;