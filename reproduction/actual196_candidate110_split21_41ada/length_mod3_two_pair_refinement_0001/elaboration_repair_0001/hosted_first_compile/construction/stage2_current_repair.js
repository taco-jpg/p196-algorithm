function constructGenericLengthPrograms(input,donor,H){
 const state=JSON.parse(JSON.stringify(input)),files=state.files,objects=state.objects,c=state.config,old=JSON.parse(donor["metadata/current_construction_config.json"].raw);
 const base="p196-generic-length-modulo-memory-0001-elaboration-repair1",clone=x=>JSON.parse(JSON.stringify(x)),J=path=>JSON.parse(donor[path].raw);
 function raw(path,text){files[path]={raw:text,pin:H.pinText(text)};return files[path].pin;}
 function json(path,value){objects[path]=value;return raw(path,JSON.stringify(value,null,2)+"\n");}
 const pin=path=>files[path].pin,desc=path=>({path,...pin(path)}),sha=path=>pin(path).sha256;
 const map=[
 [old.package,c.package],[old.source_prefix,c.source_prefix],[old.staging,c.staging],[old.runtime,c.runtime],[old.workflow_path,c.workflow_path],[old.branch,c.branch],[old.branch.replace("research/","research-"),c.branch.replace("research/","research-")],
 [old.decoder_function,c.decoder_function],[old.protocol,c.protocol],
 ["p196-generic-length-modulo-memory-0001-first-compile",base],
 [old.source_commit,c.source_commit],[old.source_API_commit,c.source_API_commit],[old.Root_source_API_commit,c.Root_source_API_commit],
 [old.source.sha256,c.source.sha256],[old.source.git_blob,c.source.git_blob],[old.source_API.record.sha256,c.source_API.sha256],[old.Root_source_API.record.sha256,c.Root_source_API.sha256],
 [old.operations_status,c.operations_status],[old.compile_status,c.compile_status],[old.decoder_status,c.decoder_status],[old.source_API_status,c.source_API_status],
 [old.name,c.name]];
 function transform(value){if(typeof value==="string"){for(const[a,b]of map)value=value.split(a).join(b);return value;}if(Array.isArray(value))return value.map(transform);if(value&&typeof value==="object")return Object.fromEntries(Object.entries(value).map(([k,v])=>[k,transform(v)]));return value;}
 const records=[];
 function derive(path,extra){
  let text=donor[path].raw,operations=[];
  function edit(label,from,to,count=null){
   const n=text.split(from).length-1;if(count!==null&&n!==count)throw Error(path+" "+label+" expected "+count+" got "+n);
   if(!n||from===to)return;const before=H.pinText(text),parts=text.split(from),offsets=[];let next=parts[0];
   for(let i=1;i<parts.length;i++){offsets.push(next.length);next+=to+parts[i];}
   let inverse=next;for(let i=offsets.length-1;i>=0;i--)inverse=inverse.slice(0,offsets[i])+from+inverse.slice(offsets[i]+to.length);
   if(inverse!==text)throw Error("mechanical inverse "+path+" "+label);
   text=next;operations.push({label,from,to,count:n,result_offsets:offsets,before,after:H.pinText(text)});
  }
  for(const[a,b]of map)edit("current binding literal",a,b);
  if(extra)extra(edit,()=>text);
  raw(path,text);records.push({path,donor:donor[path].pin,result:pin(path),operations,operation_count:operations.length,substitutions:operations.reduce((n,x)=>n+x.count,0),exact_inverse:true,subject_executed:false});
 }
 derive("compile_source/harness/compile_new_module.py",edit=>{
  edit("current accepted-import receipt digest",J("plan.json").accepted_import_receipt_sha256,sha("accepted_imports.json"),1);
  edit("current execution-input digest",J("plan.json").execution_inputs_sha256,sha("compile_source/harness/execution_inputs.json"),1);
 });
 derive("restore_inputs.py",edit=>{
  edit("current requirements including origin",J("plan.json").requirements_sha256,sha("requirements.json"),2);
  edit("current checkout index digest",J("plan.json").checkout_payload_index_sha256,sha("checkout_payload_index.json"),1);
  edit("current checkout tree",J("plan.json").checkout_payload_tree,c.checkout.tree,1);
  edit("current checkout index size","CHECKOUT_INDEX_BYTES = "+donor["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,1);
  edit("current checkout byte sum","index['total_payload_bytes'] == 1236002","index['total_payload_bytes'] == "+c.checkout.bytes,1);
 });
 derive("official/replay_owned_module.py");
 derive("official/run_same_object.py",edit=>{edit("current source UTF8 size","SOURCE_BYTES = 6869","SOURCE_BYTES = 6892",1);});
 derive("print_retained_diagnostics.py");
 derive("owned_decoder/decode_owned_original.js");
 derive("workflow.yml.draft",edit=>{edit("current initial-stage description",c.name+" first compile and same-object verification",c.name+" repair1 compile and same-object verification",1);});
 derive("require_actual_dependencies.py",(edit,get)=>{
  edit("current source byte size","== 6869","== 6892",2);
  edit("actual Root subject selector","source_review['reviewed_source_commit']","source_review['source_commit']",1);
  const begin="    root_review_raw = (package / 'reference/current_Root_source_API_review.json').read_bytes()";
  const marker="         'One genuine Root source/API record supplies both exact evidence roles; target uncompiled')";
  const a=get().indexOf(begin), b=get().indexOf(marker,a);
  if(a<0||b<0)throw Error("exact current Root API block boundary");
  const before=get().slice(a,b+marker.length);
  const after=[
   "    root_review_raw = (package / 'reference/current_Root_source_API_review.json').read_bytes()",
   "    need(contracts['source_API_roles_alias_one_exact_Root_record'] is True and",
   "         binding['source_API_roles_alias_one_exact_Root_record'] is True and",
   "         plan['source_API_roles_alias_one_exact_Root_record'] is True and",
   "         plan['source_api_review_commit'] == plan['Root_source_API_commit'] ==",
   "         '"+c.Root_source_API_commit+"' and",
   "         root_review_raw == source_review_raw and root_review == source_review and",
   "         root_review['schema'] == 'p196.root.generic_length.transitivity_repair1.source_API.v1' and",
   "         root_review['status'] == '"+c.source_API_status+"' and",
   "         root_review['source_commit'] == plan['compile_preparation_commit'] and",
   "         root_review['source']['sha256'] == plan['source_sha256'] and",
   "         root_review['source']['git_blob'] == plan['source_git_blob'] and",
   "         root_review['source']['bytes'] == plan['source_bytes'] and",
   "         root_review['module'] == MODULE and",
   "         root_review['accepted_imports'] == 13 and root_review['total_target_closure'] == 14 and",
   "         root_review['endpoint_count'] == 5 and root_review['endpoints'] == plan['endpoints'] and",
   "         root_review['all_15_declaration_headers_unchanged'] is True and",
   "         root_review['all_4_definitions_unchanged'] is True and",
   "         root_review['other_14_declaration_bodies_unchanged'] is True and",
   "         root_review['all_5_endpoint_statements_unchanged'] is True and",
   "         root_review['imports_unchanged'] is True and root_review['resource_options_unchanged'] is True and",
   "         root_review['no_new_axiom'] is True and root_review['no_weakened_premise'] is True and",
   "         root_review['source_status'] == 'UNCOMPILED' and root_review['actual_compile'] is None and",
   "         root_review['actual_object'] is None and root_review['full_kernel_acceptance'] is False and",
   "         type(root_review['prior_original_requests']) is int and root_review['prior_original_requests'] == 1 and",
   "         type(root_review['prior_decoder_invocations']) is int and root_review['prior_decoder_invocations'] == 1 and",
   "         type(root_review['prior_archive_requests']) is int and root_review['prior_archive_requests'] == 0 and",
   "         root_review['original_and_decoder_permanently_closed'] is True and",
   "         root_review['compiler_calls_by_reviewer'] == 0 and root_review['old_validator_replays'] == 0 and",
   "         root_review['P196'] == 'UNRESOLVED',",
   "         'One genuine current Root repair source/API record supplies both roles; prior failed scope closed')"
  ].join("\n");
  edit("consume exact current Root API schema and honest dual aliases",before,after,1);
 });
 const contract=transform(J("compile_source/first_compile_contract.json"));
 Object.assign(contract,{source_bytes:c.source.bytes,source_boundary_commit:c.source_commit,source_review_status:c.source_API_status,accepted_dependencies:13,target_closure:14,protected_paths:35,prospective_compile_protection_entries:36,prospective_official_protection_entries:58,endpoint_count:5,endpoints:c.endpoints,planned_fresh_endpoint_count:5,target_axiom_print_commands:5,harness_sha256:sha("compile_source/harness/compile_new_module.py"),execution_inputs_sha256:sha("compile_source/harness/execution_inputs.json"),inventory_sha256:sha("compile_source/harness/import_inventory.json"),endpoint_plan_sha256:sha("compile_source/harness/endpoint_plan.json"),requirements_sha256:sha("requirements.json"),accepted_import_receipt_sha256:sha("accepted_imports.json"),source_review_sha256:c.source_API.sha256,Root_source_API_review_sha256:c.Root_source_API.sha256,source_API_roles_alias_one_exact_Root_record:true});
 json("compile_source/first_compile_contract.json",contract);
 derive("install_new_source.py",edit=>edit("current compile contract digest",J("plan.json").compile_contract_sha256,sha("compile_source/first_compile_contract.json"),1));
 const lineage={commit:c.donor.commit,tree:c.donor.tree,owned_tree:c.donor.owned_tree,prefix:c.donor.prefix,manifest:c.donor.manifest,request:c.donor.request,accepted_operations:c.donor.accepted_operations,accepted_current_checks:c.donor.accepted_current_checks,accepted_checks_replayed:0,subject_programs_executed:false};
 const projection=transform(J("owned_decoder/role_projection.json"));Object.assign(projection,{module:c.module,protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),decoder:desc("owned_decoder/decode_owned_original.js")});json("owned_decoder/role_projection.json",projection);
 const decoder=transform(J("owned_decoder/binding_contract.json"));Object.assign(decoder,{function_name:c.decoder_function,decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),protocol:c.protocol,scope:{module:c.module,source:c.source,endpoint_count:5,endpoints:c.endpoints,accepted_dependencies:13,prospective_target_closure:14,pending_FULL_dependencies:0},accepted_donor:{commit:c.donor.commit,source:donor["owned_decoder/decode_owned_original.js"].pin,source_operations_acceptance:c.donor.accepted_operations,accepted_checks_replayed:0},reviewed_immediate_template:lineage,current_role_projection:desc("owned_decoder/role_projection.json"),current_dependency_guard_sha256:sha("require_actual_dependencies.py"),branch:c.branch,workflow_path:c.workflow_path,package:c.package,runtime:"/workspace/scratch/41adaf5a294f/"+c.runtime,staging:c.staging});json("owned_decoder/binding_contract.json",decoder);
 const stdout=transform(J("stdout_export_contract.json"));Object.assign(stdout,{protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),source:{module:c.module,...c.source},endpoint_count:5,endpoints:c.endpoints,current_genuine_FULL_dependencies:13,source_stages:{target_compiler:1,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:5}});json("stdout_export_contract.json",stdout);
 const intake=transform(J("original_intake_contract.json"));Object.assign(intake,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),module:c.module,source:c.source,source_commit:c.source_commit,endpoint_count:5,endpoints:c.endpoints,protocol:c.protocol,fixed_role_projection:desc("owned_decoder/role_projection.json")});intake.prior_failed_scope_closed=clone(c.prior_failed_scope);intake.prior_subject_originals="The old 6869-byte GenericLength first compile failed and its original/decoder scopes are permanently closed 1/1/0. This new 6892-byte repair source has no current execution; no old request allowance is reopened.";json("original_intake_contract.json",intake);
 const budget={schema:"p196.generic_length.repair1.first_attempt_budget.v1",status:"SOURCE_ONLY_UNMEASURED_BOUNDED_FIRST_ATTEMPT",source:c.source,retained_workload:{arbitrary_positive_modulus:true,ordered_public_endpoints:5,numeric_constructor_executed:0,physical_checks_executed:0},first_compile_timeout_seconds:60,same_object_kernel_timeout_seconds:60,fresh_five_endpoint_audit_timeout_seconds:60,scheduled_proof_stage_budget_seconds:180,compile_child_outer_timeout_seconds:180,official_child_outer_timeout_seconds:180,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,source_maxHeartbeats_unchanged:4000000,source_maxRecDepth_unchanged:10000,rationale:"The exact reviewed 6892-byte transitivity-repair source directly imports accepted Core. The old 6869-byte source failed elaboration; its failed scope remains closed. One target compile, one same-object kernel replay and one fresh ordered five-endpoint imported audit have separate 60-second limits. No imported source recompile, physical evaluation, constructor or search.",profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null};json("metadata/first_attempt_budget.json",budget);
 const plan=transform(J("plan.json"));Object.assign(plan,{package:c.package,branch:c.branch,workflow_path:c.workflow_path,module:c.module,endpoint_count:5,endpoints:c.endpoints,source_sha256:c.source.sha256,source_git_blob:c.source.git_blob,source_bytes:c.source.bytes,compile_preparation_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:c.parent_source_files,parent_source_inventory_sha256:sha("history/parent_source_inventory.json"),accepted_dependencies:13,required_dependencies:13,pending_full_dependencies:0,target_closure:14,physical_import_paths:26,protected_paths:35,distinct_payloads:34,prospective_compile_protection_entries:36,prospective_official_protection_entries:58,checkout_payload_count:c.checkout.count,checkout_payload_bytes:c.checkout.bytes,checkout_maximum_payload_bytes:c.checkout.maximum,checkout_payload_tree:c.checkout.tree,source_api_review_commit:c.source_API_commit,source_api_review_sha256:c.source_API.sha256,source_preparation_review_sha256:c.source_API.sha256,source_Root_API_adoption_sha256:c.Root_source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_api_review_sha256:c.Root_source_API.sha256,source_API_roles_alias_one_exact_Root_record:true,required_review_status:c.operations_status,required_compile_status:c.compile_status,required_decoder_status:c.decoder_status,planned_fresh_endpoint_count:5,target_axiom_print_commands:5,old_target_attempts:1,current_source_attempts:0,source_proof_status:"UNCOMPILED",prospective_current_source_API_required_status:c.source_API_status,mathematical_pending_imports:[],donor_operations:lineage,reviewed_immediate_template:lineage,accepted_source_object_pairs_unchanged:true});
 plan.prior_failed_scope=clone(c.prior_failed_scope);
 const digestPaths={restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
 for(const[field,path]of Object.entries(digestPaths))plan[field]=sha(path);
 const compilePaths=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json",c.name+".lean.txt"];
 plan.compile_source_files=compilePaths.map(path=>({path,...pin("compile_source/"+path)}));
 plan.owned_stdout_decoder={...desc("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function};
 plan.stdout_diagnostic={...plan.stdout_diagnostic,schema:c.protocol,source:"print_retained_diagnostics.py",sha256:sha("print_retained_diagnostics.py")};
 plan.fresh_imported_audit_query="import "+c.module+"\n"+c.endpoints.map(ep=>"#print axioms "+ep).join("\n")+"\n";
 json("plan.json",plan);
 derive("run_first_compile.py",(edit,get)=>{
  edit("current exact plan digest",J("plan.json")&&/PLAN_SHA = '([^']+)'/.exec(donor["run_first_compile.py"].raw)[1],sha("plan.json"),1);
  edit("current source byte size","== 6869","== 6892",2);
  edit("current source snapshot byte size",", 6869)",", 6892)",3);
  edit("twenty-one parent-source files","len(parent_inventory['files']) == 9","len(parent_inventory['files']) == 21",1);
  edit("current parent-source description","Nine exact published current mathematical-source custody inputs","Twenty-one exact published current mathematical-source custody inputs",1);
 });
 state.derivations=records;state.lineage=lineage;state.digest_paths=digestPaths;state.source_program_evaluations=0;
 return state;
}
return constructGenericLengthPrograms;
