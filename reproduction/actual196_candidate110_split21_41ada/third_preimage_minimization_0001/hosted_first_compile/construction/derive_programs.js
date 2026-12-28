function deriveThirdPreimagePrograms(input,donor,H,checkpoint){
 const s=JSON.parse(JSON.stringify(input)),f=s.files,o=s.objects,c=s.config,old=JSON.parse(donor["metadata/current_construction_config.json"].raw),oldPlan=JSON.parse(donor["plan.json"].raw),J=p=>JSON.parse(donor[p].raw),clone=x=>JSON.parse(JSON.stringify(x));
 const raw=(p,t)=>(f[p]={raw:t,pin:H.pinText(t)},f[p].pin),json=(p,x)=>(o[p]=x,raw(p,JSON.stringify(x,null,2)+"\n")),pin=p=>f[p].pin,sha=p=>pin(p).sha256,desc=p=>({path:p,...pin(p)});
 const mappings=[
 [old.package,c.package],[old.source_prefix,c.source_prefix],[old.staging,c.staging],[old.runtime,c.runtime],
 [old.workflow_path,c.workflow_path],[old.branch,c.branch],[old.branch.replace("research/","research-"),c.branch.replace("research/","research-")],
 [old.decoder_function,c.decoder_function],[old.protocol,c.protocol],[old.base_schema,c.base_schema],
 [old.source_commit,c.source_commit],[old.source.sha256,c.source.sha256],[old.source.git_blob,c.source.git_blob],
 [old.operations_status,c.operations_status],[old.compile_status,c.compile_status],[old.decoder_status,c.decoder_status],
 [old.source_API_status,c.source_API_status],[old.Root_source_API_status,c.Root_source_API_status],
 [old.source_API_commit,c.source_API_commit],[old.Root_source_API_commit,c.Root_source_API_commit],
 [old.source_API.record.sha256,c.source_API.sha256],[old.Root_source_API.record.sha256,c.Root_source_API.sha256],
 [old.name,c.name],
 ["certified-positive-prefix-isolation-0001-elaboration-repair2","third-preimage-minimization-0001"]
 ];
 function transform(x){if(typeof x==="string"){for(const[a,b]of mappings)if(a!==b)x=x.split(a).join(b);return x;}if(Array.isArray(x))return x.map(transform);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,transform(v)]));return x;}
 s.mappings=mappings;s.derivations=[];
 function derive(path,extra){
  const source=donor[path];if(!source||typeof source.raw!=="string")throw Error("Missing exact donor "+path);let text=source.raw;const operations=[];
  function edit(label,from,to,count=null){if(from===to)return;const n=text.split(from).length-1;if(count!==null&&n!==count)throw Error(path+" selector "+label+" expected "+count+" got "+n);if(!n)return;const before=H.pinText(text),parts=text.split(from),offsets=[];let next=parts[0];for(let i=1;i<parts.length;i++){offsets.push(next.length);next+=to+parts[i];}let inverse=next;for(let i=offsets.length-1;i>=0;i--)inverse=inverse.slice(0,offsets[i])+from+inverse.slice(offsets[i]+to.length);if(inverse!==text)throw Error("Inverse mismatch "+path);text=next;operations.push({label,from,to,count:n,result_offsets:offsets,before,after:H.pinText(text)});}
  for(const[a,b]of mappings)edit("current target identity and distinct inert scope",a,b);
  const oldBytes=String(old.source.bytes),n=text.split(oldBytes).length-1,bounded=(text.match(new RegExp("\\b"+oldBytes+"\\b","g"))||[]).length;if(n!==bounded)throw Error("Ambiguous source bytes "+path);if(n)edit("exact unchanged current source size",oldBytes,String(c.source.bytes),n);
  if(extra)extra(edit,()=>text);
  raw(path,text);s.derivations.push({path,donor:source.pin,donor_commit:c.donor.commit,result:pin(path),operations,exact_forward_and_positional_inverse:true,subject_executed:false});if(checkpoint)checkpoint(s);
 }
 derive("compile_source/harness/compile_new_module.py",e=>{
  e("operative accepted-import receipt",oldPlan.accepted_import_receipt_sha256,sha("accepted_imports.json"),1);
  e("operative extra protected inputs",oldPlan.execution_inputs_sha256,sha("compile_source/harness/execution_inputs.json"),1);
  e("declared compile default600",'ap.add_argument("--seconds",type=int,default=120)','ap.add_argument("--seconds",type=int,default=600)',1);
 });
 derive("restore_inputs.py",e=>{
  e("requirements bytes",oldPlan.requirements_sha256,sha("requirements.json"),2);
  e("checkout index",oldPlan.checkout_payload_index_sha256,sha("checkout_payload_index.json"),1);
  e("checkout tree",oldPlan.checkout_payload_tree,c.checkout.tree,1);
  e("checkout index length","CHECKOUT_INDEX_BYTES = "+donor["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+pin("checkout_payload_index.json").bytes,1);
  e("checkout body byte total","index['total_payload_bytes'] == "+oldPlan.checkout_payload_bytes,"index['total_payload_bytes'] == "+c.checkout.bytes,1);
 });
 derive("official/replay_owned_module.py",e=>{
  e("Root approved finite kernel bound","TIMEOUTS={'official_kernel_replay':120,'imported_axiom_audit':60}","TIMEOUTS={'official_kernel_replay':600,'imported_axiom_audit':60}",1);
 });
 derive("official/run_same_object.py",e=>{
  e("current finite-bound official helper",oldPlan.official_helper_sha256,sha("official/replay_owned_module.py"),1);
  e("current two public endpoints",JSON.stringify(old.short_endpoints).replaceAll(",",", "),JSON.stringify(c.short_endpoints).replaceAll(",",", "),2);
  e("two endpoint checks","['endpoint_count'] == 4","['endpoint_count'] == 2",2);
  e("compile receipt finite bound","cr['timeout_seconds'] == 120","cr['timeout_seconds'] == 600",1);
  e("kernel finite bound","{'official_kernel_replay': 120, 'imported_axiom_audit': 60}","{'official_kernel_replay': 600, 'imported_axiom_audit': 60}",3);
  e("fresh endpoint invocation count","fresh_endpoint_audits=4","fresh_endpoint_audits=2",1);
  e("fresh endpoint report count","'fresh_endpoint_audits': 4","'fresh_endpoint_audits': 2",1);
  e("two endpoint prose","four endpoints","two endpoints",1);
  e("two statement prose","accepted four endpoint statements","accepted two endpoint statements",1);
 });
 derive("print_retained_diagnostics.py");
 derive("owned_decoder/decode_owned_original.js");
 derive("workflow.yml.draft",e=>{
  e("distinct first compile title",c.name+" elaboration repair2 compile and same-object verification",c.name+" first compile and same-object verification",1);
  e("bounded enclosing job including restoration","timeout-minutes: 45","timeout-minutes: 75",1);
 });
 derive("require_actual_dependencies.py",(e,get)=>{
  e("actual unchanged peer subject selector","source_review['reviewed_commit'] ==\n         plan['compile_preparation_commit']","contracts['source_api']['required_subject_commit'] ==\n         plan['compile_preparation_commit'] == plan['source_api_review_commit']",1);
  const start="    root_review_raw = (package / 'reference/current_Root_source_API_review.json').read_bytes()";
  const end="         'Exact distinct repair2 source/API records; one eight-byte deletion and permanently closed repair1 failure')";
  const a=get().indexOf(start),b=get().indexOf(end,a);if(a<0||b<0)throw Error("Exact donor current API span absent");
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
  "         root_review['peer']['commit'] == plan['source_api_review_commit'] == plan['compile_preparation_commit'] == '"+c.source_commit+"' and",
  "         root_review['peer']['record']['sha256'] == plan['source_api_review_sha256'] and",
  "         root_review['peer']['record']['git_blob'] == source_review_identity['git_blob'] and",
  "         root_review['peer']['record']['bytes'] == source_review_identity['bytes'] and",
  "         root_review['source']['sha256'] == source_review['source']['sha256'] == plan['source_sha256'] and",
  "         root_review['source']['git_blob'] == source_review['source']['git_blob'] == plan['source_git_blob'] and",
  "         root_review['source']['bytes'] == source_review['source']['bytes'] == plan['source_bytes'] == "+c.source.bytes+" and",
  "         root_review['module'] == source_review['module'] == MODULE and",
  "         source_review['namespace'] == '"+c.namespace+"' and",
  "         source_review['direct_imports'] == ['"+c.direct_import+"'] and",
  "         root_review['readiness']['accepted_imports'] == source_review['accepted_imports'] == 13 and",
  "         root_review['readiness']['total_closure'] == source_review['total_closure'] == 14 and",
  "         root_review['readiness']['pending_dependencies'] == source_review['pending_dependency_modules'] == 0 and",
  "         source_review['endpoint_count'] == 2 and",
  "         root_review['ordered_endpoints'] == source_review['ordered_endpoints'] == plan['endpoints'] and",
  "         root_review['proof_status'] == source_review['proof_status'] == 'UNCOMPILED' and",
  "         root_review['source_changed'] is source_review['source_changed'] is False and",
  "         root_review['finite_certificate_evaluated'] is source_review['finite_certificate_evaluated'] is False and",
  "         source_review['alphabet'] == root_review['alphabet'] == 'Fin 19' and",
  "         root_review['resource_reservation'] == {'compile_timeout_seconds': 600, 'kernel_timeout_seconds': 600, 'axiom_audit_timeout_seconds': 60, 'memory_bytes': 8589934592, 'lean_threads': 1, 'lean_stack_kib': 262144, 'warnings_fatal': True} and",
  "         root_review['resource_measurements'] is None and root_review['actual_binding'] is None and",
  "         root_review['target_object'] is None and source_review['target_object'] is None and",
  "         root_review['full_kernel_acceptance'] is source_review['full_kernel_acceptance'] is False and",
  "         root_review['activation_authorized'] is source_review['activation_authorized'] is False and",
  "         root_review['P196'] == source_review['P196_status'] == 'UNRESOLVED',",
  "         'Exact unchanged ThirdPreimage source/API, genuine Core13 readiness and Root finite budget')"
  ].join("\n");
  e("actual distinct ThirdPreimage peer and Root schema selectors",get().slice(a,b+end.length),block,1);
 });

 const resources={compiler_timeout_seconds:600,same_object_kernel_timeout_seconds:600,fresh_imported_axiom_timeout_seconds:60,official_timeout_by_stage:{official_kernel_replay:600,imported_axiom_audit:60},scheduled_proof_stage_budget_seconds:1260,compile_child_outer_timeout_seconds:660,official_child_outer_timeout_seconds:720,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true};
 const contract=transform(J("compile_source/first_compile_contract.json"));
 Object.assign(contract,{source_bytes:c.source.bytes,source_boundary_commit:c.source_commit,source_review_status:c.source_API_status,harness_sha256:sha("compile_source/harness/compile_new_module.py"),execution_inputs_sha256:sha("compile_source/harness/execution_inputs.json"),inventory_sha256:sha("compile_source/harness/import_inventory.json"),endpoint_plan_sha256:sha("compile_source/harness/endpoint_plan.json"),requirements_sha256:sha("requirements.json"),accepted_import_receipt_sha256:sha("accepted_imports.json"),source_review_sha256:c.source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_API_review_sha256:c.Root_source_API.sha256,endpoint_count:2,endpoints:c.endpoints,planned_fresh_endpoint_count:2,target_axiom_print_commands:2,first_timeout_seconds:600,...resources});
 json("compile_source/first_compile_contract.json",contract);
 derive("install_new_source.py",e=>e("current compile contract",oldPlan.compile_contract_sha256,sha("compile_source/first_compile_contract.json"),1));
 const lineage={...clone(c.donor),accepted_checks_replayed:0,subject_programs_executed:false};
 const projection=transform(J("owned_decoder/role_projection.json"));Object.assign(projection,{module:c.module,protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),decoder:desc("owned_decoder/decode_owned_original.js")});json("owned_decoder/role_projection.json",projection);
 const decoder=transform(J("owned_decoder/binding_contract.json"));
 Object.assign(decoder,{function_name:c.decoder_function,decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),protocol:c.protocol,scope:{module:c.module,source:c.source,endpoint_count:2,endpoints:c.endpoints,accepted_dependencies:13,prospective_target_closure:14,pending_FULL_dependencies:0},accepted_donor:{commit:c.donor.commit,source:donor["owned_decoder/decode_owned_original.js"].pin,source_operations_acceptance:c.donor.accepted_operations,accepted_checks_replayed:0},reviewed_immediate_template:lineage,current_role_projection:desc("owned_decoder/role_projection.json"),current_dependency_guard_sha256:sha("require_actual_dependencies.py"),branch:c.branch,workflow_path:c.workflow_path,package:c.package,runtime:"/workspace/scratch/41adaf5a294f/"+c.runtime,staging:c.staging});json("owned_decoder/binding_contract.json",decoder);
 const stdout=transform(J("stdout_export_contract.json"));Object.assign(stdout,{protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),source:{module:c.module,...c.source},endpoint_count:2,endpoints:c.endpoints,current_genuine_FULL_dependencies:13,source_stages:{target_compiler:1,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:2}});json("stdout_export_contract.json",stdout);
 const intake=transform(J("original_intake_contract.json"));
 Object.assign(intake,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),module:c.module,source:c.source,source_commit:c.source_commit,endpoint_count:2,endpoints:c.endpoints,protocol:c.protocol,fixed_role_projection:desc("owned_decoder/role_projection.json"),prior_subject_originals:"No ThirdPreimage target attempt, original, decoder or object is observed. Prior unrelated subject scopes remain closed and are not reopened by this packet.",prior_failed_scope:null,closed_prior_scopes:[],prior_failed_scope_closed:null,sequence:intake.sequence.map(x=>x.replace("fresh four-endpoint audit","fresh two-endpoint audit"))});json("original_intake_contract.json",intake);
 const budget={schema:c.base_schema+"-finite-first-attempt-budget-v1",status:"ROOT_RESERVED_UNMEASURED_TARGET_FIRST_COMPILE",source:c.source,Root_budget:c.Root_budget,declared_source_bytes:c.source.bytes,declared_original_states:7877,declared_quotient_states:5817,alphabet:"Fin 19",ordered_public_endpoints:2,source_finite_certificate_sites:1,finite_certificate_evaluations:0,table_or_transition_evaluations:0,...resources,workflow_timeout_minutes:75,restoration_outer_timeout_seconds:1800,source_maxHeartbeats_unchanged:4000000,source_maxRecDepth_unchanged:10000,harness_per_file_safety_ceiling_seconds:1200,resource_measurements:null,profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,rationale:"Root reserved 600 seconds for the new target compile, 600 seconds for its same-object kernel replay and 60 seconds for the fresh two-endpoint audit. Larger source size is not a measured runtime prediction. The separate job limit also allows bounded restoration and custody overhead.",oversized_object:"Retain whole artifact and exact output metadata; do not recompile to substitute for missing object transport."};json("metadata/first_attempt_budget.json",budget);
 const plan=transform(J("plan.json"));
 for(const k of ["prior_failed_scope","closed_prior_scopes"])delete plan[k];
 Object.assign(plan,{package:c.package,branch:c.branch,workflow_path:c.workflow_path,module:c.module,source_sha256:c.source.sha256,source_git_blob:c.source.git_blob,source_bytes:c.source.bytes,compile_preparation_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:c.parent_source_files,parent_source_inventory_sha256:sha("history/parent_source_inventory.json"),checkout_payload_count:c.checkout.count,checkout_payload_bytes:c.checkout.bytes,checkout_maximum_payload_bytes:c.checkout.maximum,checkout_payload_tree:c.checkout.tree,source_api_review_commit:c.source_API_commit,source_api_review_sha256:c.source_API.sha256,source_preparation_review_sha256:c.source_API.sha256,source_Root_API_adoption_sha256:c.Root_source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_api_review_sha256:c.Root_source_API.sha256,source_API_roles_alias_one_exact_Root_record:false,source_API_unique_authority_count:2,required_review_status:c.operations_status,required_compile_status:c.compile_status,required_decoder_status:c.decoder_status,old_target_attempts:0,current_source_attempts:0,source_proof_status:"UNCHANGED_SOURCE_API_REVIEWED_UNCOMPILED",prospective_current_source_API_required_status:c.source_API_status,donor_operations:lineage,reviewed_immediate_template:lineage,accepted_source_object_pairs_unchanged:true,prior_target_execution_known:false,prior_target_failure_claimed:false,current_source_API_schema:c.source_API_schema,current_Root_source_API_schema:c.Root_source_API_schema,endpoint_count:2,endpoints:c.endpoints,planned_fresh_endpoint_count:2,target_axiom_print_commands:2,fresh_imported_audit_query:"import "+c.module+"\n"+c.endpoints.map(ep=>"#print axioms "+ep+"\n").join(""),first_timeout_seconds:600,...resources,per_attempt_maximum_seconds:4500,workflow_timeout_minutes:75,Root_finite_budget_reservation:c.Root_budget,resource_measurements:null});
 const ci=plan.compiler_command.indexOf("--seconds");if(ci<0)throw Error("compiler seconds selector");plan.compiler_command[ci+1]="600";
 const digestPaths={restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
 for(const[k,p]of Object.entries(digestPaths))plan[k]=sha(p);
 plan.compile_source_files=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json",c.name+".lean.txt"].map(p=>({path:p,...pin("compile_source/"+p)}));
 plan.owned_stdout_decoder={...desc("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function};
 plan.stdout_diagnostic={...plan.stdout_diagnostic,schema:c.protocol,source:"print_retained_diagnostics.py",sha256:sha("print_retained_diagnostics.py")};json("plan.json",plan);
 derive("run_first_compile.py",e=>{
  e("current plan",donor["plan.json"].pin.sha256,sha("plan.json"),1);
  e("current23-file exact parent inventory","len(parent_inventory['files']) == 24","len(parent_inventory['files']) == 23",1);
  e("source directory custody description","Twenty-four exact published repair source custody inputs","Twenty-three exact canonical source/API custody inputs",1);
  e("current two endpoint literal",JSON.stringify(old.endpoints.map(x=>x.replaceAll(old.name,c.name))),JSON.stringify(c.endpoints),1);
  e("two endpoint count guards","['endpoint_count'] == 4","['endpoint_count'] == 2",2);
  e("compile receipt bound","cr['timeout_seconds'] == 120","cr['timeout_seconds'] == 600",1);
  e("compile plan bound","plan['first_timeout_seconds'] == 120","plan['first_timeout_seconds'] == 600",1);
  e("kernel plan bound","{'official_kernel_replay': 120, 'imported_axiom_audit': 60}","{'official_kernel_replay': 600, 'imported_axiom_audit': 60}",1);
  e("exact compiler helper argument","'--seconds', '120'","'--seconds', '600'",1);
  e("compile child outer bound","STATE / 'compile_helper.log', 180,","STATE / 'compile_helper.log', 660,",1);
  e("official child outer bound","STATE / 'official_wrapper.log', 240,","STATE / 'official_wrapper.log', 720,",1);
  e("actual audit endpoint guard","['fresh_endpoint_audits'] == 4","['fresh_endpoint_audits'] == 2",1);
  e("actual audit endpoint report","'fresh_endpoint_audits': 4","'fresh_endpoint_audits': 2",1);
  e("current two endpoint next-stage description","four exact endpoints","two exact endpoints",1);
 });
 s.lineage=lineage;s.digest_paths=digestPaths;s.resources=resources;s.source_program_evaluations=0;if(checkpoint)checkpoint(s);return s;
}
return deriveThirdPreimagePrograms;
