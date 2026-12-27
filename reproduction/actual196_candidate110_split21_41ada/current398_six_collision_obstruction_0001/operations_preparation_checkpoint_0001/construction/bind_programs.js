function bindCurrent398Programs(input,donor,old,guardFragment,H) {
 const clone=x=>JSON.parse(JSON.stringify(x)),s=clone(input),f=s.files,o=s.objects,c=s.config,J=p=>JSON.parse(donor[p].raw);
 const sha=p=>f[p].pin.sha256, desc=p=>({path:p,...f[p].pin}),simpleDesc=p=>({path:p,bytes:f[p].pin.bytes,sha256:sha(p)});
 const put=(p,raw)=>{f[p]={raw,pin:H.pinText(raw)};return f[p].pin;};
 const json=(p,value)=>{o[p]=value;return put(p,JSON.stringify(value,null,2)+"\n");};
 const derivations=[];let current=null;
 function start(path){current={path,text:donor[path].raw,donor:donor[path].pin,operations:[]};}
 function rep(from,to,required=false) {
  if(from===to)return;
  const n=current.text.split(from).length-1;
  if(!n){if(required)throw Error("Missing exact derivative selector "+current.path+" "+from.slice(0,140));return;}
  const before=H.pinText(current.text),pieces=current.text.split(from),offsets=[];let next=pieces[0];
  for(let i=1;i<pieces.length;i++){offsets.push(next.length);next+=to+pieces[i];}
  let inverse=next;for(let i=offsets.length-1;i>=0;i--)inverse=inverse.slice(0,offsets[i])+from+inverse.slice(offsets[i]+to.length);
  if(inverse!==current.text)throw Error("Derivative inverse "+current.path);
  current.operations.push({from,to,count:n,result_offsets:offsets,before,after:H.pinText(next)});current.text=next;
 }
 function span(a,b,replacement){const i=current.text.indexOf(a),j=current.text.indexOf(b,i);if(i<0||j<0||current.text.indexOf(a,i+1)>=0)throw Error("Unique span "+current.path);rep(current.text.slice(i,j),replacement,true);}
 function finish(){const result=put(current.path,current.text);derivations.push({path:current.path,donor:current.donor,result,operations:current.operations,exact_forward_and_inverse:true,subject_executed:false});current=null;}
 const maps=[
 [JSON.stringify(old.endpoints),JSON.stringify(c.endpoints)],
 [JSON.stringify(old.short_endpoints),JSON.stringify(c.short_endpoints)],
 [JSON.stringify(old.short_endpoints).replaceAll('","','", "'),JSON.stringify(c.short_endpoints).replaceAll('","','", "')],
 [old.package,c.package],[old.source_prefix,c.source_prefix],[old.staging,c.staging],[old.runtime,c.runtime],[old.workflow_path,c.workflow_path],[old.branch,c.branch],
 [old.protocol,c.protocol],[old.decoder_function,c.decoder_function],["p196-length-five398-refinement-0001-first-compile",c.base_schema],
 [old.source_commit,c.source_commit],[old.source.sha256,c.source.sha256],[old.source.git_blob,c.source.git_blob],
 [old.source_API.record?old.source_API.record.sha256:old.source_API.sha256,c.source_API.sha256],
 [old.Root_source_API.record?old.Root_source_API.record.sha256:old.Root_source_API.sha256,c.Root_source_API.sha256],
 [old.operations_status,c.operations_status],[old.compile_status,c.compile_status],[old.decoder_status,c.decoder_status],[old.source_API_status,c.source_API_status],
 [old.name,c.name]
 ];
 function common(){for(const[a,b]of maps)rep(a,b);}
 function numericCounts(){rep("== 15","== 16");rep("== 14","== 15");rep("== 28","== 30");}
 start("require_actual_dependencies.py");common();
 rep("ADDITIONAL_MODULE = 'P196.FoldedDFAMonitor.NativeRefinements.GenericLengthModuloMemory0001'","ADDITIONAL_MODULE = '"+c.direct_import+"'",true);
 rep("'BOUND_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_IMPORTS'","'"+c.dependency_binding_status+"'",true);
 rep("'PASS_EXACT_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_IMPORT_BINDING'","'"+c.dependency_readback_status+"'",true);
 numericCounts();rep("== 4159","== 18119");rep("== 38","== 41");rep("== 23","== 25");
 rep("requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 41","requirements['distinct_payloads'] == binding['distinct_payloads'] == len(contents) == 40",true);
 rep("source_review['reviewed_Lean_commit']","source_review['reviewed_commit']");
 span("    need(contracts['source_API_roles_alias_one_exact_Root_record']","    need(verification['schema']",guardFragment+"\n");
 rep("if name == ADDITIONAL_MODULE:","if name in full_contracts_by_name:",true);
 rep("source_row == full_contract['accepted_module_row']","source_row == full_contracts_by_name[name]['accepted_module_row']",true);
 rep("if name != ADDITIONAL_MODULE:","if name not in full_contracts_by_name:",true);
 rep("        else:\n            need(row['source_sha256']","        else:\n            full_source, full_object = full_source_objects[name]\n            need(row['source_sha256']",true);
 rep("('accepted_dependencies/generic_length_Root_FULL.json', 'reference/generic_length_Root_FULL.json'),","('accepted_dependencies/generic_length_Root_FULL.json', 'reference/generic_length_Root_FULL.json'),\n        ('accepted_dependencies/length_five_Root_FULL.json', 'reference/length_five_Root_FULL.json'),",true);
 rep("'accepted_dependency_modules': 14","'accepted_dependency_modules': 15",true);rep("'complete_target_closure': 15","'complete_target_closure': 16",true);rep("'protected_paths': 38","'protected_paths': 41",true);
 rep("fourteen","fifteen");rep("fourteen","fifteen");rep("thirty-eight","forty-one");rep("twenty-eight pair files, two tools and eight evidence files","thirty pair files, two tools and nine evidence files");
 rep("direct GenericLength dependency","direct LengthFive dependency");rep("before LengthFive restoration","before Current398 restoration");
 finish();
 start("compile_source/harness/compile_new_module.py");common();
 rep(donor["accepted_imports.json"].pin.sha256,sha("accepted_imports.json"),true);
 rep(donor["compile_source/harness/execution_inputs.json"].pin.sha256,sha("compile_source/harness/execution_inputs.json"),true);
 rep('data["target_closure_modules"]!=15','data["target_closure_modules"]!=16',true);rep('data["accepted_dependency_modules"]!=14','data["accepted_dependency_modules"]!=15',true);
 rep('extra["complete_closure_count"]!=15','extra["complete_closure_count"]!=16',true);rep('extra["dependency_count"]!=14','extra["dependency_count"]!=15',true);
 rep("!=28","!=30",true);rep("!=38","!=41",true);
 rep('ap.add_argument("--seconds",type=int,default=60)','ap.add_argument("--seconds",type=int,default=120)',true);finish();
 start("restore_inputs.py");common();
 rep(donor["requirements.json"].pin.sha256,sha("requirements.json"),true);
 rep(donor["checkout_payload_index.json"].pin.sha256,sha("checkout_payload_index.json"),true);
 rep("CHECKOUT_INDEX_BYTES = "+donor["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,true);
 rep(old.checkout.tree,c.checkout.tree,true);rep("== 1388689","== "+c.checkout.bytes,true);rep("== 23","== "+c.checkout.count,true);
 rep("int('38')","int('41')",true);numericCounts();
 rep("'source_object_import_pairs': 14","'source_object_import_pairs': 15",true);
 rep("'BOUND_EXACT_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_INPUTS'","'"+c.requirements_status+"'",true);finish();
 start("official/replay_owned_module.py");
 rep("'timeout_per_step':60","'timeout_per_step':120,'kernel_timeout_seconds':120,'fresh_axiom_timeout_seconds':60",true);
 rep("timeout=60,preexec_fn=limits","timeout=(120 if kind == 'official_kernel_replay' else 60),preexec_fn=limits",true);
 rep("rec['steps'].append({'stage':kind,","rec['steps'].append({'stage':kind,'timeout_seconds':(120 if kind == 'official_kernel_replay' else 60),",true);
 finish();
 start("official/run_same_object.py");common();
 rep("SOURCE_BYTES = 4159","SOURCE_BYTES = 18119",true);rep(donor["official/replay_owned_module.py"].pin.sha256,sha("official/replay_owned_module.py"),true);
 numericCounts();rep("int('38')","int('41')",true);rep("int('39')","int('42')",true);
 rep("endpoint_count'] == 6","endpoint_count'] == 3",true);rep("fresh_endpoint_audits=6","fresh_endpoint_audits=3",true);
 rep("cr['timeout_seconds'] == 60","cr['timeout_seconds'] == 120",true);
 rep("'timeout_seconds': 60","'timeout_seconds': (120 if kind == 'official_kernel_replay' else 60)",true);
 rep("        checked(log, step['log_sha256'])","        checked(log, step['log_sha256'])\n        need(step['timeout_seconds'] == (120 if kind == 'official_kernel_replay' else 60),\n             'Exact declared per-stage timeout')",true);
 rep("plan['official_timeout_per_step'] == 60","plan['official_timeout_per_step'] == 120 and\n         plan['kernel_timeout_seconds'] == 120 and plan['fresh_axiom_timeout_seconds'] == 60",true);
 rep("rec['timeout_per_step'] == 60","rec['timeout_per_step'] == 120 and\n             rec['kernel_timeout_seconds'] == 120 and rec['fresh_axiom_timeout_seconds'] == 60",true);
 rep("accepted six endpoint","accepted three endpoint");rep("accepted 14 imports and additive 15-module","accepted 15 imports and additive 16-module");finish();
 for(const path of["print_retained_diagnostics.py","owned_decoder/decode_owned_original.js","workflow.yml.draft"]){start(path);common();finish();}
 function transform(v){if(typeof v==="string"){for(const[a,b]of maps)v=v.split(a).join(b);return v;}if(Array.isArray(v))return v.map(transform);if(v&&typeof v==="object")return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,transform(x)]));return v;}
 const resources={compiler_timeout_seconds:120,kernel_timeout_seconds:120,fresh_axiom_timeout_seconds:60,official_timeout_per_step:120,scheduled_proof_stage_budget_seconds:300,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true};
 const counts={accepted_dependencies:15,target_closure:16,protected_paths:c.restoration_paths,prospective_compile_protection_entries:c.compile_protections,prospective_official_protection_entries:c.official_protections,endpoint_count:3,endpoints:c.endpoints,planned_fresh_endpoint_count:3,target_axiom_print_commands:3};
 const contract=transform(J("compile_source/first_compile_contract.json"));
 Object.assign(contract,counts,resources,{status:c.plan_status,source_bytes:c.source.bytes,source_boundary_commit:c.source_commit,source_sha256:c.source.sha256,source_review_status:c.source_API_status,harness_sha256:sha("compile_source/harness/compile_new_module.py"),execution_inputs_sha256:sha("compile_source/harness/execution_inputs.json"),inventory_sha256:sha("compile_source/harness/import_inventory.json"),endpoint_plan_sha256:sha("compile_source/harness/endpoint_plan.json"),requirements_sha256:sha("requirements.json"),accepted_import_receipt_sha256:sha("accepted_imports.json"),source_review_sha256:c.source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_API_review_sha256:c.Root_source_API.sha256,source_API_roles_alias_one_exact_Root_record:true});json("compile_source/first_compile_contract.json",contract);
 start("install_new_source.py");common();
 rep(donor["compile_source/first_compile_contract.json"].pin.sha256,sha("compile_source/first_compile_contract.json"),true);
 rep("'BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION'","'"+c.plan_status+"'",true);
 rep("contract['protected_paths']==38","contract['protected_paths']==41",true);finish();
 const lineage={...clone(c.donor),accepted_checks_replayed:0,subject_programs_executed:false};
 const projection=transform(J("owned_decoder/role_projection.json"));Object.assign(projection,{module:c.module,protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),decoder:desc("owned_decoder/decode_owned_original.js")});json("owned_decoder/role_projection.json",projection);
 const decoder=transform(J("owned_decoder/binding_contract.json"));Object.assign(decoder,{function_name:c.decoder_function,decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),protocol:c.protocol,scope:{module:c.module,source:c.source,endpoint_count:3,endpoints:c.endpoints,accepted_dependencies:15,prospective_target_closure:16,pending_FULL_dependencies:0},accepted_donor:{commit:c.donor.commit,source:donor["owned_decoder/decode_owned_original.js"].pin,source_operations_acceptance:c.donor.accepted_operations,accepted_checks_replayed:0},reviewed_immediate_template:lineage,current_role_projection:desc("owned_decoder/role_projection.json"),current_dependency_guard_sha256:sha("require_actual_dependencies.py"),branch:c.branch,workflow_path:c.workflow_path,package:c.package,runtime:"/workspace/scratch/41adaf5a294f/"+c.runtime,staging:c.staging});json("owned_decoder/binding_contract.json",decoder);
 const stdout=transform(J("stdout_export_contract.json"));Object.assign(stdout,{protocol:c.protocol,producer:desc("print_retained_diagnostics.py"),source:{module:c.module,...c.source},endpoint_count:3,endpoints:c.endpoints,current_genuine_FULL_dependencies:15,source_stages:{target_compiler:1,same_object_kernel:1,fresh_imported_axiom_invocation:1,endpoint_count:3}});json("stdout_export_contract.json",stdout);
 const intake=transform(J("original_intake_contract.json"));Object.assign(intake,{decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),module:c.module,source:c.source,source_commit:c.source_commit,endpoint_count:3,endpoints:c.endpoints,protocol:c.protocol,fixed_role_projection:desc("owned_decoder/role_projection.json"),prior_subject_originals:"No Current398 six-collision target original exists. Every inherited donor original remains historical and permanently closed."});intake.sequence=intake.sequence.map(x=>x.replace("six-endpoint","three-endpoint"));json("original_intake_contract.json",intake);
 json("metadata/first_attempt_budget.json",{schema:"p196.current398.six_collision.first_attempt_budget.v1",status:"SOURCE_ONLY_UNMEASURED_BOUNDED_FIRST_ATTEMPT",source:c.source,retained_workload:{ordered_public_endpoints:3,new_forward_rows:157,segment_lengths:[90,8,13,30,4,12],reused_negative_rows:6,physical_checks_executed_by_author:0,search_calls_by_author:0},first_compile_timeout_seconds:120,same_object_kernel_timeout_seconds:120,fresh_three_endpoint_audit_timeout_seconds:60,scheduled_proof_stage_budget_seconds:300,compile_child_outer_timeout_seconds:240,official_child_outer_timeout_seconds:300,per_attempt_maximum_seconds:1200,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,source_maxHeartbeats_unchanged:8000000,source_maxRecDepth_unchanged:100000,rationale:"Root authorized fresh target-only 120/120/60 second limits for the unchanged 18119-byte six-segment certificate, below its preserved 1200-second file ceiling. All 15 dependency source/object pairs are genuinely accepted; no imported source recompilation or prior physical-row replay occurs in preparation.",profiling_calls:0,prior_proof_replays:0,source_execution_calls:0,actual_duration:null});
 const plan=transform(J("plan.json"));
 Object.assign(plan,counts,resources,{status:c.plan_status,package:c.package,branch:c.branch,workflow_path:c.workflow_path,module:c.module,source_sha256:c.source.sha256,source_git_blob:c.source.git_blob,source_bytes:c.source.bytes,compile_preparation_commit:c.source_commit,parent_source_prefix:c.source_prefix,parent_source_files:31,parent_source_inventory_sha256:sha("history/parent_source_inventory.json"),required_dependencies:15,pending_full_dependencies:0,physical_import_paths:30,distinct_payloads:c.distinct_payloads,
 checkout_payload_count:c.checkout.count,checkout_payload_bytes:c.checkout.bytes,checkout_maximum_payload_bytes:c.checkout.maximum,checkout_payload_tree:c.checkout.tree,
 source_api_review_commit:c.source_API_commit,source_api_review_sha256:c.source_API.sha256,source_preparation_review_sha256:c.source_API.sha256,source_Root_API_adoption_sha256:c.Root_source_API.sha256,Root_source_API_commit:c.Root_source_API_commit,Root_source_api_review_sha256:c.Root_source_API.sha256,source_API_roles_alias_one_exact_Root_record:true,
 required_review_status:c.operations_status,required_compile_status:c.compile_status,required_decoder_status:c.decoder_status,old_target_attempts:0,current_source_attempts:0,source_proof_status:"UNCOMPILED",prospective_current_source_API_required_status:c.source_API_status,mathematical_pending_imports:[],donor_operations:lineage,reviewed_immediate_template:lineage,accepted_source_object_pairs_unchanged:true,first_timeout_seconds:120,compile_child_outer_timeout_seconds:240,official_child_outer_timeout_seconds:300});
 for(const dep of[c.generic_length_FULL,c.length_five_FULL])Object.assign(plan,{[dep.alias+"_Root_FULL_commit"]:dep.commit,[dep.alias+"_Root_FULL_sha256"]:dep.record.sha256,[dep.alias+"_actual_source_commit"]:dep.actual.source_commit,[dep.alias+"_actual_run_id"]:dep.actual.run_id,[dep.alias+"_actual_job_id"]:dep.actual.job_id});
 const sec=plan.compiler_command.indexOf("--seconds");if(sec<0)throw Error("Compiler command seconds");plan.compiler_command[sec+1]="120";
 const digestPaths={restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py",requirements_sha256:"requirements.json",harness_sha256:"compile_source/harness/compile_new_module.py",execution_inputs_sha256:"compile_source/harness/execution_inputs.json",workflow_sha256:"workflow.yml.draft",dependency_guard_sha256:"require_actual_dependencies.py",compile_contract_sha256:"compile_source/first_compile_contract.json",endpoint_plan_sha256:"compile_source/harness/endpoint_plan.json",inventory_sha256:"compile_source/harness/import_inventory.json",accepted_import_receipt_sha256:"accepted_imports.json",checkout_payload_index_sha256:"checkout_payload_index.json",checkout_transport_contract_sha256:"checkout_transport_contract.json",official_wrapper_sha256:"official/run_same_object.py",official_helper_sha256:"official/replay_owned_module.py",stdout_producer_sha256:"print_retained_diagnostics.py",owned_decoder_source_sha256:"owned_decoder/decode_owned_original.js",owned_decoder_contract_sha256:"owned_decoder/binding_contract.json",expected_official_protection_shape_sha256:"expected_official_protection_shape.json",accepted_native_cnf_verification_sha256:"reference/native_cnf_verification.json",accepted_import_source_inventory_sha256:"reference/accepted_source_inventory.json",dependency_binding_sha256:"dependency_binding.json",acceptance_contracts_sha256:"acceptance_contracts.json",stdout_export_contract_sha256:"stdout_export_contract.json",first_attempt_budget_sha256:"metadata/first_attempt_budget.json"};
 for(const[field,path]of Object.entries(digestPaths))plan[field]=sha(path);
 plan.compile_source_files=["first_compile_contract.json","harness/compile_new_module.py","harness/endpoint_plan.json","harness/execution_inputs.json","harness/import_inventory.json","independent_source_API_review.json",c.name+".lean.txt"].map(path=>({path,...f["compile_source/"+path].pin}));
 plan.owned_stdout_decoder={...desc("owned_decoder/decode_owned_original.js"),function_name:c.decoder_function};
 plan.stdout_diagnostic={...plan.stdout_diagnostic,schema:c.protocol,source:"print_retained_diagnostics.py",sha256:sha("print_retained_diagnostics.py")};
 plan.fresh_imported_audit_query="import "+c.module+"\n"+c.endpoints.map(ep=>"#print axioms "+ep).join("\n")+"\n";json("plan.json",plan);
 start("run_first_compile.py");common();rep(donor["plan.json"].pin.sha256,sha("plan.json"),true);
 rep("PROTECTED_COUNT = int('38')","PROTECTED_COUNT = int('41')",true);numericCounts();
 rep('["P196.FoldedDFAMonitor.NativeRefinements.GenericLengthModuloMemory0001"]',JSON.stringify([c.direct_import]),true);
 rep("endpoint_count'] == 6","endpoint_count'] == 3",true);rep("fresh_endpoint_audits'] == 6","fresh_endpoint_audits'] == 3",true);
 rep("len(parent_inventory['files']) == 6","len(parent_inventory['files']) == 31",true);rep("Six exact published current mathematical-source custody inputs","Thirty-one exact published current mathematical-source custody inputs",true);
 rep("cr['timeout_seconds'] == 60","cr['timeout_seconds'] == 120",true);
 rep("plan['first_timeout_seconds'] == 60 and plan['official_timeout_per_step'] == 60","plan['first_timeout_seconds'] == 120 and plan['official_timeout_per_step'] == 120 and\n         plan['kernel_timeout_seconds'] == 120 and plan['fresh_axiom_timeout_seconds'] == 60",true);
 rep("BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",c.plan_status,true);
 rep("PASS_EXACT_ACCEPTED_CORE_AND_GENERIC_LENGTH_FULL_IMPORT_BINDING",c.dependency_readback_status,true);
 rep("== 4159","== 18119");rep(", 4159)",", 18119)",true);
 rep("'--seconds', '60'","'--seconds', '120'",true);
 rep("STATE / 'compile_helper.log', 180","STATE / 'compile_helper.log', 240",true);
 rep("STATE / 'official_wrapper.log', 180","STATE / 'official_wrapper.log', 300",true);
 rep("'accepted_dependencies': 14","'accepted_dependencies': 15");rep("'dependency_modules': 14","'dependency_modules': 15");
 rep("Actual14-pair accepted Core plus GenericLength","Actual15-pair accepted Core plus GenericLength and LengthFive");
 rep("all14 actual accepted pairs","all15 actual accepted pairs");
 finish();
 s.derivations=derivations;s.digest_paths=digestPaths;s.lineage=lineage;s.source_program_evaluations=0;
 return s;
}
return bindCurrent398Programs;
