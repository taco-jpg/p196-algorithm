function constructSevenCellRepair1ProgramsC(input,H){
 const {config:cfg,old_config:oldCfg,parent,data,programs}=input,out={},pins={},checks=[],derivations={};
 const j=x=>JSON.stringify(x,null,2)+"\n",eq=(name,a,b)=>checks.push({name,passed:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 const all={...data.out,...programs.out};
 function put(path,value){out[path]=typeof value==="string"?value:j(value);pins[path]=H.pinText(out[path]);all[path]=out[path];return pins[path];}
 const getpin=path=>H.pinText(all[path]);
 const desc=path=>({path,bytes:getpin(path).bytes,sha256:getpin(path).sha256});
 const withgit=path=>({path,...getpin(path)});
 function edit(path,build){
  let current=parent[path];const ops=[];
  const replace=(a,b,n)=>{if(a===b)return;const count=current.split(a).length-1;if(!count||(n!==undefined&&count!==n))throw Error("Source delta mismatch "+path+" "+a.slice(0,85)+" "+count);ops.push({old:a,new:b,occurrences:count});current=current.split(a).join(b);};
  build(replace);
  let inverse=current;for(const op of ops.slice().reverse()){if(inverse.split(op.new).length-1!==op.occurrences)throw Error("Source delta inverse ambiguous "+path);inverse=inverse.split(op.new).join(op.old);}
  eq("exact_inverse:"+path,inverse,parent[path]);put(path,current);
  derivations[path]={schema:"p196.seven_cell.term_split_repair1.exact_program_derivation.v1",parent_commit:cfg.donor_commit,parent_path:oldCfg.prefix+"/"+path,parent:H.pinText(parent[path]),current:getpin(path),operations:ops,operation_count:ops.length,substitutions:ops.reduce((n,x)=>n+x.occurrences,0),forward_exact:true,inverse_exact:inverse===parent[path]};
 }
 const decoderContract=JSON.parse(parent["decoder/new_source_contract.json"]);
 Object.assign(decoderContract,{schema:"p196-candidate110-seven-cell-term-split-repair1-owned-compile-decoder-contract-v1",decoder:{...withgit("decoder/decode_owned_original.js"),function_name:cfg.decoder_function},producer:withgit("print_retained_diagnostics.py"),role_projection:desc("decoder/role_projection.json"),required_review_status:cfg.required_decoder_status,protocol_schema:cfg.protocol,current_source_commit:cfg.source_commit,current_source_sha256:data.source_pin.sha256,current_source_bytes:data.source_pin.bytes,current_owned_runtime:cfg.runtime,prior_failed_original_closed:true});
 decoderContract.parent={source_commit:cfg.donor_commit,source_review_commit:cfg.donor_operations_peer_commit,decoder:H.pinText(parent["decoder/decode_owned_original.js"]),producer:H.pinText(parent["print_retained_diagnostics.py"]),review:H.pinText(input.parent_decoder_review)};
 put("decoder/new_source_contract.json",decoderContract);
 const stdout=JSON.parse(parent["stdout_export_contract.json"]);
 Object.assign(stdout,{schema:"p196-candidate110-seven-cell-term-split-repair1-owned-compile-stdout-contract-v1",producer:withgit("print_retained_diagnostics.py"),input_schema:cfg.protocol,decoder_source:{...withgit("decoder/decode_owned_original.js"),function_name:cfg.decoder_function},role_projection:desc("decoder/role_projection.json")});
 put("stdout_export_contract.json",stdout);
 const contract=JSON.parse(parent["compile_source/first_compile_contract.json"]);
 Object.assign(contract,{status:cfg.plan_status,source_boundary_commit:cfg.source_commit,source_sha256:data.source_pin.sha256,source_bytes:data.source_pin.bytes,source_review_sha256:getpin("compile_source/independent_source_API_review.json").sha256,source_review_status:cfg.current_source_API_status,harness_sha256:getpin("compile_source/harness/compile_new_module.py").sha256,execution_inputs_sha256:getpin("compile_source/harness/execution_inputs.json").sha256,inventory_sha256:getpin("compile_source/harness/import_inventory.json").sha256,endpoint_plan_sha256:getpin("compile_source/harness/endpoint_plan.json").sha256,requirements_sha256:getpin("requirements.json").sha256,protected_paths:data.counts.protected_paths,prospective_compile_protection_entries:data.counts.compile_protections,Root_source_API_commit:cfg.Root_API_commit,Root_source_API_review_sha256:getpin("reference/current_Root_source_API_review.json").sha256,prior_failed_source_compiler_calls:1,prior_failed_source_original_closed:true,material_source_repair:true,current_repaired_source_compiler_calls:0,prior_failure_verification_sha256:getpin("reference/prior_failure_verification.json").sha256});
 put("compile_source/first_compile_contract.json",contract);
 edit("install_new_source.py",replace=>{
  replace(oldCfg.runtime,cfg.runtime,1);
  replace(H.pinText(parent["compile_source/first_compile_contract.json"]).sha256,getpin("compile_source/first_compile_contract.json").sha256,1);
  replace("BOUND_SOURCE_API_FIRST_COMPILE_PENDING_ACTIVATION",cfg.plan_status,1);
  replace(oldCfg.source_commit,cfg.source_commit,1);
  replace("PASS_CANDIDATE110_SEVEN_CELL_OBSTRUCTION_SOURCE_API",cfg.current_source_API_status,1);
  replace("contract['protected_paths']==35","contract['protected_paths']==44",1);
  replace(JSON.parse(parent["plan.json"]).source_sha256,data.source_pin.sha256,1);
 });
 const plan=JSON.parse(parent["plan.json"]),oldPlan=JSON.parse(parent["plan.json"]);
 Object.assign(plan,{schema:"p196-candidate110-seven-cell-term-split-repair1-first-compile-plan-v1",status:cfg.plan_status,branch:cfg.branch,workflow_path:cfg.workflow,workflow_sha256:getpin("workflow.yml.draft").sha256,package:cfg.prefix,parent_source_prefix:cfg.source_prefix,compile_preparation_commit:cfg.source_commit,parent_source_inventory_sha256:getpin("history/parent_source_inventory.json").sha256,parent_source_files:data.counts.source_files,source_sha256:data.source_pin.sha256,source_bytes:data.source_pin.bytes,source_api_review_sha256:getpin("compile_source/independent_source_API_review.json").sha256,source_preparation_review_sha256:getpin("compile_source/independent_source_API_review.json").sha256,harness_sha256:getpin("compile_source/harness/compile_new_module.py").sha256,execution_inputs_sha256:getpin("compile_source/harness/execution_inputs.json").sha256,inventory_sha256:getpin("compile_source/harness/import_inventory.json").sha256,endpoint_plan_sha256:getpin("compile_source/harness/endpoint_plan.json").sha256,compile_contract_sha256:getpin("compile_source/first_compile_contract.json").sha256,dependency_guard_sha256:getpin("require_actual_dependencies.py").sha256,dependency_binding_sha256:getpin("dependency_binding.json").sha256,acceptance_contracts_sha256:getpin("acceptance_contracts.json").sha256,requirements_sha256:getpin("requirements.json").sha256,restorer_sha256:getpin("restore_inputs.py").sha256,installer_sha256:getpin("install_new_source.py").sha256,protected_paths:data.counts.protected_paths,distinct_payloads:data.counts.locators,prospective_compile_protection_entries:data.counts.compile_protections,required_review_status:cfg.required_ops_status,required_compile_review_status:cfg.required_compile_status,required_decoder_review_status:cfg.required_decoder_status,dispatch_schema:"p196-candidate110-seven-cell-term-split-repair1-compile-dispatch-v1",operations_parent_commit:cfg.donor_commit,operations_parent_review_sha256:H.pinText(input.parent_operations_review).sha256,operations_parent_review_commit:cfg.donor_operations_peer_commit,operations_parent_review:{path:"reference/accepted_donor_operations_review.json",bytes:H.pinText(input.parent_operations_review).bytes,sha256:H.pinText(input.parent_operations_review).sha256},accepted_import_source_inventory_sha256:getpin("reference/accepted_source_inventory.json").sha256,checkout_payload_index_sha256:getpin("checkout_payload_index.json").sha256,checkout_transport_contract_sha256:getpin("checkout_transport_contract.json").sha256,checkout_payload_tree:data.counts.checkout_tree,checkout_payload_count:data.counts.checkout_payloads,checkout_payload_bytes:data.counts.checkout_total_bytes,checkout_maximum_payload_bytes:data.counts.checkout_maximum_bytes,checkout_original_records_unchanged:true,source_api_review_commit:cfg.peer_API_commit,Root_source_API_commit:cfg.Root_API_commit,Root_source_api_review_sha256:getpin("reference/current_Root_source_API_review.json").sha256,decoder_function_name:cfg.decoder_function,decoder_sha256:getpin("decoder/decode_owned_original.js").sha256,decoder_contract_sha256:getpin("decoder/new_source_contract.json").sha256,decoder_role_projection_sha256:getpin("decoder/role_projection.json").sha256,stdout_export_contract_sha256:getpin("stdout_export_contract.json").sha256,producer_sha256:getpin("print_retained_diagnostics.py").sha256});
 plan.compiler_command=oldPlan.compiler_command.map(x=>x.split(oldCfg.runtime).join(cfg.runtime));
 plan.compile_source_files=oldPlan.compile_source_files.map(x=>({path:x.path,...(()=>{const p=getpin("compile_source/"+x.path);return{sha256:p.sha256,bytes:p.bytes};})()}));
 plan.stdout_diagnostic={...oldPlan.stdout_diagnostic,schema:cfg.protocol,sha256:getpin("print_retained_diagnostics.py").sha256};
 plan.owned_stdout_decoder={...withgit("decoder/decode_owned_original.js"),function_name:cfg.decoder_function};
 plan.source_preparation_review_role="Exact current material term-split repair API and Root adoption, preserving all thirteen accepted imports";
 plan.prior_failed_original={verification_commit:cfg.failure_verification_commit,verification:withgit("reference/prior_failure_verification.json"),source_commit:cfg.prior_actual_source,run_id:cfg.prior_run_id,job_id:cfg.prior_job_id,attempt:1,compiler_status:"COMPILER_ERROR",source_sha256:oldPlan.source_sha256,source_bytes:oldPlan.source_bytes,target_compiler_calls:1,object:null,accepted_endpoints:0,original_requests:1,decoder_invocations:1,archive_requests:0,permanently_closed:true};
 plan.material_source_repair=true;plan.prior_protected_paths_preserved=35;plan.prior_payload_locators_preserved=35;plan.new_current_evidence_paths=data.counts.new_evidence_paths;
 plan.target_source_unchanged=true;plan.target_source_unchanged_relative_to="Current accepted term-split repair source, not the prior failed source";
 plan.current_repaired_source_compiler_calls=0;
 put("plan.json",plan);
 edit("run_first_compile.py",replace=>{
  replace(oldCfg.runtime,cfg.runtime);
  replace("/tmp/p196_candidate110_seven_cell_first_compile_staging",cfg.staging,1);
  replace(H.pinText(parent["plan.json"]).sha256,getpin("plan.json").sha256,1);
  replace("PROTECTED_COUNT = int('35')","PROTECTED_COUNT = int('44')",1);
  replace("len(parent_inventory['files']) == 6","len(parent_inventory['files']) == 5",1);
  replace("'All six unchanged reviewed SevenCell source/API preparation files'","'All five unchanged reviewed SevenCell repair source/API preparation files'",1);
  replace("plan['source_sha256'], 3410","plan['source_sha256'], 4184",2);
  replace("BOUND_SOURCE_API_FIRST_COMPILE_PENDING_ACTIVATION",cfg.plan_status,1);
  replace("'SOURCE_ONLY_PREPARATION_HISTORY_PRESERVED'","'FAILED_ORIGINAL_AND_MATERIAL_REPAIR_HISTORY_PRESERVED'",1);
 });
 const intake=JSON.parse(parent["original_intake_binding_contract.json"]);
 Object.assign(intake,{schema:"p196-candidate110-seven-cell-term-split-repair1-original-intake-contract-v1",branch:cfg.branch,workflow_path:cfg.workflow,reviewed_source_commit:cfg.source_commit,source:desc("compile_source/Candidate110SevenCellObstruction.lean.txt"),plan:desc("plan.json"),coordinator:desc("run_first_compile.py"),producer:desc("print_retained_diagnostics.py"),decoder:{...desc("decoder/decode_owned_original.js"),function_name:cfg.decoder_function},decoder_contract:desc("decoder/new_source_contract.json"),fixed_role_projection:desc("decoder/role_projection.json"),required_source_review_status:cfg.required_decoder_status,prior_failed_original:plan.prior_failed_original,prior_original_must_never_be_reopened:true});
 put("original_intake_binding_contract.json",intake);
 eq("installer_contract_literal",out["install_new_source.py"].includes(getpin("compile_source/first_compile_contract.json").sha256),true);
 eq("coordinator_plan_literal",out["run_first_compile.py"].includes(getpin("plan.json").sha256),true);
 eq("current_source_preserved",data.source_pin.sha256,"db462d5fa87aa9e46b2c65247596379ba3432a0a0abef95ceb1841708639b455");
 eq("single_compiler_limit",plan.hosted_target_compile_limit,1);
 eq("resource_contract",[plan.first_timeout_seconds,plan.address_space_limit_bytes,plan.lean_threads,plan.stack_kib],[60,8589934592,1,262144]);
 eq("official_pending",[plan.official_replays,plan.fresh_imported_axiom_audits,plan.full_kernel_acceptance],[0,0,false]);
 eq("actual_tuple_null",[plan.first_compile_run_id,plan.first_compile_job_id,plan.first_compile_source_commit,plan.actual_compile_receipt,plan.actual_object],[null,null,null,null,null]);
 return {out,pins,checks,derivations,plan,contract,decoder_contract:decoderContract,stdout_contract:stdout,intake};
}
return constructSevenCellRepair1ProgramsC;