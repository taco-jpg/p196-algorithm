function compareNN22NilCurrentBindings(s,donor,H,T){
 const records=[],canon=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);
 function eq(name,a,b){records.push({name,pass:canon(a)===canon(b),actual:a,expected:b});}
 function yes(name,v,actual){records.push({name,pass:v===true,actual,expected:true});}
 const c=s.config,f=s.files,p=s.plan,req=s.requirements,fixture=s.fixture;
 const lit=(name,path,text)=>yes(name,s.raw[path].includes(text),{path,required_text:text});
 eq("exact_source_copy",H.pinText(s.raw["compile_source/Candidate110NewNegativeConstraints.lean.txt"]),c.target.source);
 eq("current_source_genuine_change_bytes",c.target.source.bytes,124122);
 yes("current_source_differs_closed_failed_source",c.target.source.sha256!==s.contracts.closed_failed_attempt.failed_source.sha256,c.target.source.sha256);
 eq("current_parent_source_file_count",s.parent_inventory.files.length,4);
 eq("current_parent_source_commit",s.parent_inventory.commit,c.target.source_commit);
 eq("current_parent_source_prefix",s.parent_inventory.prefix,c.target.source_prefix);
 eq("current_plan_parent_file_count",p.parent_source_files,4);
 eq("requirements.current_source",req.compile_preparation_commit,c.target.source_commit);
 eq("requirements.count",req.required_paths,req.destinations.length);
 eq("requirements.unique_paths",new Set(req.destinations.map(x=>x.path)).size,36);
 eq("requirements.payload_count",req.distinct_payloads,Object.keys(req.contents).length);
 eq("requirements.unique_bytes",req.unique_bytes,Object.values(req.contents).reduce((n,x)=>n+x.bytes,0));
 eq("requirements.required_bytes",req.required_bytes,req.destinations.reduce((n,x)=>n+x.bytes,0));
 eq("requirements.accepted_count",req.accepted_dependencies,13);
 eq("requirements.closure_count",req.target_closure,14);
 eq("fixture.current_counts",[fixture.dependency_count,fixture.complete_closure_count,fixture.protected_files.length],[13,14,36]);
 eq("fixture.source",fixture.source_sha256,c.target.source.sha256);
 eq("fixture.requirements_hash",fixture.requirements_sha256,f["requirements.json"].sha256);
 eq("fixture.inventory_hash",fixture.import_inventory_sha256,f["compile_source/harness/import_inventory.json"].sha256);
 const project=x=>({path:x.path,sha256:x.sha256,bytes:x.bytes});
 eq("fixture.exact_requirements_projection",fixture.protected_files.map(project),req.destinations.map(project));
 eq("shape.exact_original_protected_rows",s.official_shape.original_fixed_files,fixture.protected_files);
 eq("shape.counts",[s.official_shape.original_fixed_count,s.official_shape.newly_bound_count,s.official_shape.expected_complete_count],[36,23,59]);
 eq("shape.unique_bound_paths",new Set([...fixture.protected_files,...s.official_shape.newly_bound_paths].map(x=>x.path)).size,59);
 eq("runtime.unchanged_accepted_tool_pins",req.runtime,JSON.parse(donor["requirements.json"]).runtime);
 eq("accepted_import_receipt_unchanged",f["accepted_imports.json"].sha256,H.pinText(donor["accepted_imports.json"]).sha256);
 eq("accepted_thirteen_rows_unchanged",s.inventory.modules,JSON.parse(donor["compile_source/harness/import_inventory.json"]).modules);
 eq("accepted_graph_direct_imports",s.inventory.direct_p196_imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
 eq("accepted_no_pending_imports",s.source_inventory.pending_import_module_count,0);
 eq("current_checkout_count",[s.index.entries.length,s.index.entry_count,s.index.direct_content_rows],[21,21,21]);
 eq("current_checkout_sum",s.index.total_payload_bytes,s.index.entries.reduce((n,x)=>n+x.bytes,0));
 eq("current_checkout_max",s.index.maximum_payload_bytes,Math.max(...s.index.entries.map(x=>x.bytes)));
 eq("current_checkout_origin",s.index.origin_requirements,{path:"requirements.json",bytes:f["requirements.json"].bytes,sha256:f["requirements.json"].sha256});
 const gitContents=Object.values(req.contents).filter(x=>x.kind==="git_blob");
 eq("current_checkout_exact_content_map",s.index.entries,[...gitContents].map(x=>({sha256:x.sha256,git_blob:x.blob,bytes:x.bytes})).sort((a,b)=>a.sha256.localeCompare(b.sha256)));
 for(const row of s.index.entries){
  const a=f["checkout_payloads/"+row.sha256];
  eq("checkout_alias."+row.sha256,a?{sha256:a.sha256,git_blob:a.git_blob,bytes:a.bytes}:null,row);
 }
 eq("checkout_tree",T(s.index.entries.map(x=>({path:x.sha256,mode:"100644",git_blob:x.git_blob})),H).tree,s.index.git_tree);
 eq("checkout_plan_tree",p.checkout_payload_tree,s.index.git_tree);
 eq("checkout_transport_tree",s.transport.checkout.git_tree,s.index.git_tree);
 eq("checkout_plan_count_sum_max",[p.checkout_payload_count,p.checkout_payload_bytes,p.checkout_maximum_payload_bytes],[21,s.index.total_payload_bytes,s.index.maximum_payload_bytes]);
 eq("checkout_transport_counts",[s.transport.current_records.paths,s.transport.current_records.payloads,s.transport.current_records.prospective_compile_protection_entries,s.transport.current_records.prospective_official_protection_entries],[36,36,37,59]);
 for(const key of ["source_api","Root_source_api"]){
  const contract=s.contracts[key],body=JSON.parse(s.raw[contract.actual_review.path]);
  eq(key+".descriptor_keys",Object.keys(contract.actual_review).sort(),["bytes","path","sha256"]);
  eq(key+".raw_descriptor",{bytes:f[contract.actual_review.path].bytes,sha256:f[contract.actual_review.path].sha256},{bytes:contract.actual_review.bytes,sha256:contract.actual_review.sha256});
  for(const [name,value]of Object.entries(contract.required_fields))eq(key+".selector."+name,body[name],value);
 }
 const fail=s.contracts.closed_failed_attempt,failure=JSON.parse(s.raw[fail.record.path]);
 eq("closed_failure_binding_exact",fail,s.binding.closed_failed_attempt);
 eq("closed_failure_descriptor_keys",Object.keys(fail.record).sort(),["bytes","path","sha256"]);
 for(const [name,value]of Object.entries(fail.required_fields))eq("closed_failure.selector."+name,failure[name],value);
 eq("closed_failure_Root_API_link",JSON.parse(s.raw["reference/current_Root_source_API_review.json"]).previous_failure,fail.commit);
 eq("closed_failure_original_decoder_counters",[failure.original_requests,failure.decoder_invocations,failure.archive_requests,failure.accepted_endpoints],[1,1,0,0]);
 eq("compile_contract_counts",[s.compile_contract.accepted_dependencies,s.compile_contract.target_closure,s.compile_contract.protected_paths,s.compile_contract.prospective_compile_protection_entries,s.compile_contract.prospective_official_protection_entries],[13,14,36,37,59]);
 for(const [key,path]of Object.entries(s.plan_digest_paths))eq("plan.digest."+key,p[key],f[path].sha256);
 for(const row of p.compile_source_files){
  const fp=f["compile_source/"+row.path];eq("compile_copy."+row.path,row,{path:row.path,bytes:fp.bytes,sha256:fp.sha256,git_blob:fp.git_blob});
 }
 for(const key of ["harness_sha256","execution_inputs_sha256","inventory_sha256","endpoint_plan_sha256","requirements_sha256","source_sha256","source_bytes"])eq("contract_plan."+key,s.compile_contract[key],p[key]);
 eq("plan.API_commit",p.source_api_review_commit,c.independent_source_API.commit);
 eq("plan.Root_API_commit",p.Root_source_API_commit,c.Root_source_API.commit);
 eq("plan.namespace",c.target.namespace,"Agent104.DFASafety.NativeRefinements.NewNegativeConstraints0001");
 eq("endpoint_plan",s.endpoint.endpoints,c.target.endpoints);
 eq("plan.current_boundaries",[p.protected_paths,p.distinct_payloads,p.prospective_compile_protection_entries,p.prospective_official_protection_entries],[36,36,37,59]);
 eq("plan.proof_limits",[p.first_timeout_seconds,p.official_timeout_per_step,p.address_space_limit_bytes,p.lean_threads,p.stack_kib,p.warning_as_error],[600,180,8589934592,1,262144,true]);
 eq("plan.scheduled_budget",[p.scheduled_proof_stage_budget_seconds,p.per_attempt_maximum_seconds,p.compile_child_outer_timeout_seconds,p.official_child_outer_timeout_seconds],[960,1200,660,420]);
 eq("plan.intended_stages",[p.planned_new_target_compiles,p.planned_same_object_kernel_replays,p.planned_fresh_imported_axiom_audits,p.planned_fresh_endpoint_count],[1,1,1,3]);
 eq("plan.old_and_current_attempts",[p.old_target_attempts,p.current_source_target_attempts,p.old_allowances_reopened],[1,0,false]);
 const literalCases=[
 ["coordinator_plan","run_first_compile.py","PLAN_SHA = '"+f["plan.json"].sha256+"'"],
 ["coordinator_count","run_first_compile.py","PROTECTED_COUNT = int('36')"],
 ["coordinator_source_length","run_first_compile.py","plan['source_bytes'] == 124122"],
 ["coordinator_source_digest","run_first_compile.py","plan['source_sha256'] == '"+c.target.source.sha256+"'"],
 ["coordinator_source_peer","run_first_compile.py","plan['source_api_review_sha256'] == '"+c.independent_source_API.record.sha256+"'"],
 ["coordinator_source_files","run_first_compile.py","len(parent_inventory['files']) == 4"],
 ["coordinator_plan_status","run_first_compile.py","plan['status'] == '"+p.status+"'"],
 ["installer_contract","install_new_source.py","hashlib.sha256(contract_raw).hexdigest()=='"+f["compile_source/first_compile_contract.json"].sha256+"'"],
 ["installer_source","install_new_source.py","contract['source_sha256']=='"+c.target.source.sha256+"'"],
 ["installer_boundary","install_new_source.py","contract['source_boundary_commit']=='"+c.target.source_commit+"'"],
 ["installer_status","install_new_source.py","contract['source_review_status']=='"+s.contracts.source_api.required_status+"'"],
 ["installer_count","install_new_source.py","contract['protected_paths']==36"],
 ["harness_fixture","compile_source/harness/compile_new_module.py",'sha(extra_path)!="'+f["compile_source/harness/execution_inputs.json"].sha256+'"'],
 ["harness_count","compile_source/harness/compile_new_module.py",'if len(rows)!=36 or len({row["path"] for row in rows})!=36:'],
 ["restorer_requirements","restore_inputs.py","REQUIREMENTS_SHA = '"+f["requirements.json"].sha256+"'"],
 ["restorer_origin","restore_inputs.py","ORIGINAL_REQUIREMENTS_SHA = '"+f["requirements.json"].sha256+"'"],
 ["restorer_index","restore_inputs.py","CHECKOUT_INDEX_SHA = '"+f["checkout_payload_index.json"].sha256+"'"],
 ["restorer_index_size","restore_inputs.py","CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].bytes],
 ["restorer_tree","restore_inputs.py","CHECKOUT_TREE = '"+s.index.git_tree+"'"],
 ["restorer_count","restore_inputs.py","len(index['entries']) == 21"],
 ["restorer_total","restore_inputs.py","index['total_payload_bytes'] == "+s.index.total_payload_bytes],
 ["restorer_maximum","restore_inputs.py","index['maximum_payload_bytes'] == "+s.index.maximum_payload_bytes],
 ["official_source","official/run_same_object.py","SOURCE_SHA = '"+c.target.source.sha256+"'"],
 ["official_size","official/run_same_object.py","SOURCE_BYTES = 124122"],
 ["official_helper","official/run_same_object.py","HELPER_SHA = '"+f["official/replay_owned_module.py"].sha256+"'"],
 ["official_original_count","official/run_same_object.py","len(inputs['protected_files']) == int('36')"],
 ["official_compile_count","official/run_same_object.py","len(original) == int('37')"],
 ["official_full_count","official/run_same_object.py","len(before) == int('59')"],
 ["official_success_endpoint_keyword","official/run_same_object.py","fresh_endpoint_audits=3"],
 ["official_status","official/run_same_object.py","'"+p.required_review_status+"'"],
 ["guard_current_peer","require_actual_dependencies.py","'"+s.contracts.source_api.required_status+"'"],
 ["guard_Root_commit_selector","require_actual_dependencies.py","root_review['independent_review_commit']"],
 ["guard_Root_record_selector","require_actual_dependencies.py","root_review['independent_review_record']['sha256']"],
 ["guard_Root_uncompiled_selector","require_actual_dependencies.py","root_review['actual_compile'] is None"],
 ["guard_closed_failure","require_actual_dependencies.py","failed_contract = contracts['closed_failed_attempt']"],
 ["guard_failure_protection","require_actual_dependencies.py","('prior_closed_compiler_failure.json', 'reference/prior_closed_compiler_failure.json')"],
 ["workflow_current_branch","workflow.yml.draft","branches: ["+c.branch+"]"],
 ["workflow_current_package","workflow.yml.draft","PACKAGE: "+c.new_prefix],
 ["workflow_current_source_package","workflow.yml.draft",c.target.source_prefix]
 ];
 literalCases.forEach(x=>lit(...x));
 for(const name of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"]){
  const root=f[name],alias=f["helpers/"+name];eq("required_helper_alias."+name,{bytes:alias.bytes,sha256:alias.sha256,git_blob:alias.git_blob},{bytes:root.bytes,sha256:root.sha256,git_blob:root.git_blob});
  lit("restorer_helper_consumer."+name,"restore_inputs.py","'helpers/"+name+"'");
 }
 eq("current_decoder_roles",s.decoder_contract.roles.length,37);
 eq("current_projection_roles",s.role_projection.roles.length,37);
 eq("current_protocol",[s.decoder_contract.protocol,s.role_projection.protocol,s.stdout_contract.protocol,s.intake_contract.protocol],[c.protocol,c.protocol,c.protocol,c.protocol]);
 eq("current_decoder_function",s.decoder_contract.function_name,c.decoder_function);
 for(const [name,data]of Object.entries({contract:s.decoder_contract,projection:s.role_projection,intake:s.intake_contract})){
  for(const [kind,path]of [["decoder","owned_decoder/decode_owned_original.js"],["producer","print_retained_diagnostics.py"]]){
   const fp=f[path];eq(name+"."+kind,{bytes:data[kind].bytes,sha256:data[kind].sha256,git_blob:data[kind].git_blob},{bytes:fp.bytes,sha256:fp.sha256,git_blob:fp.git_blob});
  }
 }
 eq("current_decoder_bounds",[s.decoder_contract.maximum_original_utf8_bytes,s.decoder_contract.maximum_file_bytes,s.decoder_contract.maximum_total_bytes,s.decoder_contract.chunk_bytes],[67108864,4194304,16777216,3072]);
 eq("current_expected_success_exports",s.intake_contract.expected_success_exports,34);
 eq("current_intake_limits",[s.intake_contract.original_log_request_budget,s.intake_contract.decoder_invocation_budget,s.intake_contract.archive_read_budget],[1,1,0]);
 for(const key of ["actual_source_commit","actual_run_id","actual_job_id","actual_compile_receipt","actual_object","actual_kernel_receipt","actual_axiom_receipt"])eq("future_null."+key,p[key],null);
 const totals={records:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length};
 return {schema:"p196-NN22-final-nil-repair1-new-binding-comparisons-v1",status:totals.failed?"HOLD_CURRENT_BINDING":"PASS_CURRENT_BINDING",totals,records,old_validator_replays:0,subject_or_program_invocations:0,decoder_fixture_or_original_calls:0};
}
return {compareNN22NilCurrentBindings};
