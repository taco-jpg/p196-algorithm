function renderRankExactnessHosted(bound, source, reviews, sha256, byteLength) {
  "use strict";
  const need=(ok,message)=>{if(!ok)throw Error(message);};
  const copy=x=>JSON.parse(JSON.stringify(x));
  const dump=x=>JSON.stringify(x,null,2)+"\n";
  const fixed={"templates/run_first_compile.py.template":"3431815ea6ef8773d12b2f48c9bdafc4d5c39c5e1958c24dd6d65f163e6c92ba","templates/install_new_source.py.template":"b767d1b006d97e4ab5616dc9447553c456c510c3fbaeaa9cf441a3cc9f66a73c","templates/restore_inputs.py.template":"916680cd144e1888d7b6b61efb975300fdfd49704c91d5a5bad647580c927732","require_actual_dependencies.py":"f80430b5483f9fbcc236897354e8903ef8066f418dc54eb2126232a1fe2e3039","workflow.yml.draft":"ae7a54514ccbbf073de07bb8f2b262e4305ad0f214740098549466f83313f58f","print_retained_diagnostics.py":"e254b2ded237da347985a78554834a237064b86220f782227d8508360aa6cdee","helpers/download_bootstrap_artifacts.py":"849c5af056ea3109434e10fc860ef4ce307191a27b0fc57034136f3a75a3955a","helpers/restore_runtime_portable.py":"2f981499b888b7aa2e7ba33260f1bd1dc626c5e4688132e196874bc72ee4377b"};
  need(bound.status==="ACTUAL_DEPENDENCIES_BOUND_SOURCE_ONLY_NO_COMPILER"&&bound.accepted_dependencies===81&&bound.target_closure===82&&bound.actual_target_calls===0&&bound.proof_calls===0,"Genuine dependency-only binding required");
  need(Number.isSafeInteger(bound.protected_paths)&&bound.protected_paths>=832&&Number.isSafeInteger(bound.distinct_payloads)&&bound.distinct_payloads>=542,"Actual complete restoration counts");
  for(const[path,hash]of Object.entries(fixed))need(typeof source[path]==="string"&&sha256(source[path])===hash,"Exact reviewed hosted source "+path);
  const files={...source,...bound.files}, substitutions=[];
  function render(path,output,values) {
    let raw=source[path];need(typeof raw==="string","Original template required");
    for(const[token,value,expected]of values) {
      const text=String(value),positions=[];for(let at=0;;){const pos=raw.indexOf(token,at);if(pos<0)break;positions.push(pos);at=pos+token.length;}
      need(positions.length===expected,"Exact literal binding multiplicity "+token);
      const before=raw;raw=raw.split(token).join(text);
      substitutions.push({template:path,output,token,value:text,occurrences:expected,positions,result_positions:positions.map((p,i)=>p+i*(text.length-token.length)),before_sha256:sha256(before),after_sha256:sha256(raw)});
    }
    need(!/__EXACTNESS_[A-Z_]+__/.test(raw),"No unresolved executable literal");
    let restored=raw;
    for(const edit of substitutions.filter(x=>x.output===output).reverse())for(const pos of [...edit.result_positions].reverse()){need(restored.slice(pos,pos+edit.value.length)===edit.value,"Exact bound literal inverse");restored=restored.slice(0,pos)+edit.token+restored.slice(pos+edit.value.length);}
    need(restored===source[path],"Full original template restored");
    files[output]=raw;
    return raw;
  }
  const inventory=JSON.parse(files["compile_source/harness/import_inventory.json"]),inputs=JSON.parse(files["compile_source/harness/execution_inputs.json"]),endpoint=JSON.parse(files["compile_source/harness/endpoint_plan.json"]),requirements=JSON.parse(files["requirements.json"]);
  need(inventory.modules.length===81&&inventory.accepted_dependency_modules===81&&inventory.prospective_total_module_closure===82&&inputs.protected_files.length===bound.protected_paths,"Exact composition import/input scope");
  need(requirements.required_paths===bound.protected_paths&&requirements.distinct_payloads===bound.distinct_payloads&&requirements.execution_inputs_sha256===sha256(files["compile_source/harness/execution_inputs.json"]),"Actual restoration and input linkage");
  const reviewRoles=["compile_boundary","hosted_source"],reviewPins={};
  for(const role of reviewRoles) {
    const row=reviews?.[role]??null;
    if(row===null){reviewPins[role]=null;continue;}
    need(typeof row.raw==="string"&&/^[a-f0-9]{40}$/.test(row.git_blob)&&/^[a-f0-9]{40}$/.test(row.commit)&&sha256(row.raw)===row.sha256&&byteLength(row.raw)===row.bytes,"Actual independent operations review bytes");
    const data=JSON.parse(row.raw);
    need(typeof data.status==="string"&&data.status.startsWith("PASS_")&&data.module===inventory.module,"Exact independently reviewed module");
    const path="reviews/independent_"+role+".json";files[path]=row.raw;
    reviewPins[role]={path,sha256:row.sha256,git_blob:row.git_blob,commit:row.commit,bytes:row.bytes};
  }
  const reviewBound=reviewRoles.every(role=>reviewPins[role]!==null);
  const contract={
    schema:"p196-rank-exactness-new-compile-contract-v1",
    status:"BOUND_ACTUAL_RANK_EXACTNESS_FIRST_COMPILE",
    source_boundary_commit:"b2952f6b094cbcb664748fc3697ee4d61c8b8204",
    module:inventory.module,source_sha256:inventory.source_sha256,source_bytes:3987,
    source_review_sha256:"a492e463e4cb62a82aee8958b38bcd1e0c19b70fd211dc8a8d36e6f559187844",
    harness_sha256:sha256(files["compile_source/harness/compile_new_module.py"]),
    execution_inputs_sha256:sha256(files["compile_source/harness/execution_inputs.json"]),
    inventory_sha256:sha256(files["compile_source/harness/import_inventory.json"]),
    endpoint_plan_sha256:sha256(files["compile_source/harness/endpoint_plan.json"]),
    protected_paths:bound.protected_paths,accepted_dependencies:81,target_closure:82,
    official_dependency_acceptance:bound.declarations,
    independent_compile_boundary_review:reviewPins.compile_boundary,
    actual_new_target_compiler_calls:0,actual_new_target_object:null
  };
  files["compile_source/first_compile_contract.json"]=dump(contract);
  render("templates/restore_inputs.py.template","restore_inputs.py",[
    ["__EXACTNESS_REQUIREMENTS_SHA256__",sha256(files["requirements.json"]),1],
    ["__EXACTNESS_PROTECTED_PATH_COUNT__",bound.protected_paths,2],
    ["__EXACTNESS_DISTINCT_PAYLOAD_COUNT__",bound.distinct_payloads,1]
  ]);
  render("templates/install_new_source.py.template","install_new_source.py",[
    ["__EXACTNESS_COMPILE_CONTRACT_SHA256__",sha256(files["compile_source/first_compile_contract.json"]),1]
  ]);
  const compileFiles=Object.keys(files).filter(p=>p.startsWith("compile_source/")).sort().map(path=>({path:path.slice("compile_source/".length),sha256:sha256(files[path]),bytes:byteLength(files[path])}));
  need(compileFiles.length===7,"Exact seven compile source files");
  const plan={
    schema:"p196-profile-rank-exactness-hosted-first-compile-plan-v1",
    status:reviewBound?"BOUND_ACTUAL_RANK_EXACTNESS_FIRST_COMPILE_PENDING_ACTIVATION":"UNBOUND_INDEPENDENT_OPERATIONS_REVIEWS",
    repository:"taco-jpg/p196-algorithm",
    branch:"research/41ada-profile-rank-exactness-first-compile",
    workflow_path:".github/workflows/research-41ada-profile-rank-exactness-first-compile.yml",
    workflow_sha256:sha256(files["workflow.yml.draft"]),
    package:"reproduction/actual196_profile_rank_exactness_41ada/hosted_first_compile",
    parent_source_prefix:"reproduction/actual196_profile_rank_exactness_41ada/first_compile_preparation",
    compile_preparation_commit:"b2952f6b094cbcb664748fc3697ee4d61c8b8204",
    parent_source_inventory_sha256:sha256(files["history/parent_source_inventory.json"]),
    parent_source_files:24,module:inventory.module,module_count:1,endpoint_count:3,
    endpoints:endpoint.endpoints.map(x=>endpoint.namespace+"."+x),
    source_sha256:inventory.source_sha256,source_bytes:3987,
    source_api_review_sha256:contract.source_review_sha256,
    source_preparation_review_sha256:"bcd626a115dea94fb7e86f09eb06eb3e7361ea75d2687327009d78b683cb8c95",
    harness_sha256:contract.harness_sha256,execution_inputs_sha256:contract.execution_inputs_sha256,
    inventory_sha256:contract.inventory_sha256,endpoint_plan_sha256:contract.endpoint_plan_sha256,
    compile_contract_sha256:sha256(files["compile_source/first_compile_contract.json"]),
    dependency_guard_sha256:sha256(files["require_actual_dependencies.py"]),
    dependency_binding_sha256:sha256(files["dependency_binding.json"]),
    acceptance_contracts_sha256:sha256(files["acceptance_contracts.json"]),
    requirements_sha256:sha256(files["requirements.json"]),
    restorer_sha256:sha256(files["restore_inputs.py"]),installer_sha256:sha256(files["install_new_source.py"]),
    runtime_restorer_sha256:sha256(files["helpers/restore_runtime_portable.py"]),
    artifact_downloader_sha256:sha256(files["helpers/download_bootstrap_artifacts.py"]),
    compile_source_files:compileFiles,accepted_dependencies:81,target_closure:82,
    protected_paths:bound.protected_paths,distinct_payloads:bound.distinct_payloads,
    prospective_compile_protection_entries:bound.protected_paths+1,runtime:copy(requirements.runtime),
    compiler_command:["python3","-B","profile_rank_exactness/first_compile/harness/compile_new_module.py",inventory.module,"--group","ProfileRankExactness","--seconds","60","--stack-kib","262144"],
    first_timeout_seconds:60,per_attempt_maximum_seconds:1200,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,
    required_review_status:"PASS_PROFILE_RANK_EXACTNESS_HOSTED_FIRST_COMPILE_PACKET",
    dispatch_schema:"p196-profile-rank-exactness-hosted-first-compile-dispatch-v1",
    independent_compile_boundary_review:reviewPins.compile_boundary,independent_hosted_source_review:reviewPins.hosted_source,
    original_local_installation_completion:"NO_TARGET_INSTALLATION_RECORDED",original_local_compiler_command_dispatched:false,
    original_local_compiler_calls:0,original_local_checker_calls:0,original_local_replay_helper_calls:0,
    hosted_target_compile_limit:1,old_import_compiles:0,old_proof_replays:0,official_replays:0,fresh_imported_axiom_audits:0,solver_calls:0,native_queries:0,
    success_status:"COMPILED_ONLY_OFFICIAL_PENDING",full_kernel_acceptance:false,artifact_retention_days:30,always_preserve_original_stage:true,
    first_compile_run_id:null,first_compile_job_id:null,first_compile_source_commit:null,first_compile_artifact_id:null,
    actual_compile_receipt:null,actual_object:null,actual_compiled_only_report:null,independent_hosted_review_sha256:null,
    stdout_diagnostic:{schema:"p196-rank-exactness-owned-original-stage-stdout-v1",source:"print_retained_diagnostics.py",sha256:sha256(files["print_retained_diagnostics.py"]),maximum_file_bytes:2097152,maximum_total_bytes:8388608,fixed_paths:23,chunk_bytes:3072,existing_files_only:true,no_network:true,no_git_writes:true,no_proof_calls:true,always_upload_unchanged:true},
    P196:"UNRESOLVED"
  };
  need(plan.endpoints.length===3&&plan.endpoints.every(x=>x.includes(".RankExactness.")),"Only three composition endpoints");
  files["plan.json"]=dump(plan);
  render("templates/run_first_compile.py.template","run_first_compile.py",[
    ["__EXACTNESS_HOSTED_PLAN_SHA256__",sha256(files["plan.json"]),1],
    ["__EXACTNESS_PROTECTED_PATH_COUNT__",bound.protected_paths,1]
  ]);
  files["binding/actual_literal_bindings.json"]=dump({
    schema:"p196-rank-exactness-actual-literal-binding-readback-v1",
    status:reviewBound?"ACTUAL_DEPENDENCIES_AND_SOURCE_REVIEWS_BOUND_NO_TARGET_CALL":"ACTUAL_DEPENDENCIES_BOUND_REVIEWS_STILL_UNBOUND",
    actual_dependency_primaries:bound.declarations,substitutions,exact_inverse:true,
    unchanged_mathematical_source:true,source_API_checks_repeated:0,
    target_installations:0,restoration_calls:0,compiler_calls:0,checker_calls:0,official_replays:0,controls:0,native_queries:0,
    first_compile_run_id:null,first_compile_job_id:null,first_compile_artifact_id:null
  });
  delete files["source_manifest.json"];
  files["source_manifest.json"]=dump({schema:"p196-hosted-rank-exactness-source-manifest-v1",status:plan.status,files:Object.keys(files).sort().map(path=>({path,sha256:sha256(files[path]),bytes:byteLength(files[path])}))});
  return {status:plan.status,files,plan_sha256:sha256(files["plan.json"]),coordinator_sha256:sha256(files["run_first_compile.py"]),source_manifest_sha256:sha256(files["source_manifest.json"]),protected_paths:bound.protected_paths,distinct_payloads:bound.distinct_payloads,accepted_dependencies:81,target_closure:82,actual_target_calls:0,proof_calls:0,activations:0};
}
