return function buildExistingPoolCheckout(B,S,C,index,httpFailure,H,derive) {
  const output={},derivations={},changesByProgram={};
  const clone=x=>JSON.parse(JSON.stringify(x));
  const put=(path,value)=>{const raw=typeof value==="string"?value:H.json(value);output[path]={raw,id:H.identity(raw)};return output[path];};
  const rewrite=(path,parent,changes)=>{
    let running=parent;const prepared=[];
    for(const c of changes){if(!c.old_text)throw Error("Empty replacement "+path);const n=running.split(c.old_text).length-1;if(n===0)throw Error("Missing replacement "+path+" "+c.label);prepared.push({...c,expected_count:n});running=running.split(c.old_text).join(c.new_text);}
    const result=derive(parent,prepared,H);put(path,result.text);derivations[path]=result.derivation;changesByProgram[path]=prepared;return output[path];
  };
  const one=(label,a,b)=>({label,old_text:a,new_text:b});
  const section=(s,a,b)=>{const i=s.indexOf(a),j=s.indexOf(b,i+a.length);if(i<0||j<0)throw Error("Missing source section");return s.slice(i,j);};
  const baselineReq=JSON.parse(B["requirements.json"].raw),baselineInputs=JSON.parse(B["compile_source/harness/execution_inputs.json"].raw),oldPlan=JSON.parse(B["plan.json"].raw);
  const reviewSha=oldPlan.source_api_review_sha256;
  const oldReview=baselineReq.destinations.find(r=>r.path===C.root+"/"+C.oldD+"/source_api_review.json");
  if(!oldReview||oldReview.sha256!==reviewSha||oldReview.bytes!==6044)throw Error("Exact original review alias");
  const alias={...oldReview,path:C.root+"/"+C.D+"/source_api_review.json"};
  const req=clone(baselineReq);
  if(req.destinations.some(r=>r.path===alias.path))throw Error("New review path already exists");
  req.destinations.push(alias);
  req.required_paths=req.destinations.length;
  req.required_bytes+=alias.bytes;
  req.new_runtime_destination=C.root+"/"+C.D+"/hosted_runtime";
  req.parent_requirements_sha256=B["requirements.json"].id.sha256;
  req.original_2355_destinations_and_1384_payloads_unchanged=true;
  req.explicit_new_source_review_aliases=[alias];
  req.checkout_payload_index_sha256=index.id.sha256;
  req.checkout_payload_tree=C.bundleTree;
  req.checkout_payload_transport="EXACT_IMMUTABLE_REPOSITORY_CHECKOUT_NO_API_PAYLOAD_FETCH";
  req.git_payload_http_requests=0;
  req.network_payload_fallback=false;
  put("requirements.json",req);
  const inputs=clone(baselineInputs);
  const oldInput=inputs.protected_files.find(r=>r.path===oldReview.path);
  if(!oldInput||oldInput.sha256!==reviewSha||oldInput.bytes!==6044)throw Error("Original protected review row");
  inputs.protected_files.push({...oldInput,path:alias.path});
  inputs.requirements_sha256=output["requirements.json"].id.sha256;
  inputs.original_2355_protected_rows_unchanged=true;
  inputs.original_preflight_failure_sha256=httpFailure.id.sha256;
  put("compile_source/harness/execution_inputs.json",inputs);
  rewrite("compile_source/harness/compile_new_module.py",B["compile_source/harness/compile_new_module.py"].raw,[
    one("Fresh compile workspace",C.oldD,C.D),
    one("Fresh compiler staging",C.oldStaging,C.staging),
    one("Bind actual execution input bytes, repairing inherited stale literal","ba315641962799f2a3aad3471c1f564ec5c1e5d9de81028f6d44fb8709d7a127",output["compile_source/harness/execution_inputs.json"].id.sha256)
  ]);
  const contract=JSON.parse(B["compile_source/first_compile_contract.json"].raw);
  contract.harness_sha256=output["compile_source/harness/compile_new_module.py"].id.sha256;
  contract.execution_inputs_sha256=output["compile_source/harness/execution_inputs.json"].id.sha256;
  contract.protected_paths=req.required_paths;
  contract.new_source_review_copies=2;
  contract.command=contract.command.map(s=>typeof s==="string"?s.split(C.oldD).join(C.D):s);
  contract.original_2355_protected_rows_unchanged=true;
  contract.prior_preflight_failure_sha256=httpFailure.id.sha256;
  contract.checkout_payload_index_sha256=index.id.sha256;
  put("compile_source/first_compile_contract.json",contract);
  rewrite("install_new_source.py",B["install_new_source.py"].raw,[
    one("Fresh installation workspace",C.oldD,C.D),
    one("Current compile contract digest",oldPlan.compile_contract_sha256,output["compile_source/first_compile_contract.json"].id.sha256),
    one("Original protections plus separate review alias","contract['protected_paths']==2355","contract['protected_paths']==2356")
  ]);
  const oldReviewBlock="    add_protected(protected, {\n        str(ROOT / '"+C.oldD+"/source_api_review.json'): SOURCE_REVIEW_SHA})";
  rewrite("require_actual_dependencies.py",B["require_actual_dependencies.py"].raw,[
    one("Preserve original union and add exactly the new review alias",oldReviewBlock,oldReviewBlock+"\n    add_protected(protected, {\n        str(ROOT / '"+C.D+"/source_api_review.json'): SOURCE_REVIEW_SHA})"),
    one("Exact extended protected count","plan['protected_paths'] == 2355","plan['protected_paths'] == 2356")
  ]);
  const sharedCheckout=section(S["restore_inputs.py"].raw,"    def bind_checkout_inputs","    def stream_file");
  let checkout=sharedCheckout;
  for(const [a,b] of [
    ["p196-original-numeric-extension-checkout-payload-index-v1","p196-existing-pool-key-bridge-checkout-payload-index-v1"],
    ["1953",String(C.bundleCount)],["167102941",String(C.bundleBytes)],["8313348",String(C.bundleMaximum)]
  ]) checkout=checkout.split(a).join(b);
  const oldTransport=section(B["restore_inputs.py"].raw,"    def blob_response(","    def stream_file");
  rewrite("restore_inputs.py",B["restore_inputs.py"].raw,[
    one("Fresh restoration workspace and runtime",C.oldD,C.D),
    one("Fresh restoration state",C.oldState,C.state),
    one("Current complete requirements digest",oldPlan.requirements_sha256,output["requirements.json"].id.sha256),
    one("Bind immutable checkout index and exact original bundle tree","\nDOWNLOADER_SHA =","\nCHECKOUT_INDEX_SHA = '"+index.id.sha256+"'\nCHECKOUT_INDEX_BYTES = "+index.id.bytes+"\nCHECKOUT_TREE = '"+C.bundleTree+"'\nORIGINAL_REQUIREMENTS_SHA = '"+B["requirements.json"].id.sha256+"'\nDOWNLOADER_SHA ="),
    one("Replace API payload transport by exact checked immutable checkout",oldTransport,checkout),
    one("Retained original paths plus source review alias","requirements['required_paths'] == int('2355')","requirements['required_paths'] == int('2356')"),
    one("Validate complete checkout before any restoration","    try:\n        restorer.download_artifacts()","    try:\n        restorer.bind_checkout_inputs()\n        restorer.download_artifacts()"),
    one("One local copy attempt without fallback","'git_blob_transport_maximum_attempts': 3","'git_blob_transport_maximum_attempts': 1")
  ]);
  rewrite("print_retained_diagnostics.py",B["print_retained_diagnostics.py"].raw,[
    one("Exact new immutable checkout prefix",C.basePrefix,C.prefix),
    one("Fresh original workspace",C.oldD,C.D),
    one("Fresh diagnostic state",C.oldState,C.state),
    one("Fresh original compiler staging",C.oldStaging,C.staging),
    one("Distinct original protocol",oldPlan.stdout_diagnostic.schema,C.protocol)
  ]);
  rewrite("workflow.yml.draft",B["workflow.yml.draft"].raw,[
    one("Fresh owned workflow name","ExistingPoolKeyBridge changed-source congruence repair1 compile","ExistingPoolKeyBridge reviewed checkout congruence repair1 compile"),
    one("Fresh owned branch",oldPlan.branch,C.branch),
    one("Fresh owned workflow and concurrency slug","research-41ada-profile-existing-pool-key-bridge-compile-repair1","research-41ada-profile-existing-pool-key-bridge-repair1-checkout-compile"),
    one("Fresh immutable package",C.basePrefix,C.prefix),
    one("Fresh runtime and result roots",C.oldD,C.D),
    one("Fresh compiler staging",C.oldStaging,C.staging),
    one("Fresh complete original artifact name","p196-profile-existing-pool-key-bridge-compile-repair1-","p196-profile-existing-pool-key-bridge-repair1-checkout-compile-")
  ]);
  const plan=clone(oldPlan);
  plan.schema="p196-profile-existing-pool-key-bridge-hosted-congruence-repair1-checkout-compile-plan-v1";
  plan.status="BOUND_CHANGED_SOURCE_CONGRUENCE_REPAIR1_CHECKOUT_COMPILE_PENDING_ACTIVATION";
  plan.branch=C.branch;plan.workflow_path=C.workflow;plan.package=C.prefix;
  for(const [key,path] of Object.entries({
    workflow_sha256:"workflow.yml.draft",harness_sha256:"compile_source/harness/compile_new_module.py",
    execution_inputs_sha256:"compile_source/harness/execution_inputs.json",
    compile_contract_sha256:"compile_source/first_compile_contract.json",
    dependency_guard_sha256:"require_actual_dependencies.py",requirements_sha256:"requirements.json",
    restorer_sha256:"restore_inputs.py",installer_sha256:"install_new_source.py"
  }))plan[key]=output[path].id.sha256;
  plan.compile_source_files=plan.compile_source_files.map(r=>output["compile_source/"+r.path]?{...r,sha256:output["compile_source/"+r.path].id.sha256,bytes:output["compile_source/"+r.path].id.bytes}:r);
  plan.protected_paths=req.required_paths;plan.prospective_compile_protection_entries=req.required_paths+1;
  plan.compiler_command=clone(contract.command);
  plan.required_review_status="PASS_PROFILE_EXISTING_POOL_KEY_BRIDGE_HOSTED_CONGRUENCE_REPAIR1_CHECKOUT_COMPILE_PACKET";
  plan.dispatch_schema="p196-profile-existing-pool-key-bridge-hosted-congruence-repair1-checkout-compile-dispatch-v1";
  plan.stdout_diagnostic={...plan.stdout_diagnostic,schema:C.protocol,sha256:output["print_retained_diagnostics.py"].id.sha256};
  plan.source_review_paths=2;
  plan.bounded_blob_transport={source:"EXACT_IMMUTABLE_REPOSITORY_CHECKOUT",maximum_attempts:1,http_requests:0,http_retries:0,network_fallback:false,trace:"git_blob_transport_attempts.log"};
  plan.operations_parent_commit=C.baseCommit;
  plan.operations_parent_review_commit="645b2b05e5742962329701869a812a8271c9ec6e";
  plan.operations_parent_review_sha256="6536af5da5fc0d93158e1ffb0116493b2751ccab3a1c2cc2e9f97efc6afa1736";
  plan.shared_transport_commit=C.sharedCommit;
  plan.shared_transport_restorer_sha256=S["restore_inputs.py"].id.sha256;
  plan.shared_transport_coordinator_sha256=S["run_first_compile.py"].id.sha256;
  plan.shared_transport_review_commit="e25dd1eaeb367f7dc3da671a38da5d1d1c3d9c22";
  plan.shared_transport_review_sha256="b0d356da8a273f110a3fbb8b004c245fbe81919036c58b04083072a8de5d3e40";
  plan.original_protected_paths_preserved=2355;plan.original_payload_locators_preserved=1384;
  plan.checkout_payload_index={path:"checkout_payload_index.json",...index.id,git_tree:C.bundleTree,entries:C.bundleCount,total_bytes:C.bundleBytes,maximum_bytes:C.bundleMaximum};
  plan.current_source_first_compilation_pending=true;
  plan.prior_transport_attempt={commit:C.failureCommit,source_commit:"d6796d2ddae5abaf6acfdb31abbed2a39160305d",run_id:51885548531,job_id:160414761294,attempt:1,verification:{path:"reference/prior_transport_failure.json",...httpFailure.id},target_compiler_calls:0,restoration_calls:0,original_intake_closed:true,original_artifact_reads:0,http_403_cause:"UNKNOWN"};
  plan.provider_identity_api_gates_unchanged=true;
  plan.workflow_permissions_unchanged={contents:"read",actions:"read"};
  plan.http_failure_metadata={relative_endpoint:true,numeric_headers:["X-RateLimit-Limit","X-RateLimit-Remaining","X-RateLimit-Used","X-RateLimit-Reset","Retry-After"],maximum_error_json_bytes:4096,maximum_redacted_message_characters:500,additional_requests:0,retries:0,fallback:false};
  plan.inherited_harness_input_digest_repaired={original_literal:"ba315641962799f2a3aad3471c1f564ec5c1e5d9de81028f6d44fb8709d7a127",original_plan_actual_input_sha256:oldPlan.execution_inputs_sha256,current:output["compile_source/harness/execution_inputs.json"].id.sha256,mathematics_changed:false};
  put("plan.json",plan);
  return {output,derivations,changesByProgram,requirements:req,inputs,contract,plan,sharedCheckout,adaptedCheckout:checkout};
};