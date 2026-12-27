function buildTerminalOuter(s, donor, currentChecks, supporting, H) {
  const f=s.files,c=s.config,plan=s.plan;
  const put=(path,raw)=>{f[path]={raw,pin:H.pinText(raw),existing:false};};
  const json=(path,o)=>put(path,JSON.stringify(o,null,2)+"\n");
  const loc=path=>({path,...f[path].pin});
  for(let n=1;n<=4;n++)put("construction/stage"+n+".js",supporting.stages[n-1]);
  put("construction/stage5.js",supporting.stage5);
  put("construction/identity_helpers.js",supporting.hashSource);
  put("validation/verify_current_data.js",supporting.currentChecker);
  put("validation/verify_outer_bindings.js",supporting.outerChecker);
  json("validation/current_data_checks.json",currentChecks);
  json("construction/input_inventory.json",{
    schema:"p196.nine_alias_terminal_chain.input_inventory.v1",
    current_source:{commit:c.source_commit,tree:c.source_tree,prefix:c.source_prefix,source:c.source},
    independent_Root_source_API:{commit:c.Root_commit,tree:c.Root_tree,record:c.Root},
    one_independent_record_in_two_declared_roles:true,
    donor:c.reviewed_donor,
    raw_donor_inputs:Object.keys(donor).sort().map(path=>({path,...donor[path].pin})),
    all_old_history:"history/accepted_Collision_source/",
    provider_incidents:"history/provider_transcription_incident.json",
    no_reconstructed_missing_evidence:true,old_checks_replayed:0
  });
  json("metadata/preparation_result.json",{
    schema:"p196.nine_alias_terminal_chain.first_compile.preparation.v1",
    status:"INERT_CURRENT_SOURCE_DATA_COMPLETE_INDEPENDENT_OPERATIONS_REVIEW_PENDING",
    target:c.module,source:c.source,source_commit:c.source_commit,source_API:c.source_API,
    current_new_metadata_checks:{passed:currentChecks.passed,failed:currentChecks.failed,invocations:1},
    exact_program_derivatives:{programs:10,operations:75,substitutions:144,forward_and_inverse:true,programs_evaluated:0},
    accepted_dependency_pairs:13,complete_closure:14,restoration_paths:35,payload_locators:34,
    checkout_payloads:19,checkout_bytes:1230025,checkout_maximum_bytes:800836,
    compile_protections:36,official_protections:58,
    endpoints:c.qualified_endpoints,resource_seconds:{compile:60,kernel:60,fresh_axiom_audit:60},
    address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
    source_status:"UNCOMPILED",subject_calls:0,compiler_calls:0,decoder_calls:0,original_requests:0,
    old_validators_replayed:0,physical_checks_invoked:0,refs_mutated:0,
    P196:"UNRESOLVED"
  });
  const entries=Object.keys(f).sort().map(path=>({path,mode:"100644",...f[path].pin}));
  json("source_manifest.json",{
    schema:"p196-hosted-nine-alias-terminal-chain-0001-source-manifest-v1",
    status:"INERT_FIRST_COMPILE_AND_OFFICIAL_SOURCE_PENDING_INDEPENDENT_REVIEW",
    package:c.package,module:c.module,source:c.source,source_commit:c.source_commit,
    source_API:c.source_API,Root_source_API:c.Root_source_API,source_API_roles_alias_one_exact_Root_record:true,
    accepted_dependencies:13,target_closure:14,
    counts:{restoration_paths:35,payload_locators:34,compile_protections:36,official_protections:58,
      checkout_payloads:19,checkout_bytes:1230025,checkout_maximum_payload_bytes:800836,
      endpoint_count:3,diagnostic_roles:37,dispatch_fields:27,parent_source_files:5},
    files:entries,file_count:entries.length,self_and_two_outer_requests_excluded:true,
    retained_history:{accepted_donor:c.reviewed_donor,complete_accepted_donor_package:"history/accepted_Collision_source/",
      source_API_checks_adopted:29,source_API_roles_counted_once:true,current_checks:loc("validation/current_data_checks.json"),
      current_checks_passed:currentChecks.passed,old_accepted_checks_replayed:0,
      source_derivations:loc("metadata/program_source_derivations.json")},
    source_only:true,execution_authorized:false,target_compiled:false,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,ref_calls:0
  });
  const template=JSON.parse(donor["review_request.json"].raw);
  const overrides={status:c.operations_status,compile_status:c.compile_status,decoder_status:c.decoder_status,
    source_proof_unchanged:true,decoder_source_reviewed:true,diagnostic_role_count:37,decoder_function_name:c.decoder_function,
    maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
    decoder_evaluation_calls:0,kernel_calls:0,producer_calls:0,original_log_reads:0,archive_reads:0,
    plan_sha256:f["plan.json"].pin.sha256,coordinator_sha256:f["run_first_compile.py"].pin.sha256,
    source_manifest_sha256:f["source_manifest.json"].pin.sha256,namespace:c.namespace,compiler_timeout_seconds:60};
  const required={};
  for(const k of Object.keys(template.required_review_fields)){
    const value=Object.prototype.hasOwnProperty.call(overrides,k)?overrides[k]:plan[k];
    if(value===undefined)throw Error("Missing actual current required field: "+k);
    required[k]=value;
  }
  if(Object.keys(required).length!==99)throw Error("Current operations field shape");
  const review={
    schema:"p196-nine-alias-terminal-chain-0001-first-compile-official-source-review-request-v1",
    status:"INERT_CURRENT_SOURCE_PENDING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW",
    package:c.package,repository:"taco-jpg/p196-algorithm",module:c.module,
    source:{commit:c.source_commit,prefix:c.source_prefix,...c.source},
    source_API:c.source_API,Root_source_API:c.Root_source_API,source_API_roles_alias_one_exact_Root_record:true,
    accepted_parent:c.reviewed_donor,source_manifest:loc("source_manifest.json"),plan:loc("plan.json"),
    coordinator:loc("run_first_compile.py"),requirements:loc("requirements.json"),dependency_guard:loc("require_actual_dependencies.py"),
    official_wrapper:loc("official/run_same_object.py"),official_helper:loc("official/replay_owned_module.py"),
    decoder:loc("owned_decoder/decode_owned_original.js"),decoder_contract:loc("owned_decoder/binding_contract.json"),
    exact_derivation:loc("metadata/program_source_derivations.json"),
    current_metadata_comparisons:loc("validation/current_data_checks.json"),current_metadata_checker:loc("validation/verify_current_data.js"),
    current_outer_checker:loc("validation/verify_outer_bindings.js"),
    required_status:c.operations_status,required_compile_status:c.compile_status,required_decoder_status:c.decoder_status,
    required_review_fields_count:99,required_review_fields:required,
    required_reviewed_commit_rule:"Bind the exact final immutable operations commit. Future activation fields remain null.",
    required_typed_values:{integers:"Exact integers; booleans do not satisfy integer fields.",booleans:"Exact JSON booleans.",nulls:"Future actual source, run, job, object and receipts remain null."},
    source_only:true,execution_authorized:false,
    review_scope:[
      "Review only the current ten exact program derivatives and exact current independent Root source/API schema. The accepted generic official helper remains byte-identical.",
      "Bind the unchanged 2006-byte source, three ordered endpoints, direct Core import and 13 accepted pairs / 14 closure.",
      "Check 35 restoration paths with 34 distinct payload locators, 19 checkout payloads, 36 compile and 58 official protection entries. Two source/API destinations intentionally alias the one actual independent Root record.",
      "Require exact parent source inventory and sparse-checkout coverage of all five terminal_chain_source_0001 paths; both top-level bootstrap helper aliases are included.",
      "One future new target compile, one same-object kernel replay and one fresh imported three-endpoint audit; 60/60/60 seconds, 8 GiB, one thread, stack 262144 KiB and fatal warnings.",
      "The seven new checkBadChain edge obligations remain unexecuted. Closed, Safe and the displayed accepted-side premise remain explicit. No original196 reachability, authenticity or invariant-existence claim.",
      "Review the 37-role producer/decoder source binding without evaluation; complete original custody and separate current two-header binding precede Root's sole decoder."
    ],
    excluded:["No subject, runtime, compiler, kernel, producer, decoder, fixture, physical checker, constructor or solver invocation.",
      "No original or archive acquisition, branch/ref mutation or activation.",
      "No accepted source/API or donor validation replay; no P196 resolution claim."],
    author_current_data_checks:{passed:currentChecks.passed,failed:currentChecks.failed,checker_invocations:1,subject_calls:0,old_checks_replayed:0},
    retained_comparisons:{independent_Root_source_API:29,source_API_alias_count_does_not_duplicate_checks:true,
      old_checks_replayed:0,donor_operations:"Accepted Collision operations and genuine Root FULL retained exactly."},
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,
    actual_kernel_receipt:null,actual_axiom_receipt:null,activation_owner:"Root",P196:"UNRESOLVED"
  };
  json("review_request.json",review);
  const decTemplate=JSON.parse(donor["owned_decoder/review_request.json"].raw);
  const decoderFields={...decTemplate.required_review_fields,
    status:c.decoder_status,module:c.module,source_sha256:c.source.sha256,source_bytes:2006,endpoint_count:3,
    decoder_function:c.decoder_function,decoder_function_name:c.decoder_function,
    decoder_sha256:f["owned_decoder/decode_owned_original.js"].pin.sha256,decoder_git_blob:f["owned_decoder/decode_owned_original.js"].pin.git_blob,decoder_bytes:f["owned_decoder/decode_owned_original.js"].pin.bytes,
    producer_sha256:f["print_retained_diagnostics.py"].pin.sha256,producer_git_blob:f["print_retained_diagnostics.py"].pin.git_blob,producer_bytes:f["print_retained_diagnostics.py"].pin.bytes,
    contract_sha256:f["owned_decoder/binding_contract.json"].pin.sha256,contract_bytes:f["owned_decoder/binding_contract.json"].pin.bytes,
    stdout_export_contract_sha256:f["stdout_export_contract.json"].pin.sha256,
    original_intake_contract_sha256:f["original_intake_contract.json"].pin.sha256,
    plan_sha256:f["plan.json"].pin.sha256,source_manifest_sha256:f["source_manifest.json"].pin.sha256,
    accepted_donor_operations_commit:c.donor_commit,role_projection_sha256:f["owned_decoder/role_projection.json"].pin.sha256,
    branch:c.branch,workflow_path:c.workflow_path
  };
  json("owned_decoder/review_request.json",{
    schema:"p196-nine-alias-terminal-chain-0001-owned-compile-official-decoder-source-review-request-v1",
    status:"INERT_CURRENT_DECODER_SOURCE_PENDING_INDEPENDENT_REVIEW",
    package:c.package,module:c.module,required_status:c.decoder_status,required_review_fields_count:49,
    required_review_fields:decoderFields,source_manifest:loc("source_manifest.json"),plan:loc("plan.json"),
    decoder:loc("owned_decoder/decode_owned_original.js"),producer:loc("print_retained_diagnostics.py"),
    contract:loc("owned_decoder/binding_contract.json"),stdout_contract:loc("stdout_export_contract.json"),
    intake_contract:loc("original_intake_contract.json"),role_projection:loc("owned_decoder/role_projection.json"),
    exact_derivation:loc("derivations/owned_decoder__decode_owned_original.js.json"),
    producer_derivation:loc("derivations/print_retained_diagnostics.py.json"),
    current_data_checks:loc("validation/current_data_checks.json"),accepted_parent:c.reviewed_donor,
    source_only:true,execution_authorized:false,decoder_evaluation_authorized:false,
    actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,
    review_scope:["Current literal name, path and schema derivative with 37 fixed roles and unchanged byte limits.",
      "Five byte helpers and the 566-byte full UTF8 preparse gate retain exact accepted donor source.",
      "Whole original custody and separate actual tuple/workspace two-header review are required before Root may invoke the decoder once.",
      "No decoder, producer or fixture evaluation; source acceptance does not imply compilation or mathematical acceptance."],
    retained_checks_replayed:0,P196:"UNRESOLVED"
  });
  return s;
}