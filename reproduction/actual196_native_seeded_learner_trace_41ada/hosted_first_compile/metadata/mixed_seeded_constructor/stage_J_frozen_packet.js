function freezeMixedReviewPacket(S,D,H,helpersSource,X) {
 const U=eval("("+helpersSource+")")(S,D,H),C=S.constants,clean=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 U.need(S.completed_stages.includes("I_CURRENT_CONSUMER_BINDINGS_AND_COVERAGE")&&!S.completed_stages.includes("J_FROZEN_CURRENT_REVIEW_PACKET"),"New final review packet only");
 U.need(S.checks.every(r=>r.pass)&&S.genuine_full_imports===42,"Current source-data comparisons all pass");
 for(const [name,raw]of Object.entries(X.sources))U.put("metadata/mixed_seeded_constructor/"+name,raw);
 for(const [name,raw]of Object.entries(X.uninvoked_sources))U.put("history/mixed_seeded_preparation/uninvoked_constructor_drafts/"+name,raw);
 U.json("metadata/mixed_seeded_constructor/current_invocations.json",{
   schema:"p196-current-mixed-pure-data-construction-invocations-v1",completed_data_constructors:X.invocations,
   prior_completed_stages_adopted_without_replay:true,source_program_evaluations:0,compiler_calls:0,proof_calls:0,decoder_calls:0,
   original_calls:0,old_validator_calls:0,executor_calls:0,ref_mutations:0,activation_calls:0,
   final_manifest_and_request_construction_is_data_only:true});
 S.current_checks_pin=U.json("metadata/mixed_seeded_constructor/current_comparisons.json",{
   schema:"p196-current-mixed-source-data-comparisons-v1",checks:S.checks,checks_total:S.checks.length,
   prior_durable_preparation_checks:13,new_current_FULL_and_finalization_checks:S.checks.length-13,failed_checks:0,
   source_semantics_replayed:0,old_validators_invoked:0,subject_programs_evaluated:0,compiler_calls:0,proof_calls:0,
   prior_lost_unpublished_comparison_receipts_reconstructed:false,
   note:"Current counts and bindings are source/data evidence; this record is not an independent operations review or a compiler result."});
 U.alias("parent_source_inventory.json",S.parent_inventory_pin);
 U.alias("run_first_compile.py.template",S.mapping["templates/run_first_compile.py"]);
 S.scope_contract_pin=U.json("scope_and_acceptance_contract.json",{
   schema:"p196-current-mixed-source-scope-and-acceptance-v1",module:C.module,source:clean(S.source_pin),source_commit:C.source_commit,
   source_API:{commit:C.source_API_commit,...clean(S.api_pin)},Root_source_API:{commit:C.Root_API_commit,...clean(S.Root_API_pin)},
   current_genuine_FULL_imports:42,pending_FULL_imports:0,target_closure:43,direct_FULL:S.direct_FULLs.map(d=>({module:d.module,commit:d.commit,...clean(d)})),
   endpoints:U.clone(S.endpoints),endpoint_count:3,planned_new_target_compiles:1,planned_same_object_kernel_replays:1,
   planned_fresh_imported_axiom_audits:1,planned_fresh_endpoint_count:3,
   compiler_timeout_seconds:60,official_timeout_per_step:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
   source_only:true,execution_authorized:false,activation_owner:"Root",target_compiled:false,full_kernel_acceptance:false,
   required_gates:["Independent current operations source review","Independent current decoder source review","Root adoption",
     "Actual immutable candidate/source/run binding","Whole original custody and independent bounded two-header gate",
     "One Root decoder and complete saved exports","Independent actual strict compile/kernel/fresh three-endpoint acceptance"],
   actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null,
   mathematical_scope:"The exact current source/API is retained unchanged. Conditional finite-check soundness does not itself instantiate an original-196 certificate, a DFA, allocator authenticity, or P196.",
   P196:"UNRESOLVED"});
 const controls=["owned_decoder/review_request.json","review_request.json","source_manifest.json"];
 const historicalInert=Object.keys(S.mapping).filter(p=>p.startsWith("templates/")||p==="run_first_compile.py.template"||
   /metadata\/mixed_seeded_(pending|prospective|preparation_gate|count_independent_protocol)/.test(p)).sort();
 const manifest={
   schema:"p196-hosted-native-seeded-learner-trace-source-manifest-v1",source_only:true,execution_authorized:false,
   module:C.module,source:clean(S.source_pin),source_api:{commit:C.source_API_commit,...clean(S.api_pin)},
   source_API_Root_adoption:{commit:C.Root_API_commit,...clean(S.Root_API_pin)},current_source_repair:"MIXED_THREE_QUALIFIED_CLOSED_BINDERS",
   source_commit:C.source_commit,source_prefix:C.source_prefix,accepted_dependencies:42,target_closure:43,endpoint_count:3,endpoints:U.clone(S.endpoints),
   original_paths_preserved:123,original_payloads_preserved:120,current_restored_paths:S.counts.protected_paths,current_payloads:S.counts.distinct_payloads,
   checkout_payloads:S.counts.checkout_payloads,checkout_payload_tree:S.current_plan.checkout_payload_tree,
   prospective_compile_protections:S.counts.compile_protections,prospective_official_protections:S.counts.official_protections,
   control_files_excluded_to_avoid_self_hash_cycle:controls,
   files:Object.values(S.mapping).filter(r=>!controls.includes(r.path)).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),
   all_subject_calls:0,all_current_target_actual_bindings_unbound:true,
   historical_donor_paths:"Every unchanged donor file and archived overwritten donor body remains exact historical evidence. The current plan, seven compile inputs, dispatch contract and current review requests govern a later Root-owned candidate.",
   historical_inert_preparation_files:historicalInert,
   retained_extra_compile_source_files:["compile_source/NativeSeededEdgeTrace.lean.txt","compile_source/NativeFiniteTraceLabelAgreement.lean.txt","compile_source/NativeFiniteLabelAgreement.lean.txt"],
   retained_extra_compile_source_scope:"Accepted inherited or donor evidence only; these are not additional new compiler inputs.",
   derivation_parent:{commit:C.donor_commit,tree:C.donor_tree,prefix:C.donor_prefix,manifest:clean(D.mapping["source_manifest.json"])},
   preparation_history_parent:{commit:X.parent,tree:X.parent_tree},
   source_derivations:S.mapping["metadata/mixed_seeded_constructor/program_derivation_inventory.json"],
   current_counts:S.mapping["metadata/mixed_seeded_constructor/derived_counts.json"],consumer_path_coverage:S.consumer_path_coverage_pin,
   current_author_checks:S.current_checks_pin,construction_contract:S.mapping["metadata/mixed_seeded_constructor/construction_contract.json"],
   current_source_API_consumers:S.mapping["metadata/mixed_seeded_constructor/current_source_API_consumer_scope.json"],
   prior_semantic_and_ops_checks_adopted_without_replay:true,
   source_preparation_paths_outside_package:{commit:C.source_commit,prefix:C.source_prefix,inventory:S.parent_inventory_pin,files:S.canonical_source_mapping}
 };
 S.manifest_pin=U.json("source_manifest.json",manifest);
 S.required_review_fields.source_manifest_sha256=S.manifest_pin.sha256;
 S.review_request_pin=U.json("review_request.json",{
   schema:"p196-native-seeded-learner-trace-first-compile-operations-source-review-request-v1",
   status:"INDEPENDENT_OPERATIONS_AND_DECODER_SOURCE_REVIEW_REQUESTED",parent_commit:X.parent,parent_tree:X.parent_tree,
   package:C.prefix,module:C.module,source:clean(S.source_pin),source_commit:C.source_commit,
   source_api:{commit:C.source_API_commit,...clean(S.api_pin)},Root_source_API:{commit:C.Root_API_commit,...clean(S.Root_API_pin)},
   accepted_direct_FULLs:S.direct_FULLs.map(d=>({module:d.module,commit:d.commit,path:d.path,...clean(d)})),
   required_review_status:C.required_ops_status,required_compile_status:C.required_compile_status,required_decoder_status:C.required_decoder_status,
   required_review_fields:S.required_review_fields,required_review_field_count:Object.keys(S.required_review_fields).length,
   required_dynamic_fields:{reviewed_commit:"Exact current immutable operations commit containing this request.",reviewed_tree:"Its exact Git tree."},
   source_manifest:S.manifest_pin,plan:S.plan_pin,source_derivations:manifest.source_derivations,
   current_consumer_path_coverage:S.consumer_path_coverage_pin,current_plan_consumer_fields:S.plan_consumer_fields_pin,
   author_current_checks:S.current_checks_pin,new_metadata_validation_summary:{prior_durable_preparation_checks:13,new_current_checks:S.checks.length-13,
     all_current_author_comparisons:S.checks.length,failures:0,source_subject_or_old_validator_invocations:0},
   donor_operations:{commit:C.donor_commit,tree:C.donor_tree,prefix:C.donor_prefix,accepted_donor_checks_replayed:false},
   review_scope:[
     "Review this current Mixed source delta and its exact metadata against the accepted Seeded donor; do not rerun donor proof or original checks.",
     "Verify all 42 genuine FULL imports and current source/API schemas. The Seeded successful strict compile and later successful official run are distinct tuples; its first provider workflow failure is preserved.",
     "Verify 135 restoration paths, 131 unique contents, 101 checkout payloads and exact derived byte totals; all 123 inherited destinations and 120 inherited content locators remain unchanged.",
     "Verify exact 136 compile and 158 official protections; one new target compile, same-object kernel, and one fresh three-endpoint audit under unchanged 60-second/8-GiB/j1/stack262144/fatal-warning limits.",
     "Verify current status selectors, the seven compile input files, the two direct import identities, current dependency guard schemas and all 27 dispatch digest consumers.",
     "Verify every literal/dynamic current consumer path, including the eight canonical source paths outside the package; the parent inventory commit/prefix selector issue is preserved and corrected.",
     "Verify the 37-role decoder and producer source with no evaluation. The current predecode protocol allows whole identity followed by only two bounded kind-key-order-independent headers.",
     "Keep all actual run, job, raw-log, object and receipt slots unbound. Independent source acceptance does not authorize activation or imply compiler success."
   ],
   forbidden_in_this_review:["Subject execution","Original/log/artifact acquisition","Decoder or fixture evaluation","Lean/compiler/proof invocation","Old validator replay","Ref/workflow/activation changes"],
   actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_compile_receipt:null,actual_object:null,
   actual_kernel_receipt:null,actual_axiom_receipt:null,full_kernel_acceptance:false,activation_owner:"Root",P196:"UNRESOLVED",
   current_source_API_consumer_fields:manifest.current_source_API_consumers,current_scope_contract:S.scope_contract_pin,
   current_source_repair:"MIXED_THREE_QUALIFIED_CLOSED_BINDERS",source_only:true,execution_authorized:false,
   preparation_complete:true,preparation_does_not_authorize_execution:true
 });
 const oldRequest=JSON.parse(D.bodies[D.mapping["owned_decoder/review_request.json"].git_blob]);
 const decoderRequest={
   schema:"p196-native-seeded-learner-trace-owned-decoder-source-review-request-v1",status:"INDEPENDENT_DECODER_SOURCE_REVIEW_REQUESTED",
   package:C.prefix,required_status:C.required_decoder_status,module:C.module,source:clean(S.source_pin),
   plan:S.plan_pin,source_manifest:S.manifest_pin,decoder:S.mapping["owned_decoder/decode_owned_original.js"],producer:S.mapping["print_retained_diagnostics.py"],
   binding_contract:S.decoder_contract_pin,intake_contract:S.intake_contract_pin,stdout_contract:S.stdout_contract_pin,
   function_name:"decodeNativeSeededLearnerTraceOwnedCompileAndOfficialDiagnostics",protocol:JSON.parse(U.raw("owned_decoder/binding_contract.json")).protocol,
   role_count:37,expected_success_exports:34,expected_success_absent:oldRequest.expected_success_absent,
   maximum_original_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
   exact_derivations:S.derivations.filter(r=>/decoder|diagnostic/.test(r.derivation)),
   parent_decoder:{commit:C.donor_commit,source:D.mapping["owned_decoder/decode_owned_original.js"],contract:D.mapping["owned_decoder/binding_contract.json"],evaluation_replayed:false},
   required_current_bindings:{module:C.module,source_sha256:S.source_pin.sha256,source_bytes:S.source_pin.bytes,endpoint_count:3,endpoints:U.clone(S.endpoints),
     accepted_dependencies:42,target_closure:43,plan_sha256:S.plan_pin.sha256,source_manifest_sha256:S.manifest_pin.sha256,
     owned_decoder_source_sha256:S.mapping["owned_decoder/decode_owned_original.js"].sha256,owned_decoder_contract_sha256:S.decoder_contract_pin.sha256,
     stdout_producer_sha256:S.mapping["print_retained_diagnostics.py"].sha256},
   actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_attempt:null,actual_original:null,
   configured_expected_provider_workspace:"/home/runner/work/p196-algorithm/p196-algorithm",actual_provider_workspace:null,
   decoder_invocations:0,fixture_calls:0,original_log_requests:0,artifact_reads:0,proof_calls:0,activation_owner:"Root",
   source_only:true,execution_authorized:false,full_kernel_acceptance:false,P196:"UNRESOLVED",
   current_operations_delta:{donor:C.donor_commit,current_source_repair:"MIXED_THREE_QUALIFIED_CLOSED_BINDERS",
     byte_algorithms_and_caps_unchanged:true,decoder_and_producer_current_names_and_paths:true,
     old_originals_closed_and_unopened:true,source_ops_semantic_comparisons_replayed:0},
   current_branch:C.branch,current_workflow_path:C.workflow
 };
 S.decoder_review_request_pin=U.json("owned_decoder/review_request.json",decoderRequest);
 S.preparation_complete=true;S.execution_authorized=false;S.completed_stages.push("J_FROZEN_CURRENT_REVIEW_PACKET");
 S.current_manifest=manifest;
 return S;
}