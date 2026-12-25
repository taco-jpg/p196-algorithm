function assembleDepthPrimary(input) {
  let checks=0;function check(ok,label){checks++;if(!ok)throw Error(label);}
  const p=input.plan,i=input.invocation,o=input.official,c=input.compile,r=input.report,v=input.validation,fs=input.files,t=p.modules[0];
  check(v.status==="PASS_ORIGINAL_SAME_OBJECT_ONE_MODULE_EIGHT_ENDPOINTS_METADATA","original metadata PASS");
  check(o.status==="PASS"&&i.status==="PASS"&&r.status==="FULL_KERNEL_PASS_ONE_MODULE_EIGHT_ENDPOINTS","genuine actual official outcomes");
  check(p.modules.length===1&&p.endpoint_count===8&&Object.keys(p.accepted_module_pins).length===79,"1/8 and 79 dependencies");
  check(Object.keys(i.protected_before).length===1188&&v.official_protected_keys===1188,"all protection entries");
  check(c.object_sha256===t.object_sha256&&c.object_bytes===649728&&c.source_sha256===t.source_sha256,"same original object/source");
  check(i.official_replays===1&&i.fresh_endpoint_audits===8&&i.accepted_import_replays===0&&i.source_recompile===false,"sole new proof");
  function desc(path){const x=fs[path];check(Boolean(x)&&/^[0-9a-f]{40}$/.test(x.git_blob),"published original "+path);return {path,git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes,...(x.original_path?{original_path:x.original_path}:{})};}
  const moduleFiles=Object.keys(fs).filter(path=>path.startsWith("sources/")||path.startsWith("evidence/")).map(desc);
  const object=desc("objects/P196/FoldedDFAMonitor/AnchoredReachableOrder/ProfileReachDepth.olean");
  const endpoints=t.endpoints.map(e=>t.namespace+"."+e);
  const primary={
    schema:"p196-profile-reach-depth-full-verification-v1",status:"PASS",
    scope:"A finite natural-number depth witness for the canonical native Reach relation: depth is below 45*N*N, is zero exactly at seeds, and every non-seed reachable cell has an actual native predecessor of smaller depth. Under ReachableNormal, Closed and Safe, the concrete endpoint adds this depth witness to the existing chosen least witness on resetTail M K without changing its Reach, collectors, raw safety assignment or original finishing obligations.",
    source_packet_commit:p.source_packet_commit,source_packet_subdirectory:p.source_packet_subdirectory,
    strict_compile_result_commit:p.compiled_only_result_commit,strict_compile_independent_review_commit:p.compiled_only_acceptance_commit,
    official_populated_preparation_commit:input.activation.parent,official_latest_source_preparation_commit:input.activation.parent,
    official_execution_commit:input.activation.source,official_execution_run:input.run.id,official_execution_job:input.job.id,official_execution_attempt:1,
    module_count:1,fresh_kernel_replays:1,fresh_endpoint_audits:8,axiom_free_endpoints:Object.values(i.ordered_axiom_audit).filter(xs=>xs.length===0).length,incomplete_modules:0,
    accepted_dependency_modules:79,accepted_dependency_compiles:0,accepted_dependency_replays:0,source_recompiles_during_official_gate:0,
    protected_file_count:1188,logical_module_count:80,
    compiler_sha256:p.compiler_sha256,checker_sha256:p.checker_sha256,plan_sha256:i.plan_sha256,wrapper_sha256:i.wrapper_sha256,helper_sha256:i.helper_sha256,
    independent_execution_review_sha256:input.activation.root_review_sha256,
    source_endpoint_plan_sha256:p.source_endpoint_plan_sha256,published_endpoint_plan_sha256:p.published_endpoint_plan_sha256,import_inventory_sha256:p.import_inventory_sha256,
    address_space_limit_bytes:p.address_space_limit_bytes,timeout_per_step:p.per_step_seconds,allowed_axioms:p.allowed_axioms,
    modules:[{name:t.name,module:t.module,source_sha256:t.source_sha256,object_sha256:t.object_sha256,object_bytes:t.object_bytes,
      endpoints,ordered_axiom_audit:i.ordered_axiom_audit,compile_receipt_sha256:t.compile_receipt_sha256,
      official_receipt_sha256:input.pins.official_stage_receipt.sha256,invocation_receipt_sha256:input.pins.official_invocation.sha256,
      first_official_replay:true,compile_seconds:c.wall_seconds,replay_seconds:o.steps[0].seconds,audit_seconds:o.steps[1].seconds,closure_modules:80,
      source_recompiles_during_official_gate:0,old_import_replays:0,files:moduleFiles,object_transport:{...object,encoding:"raw-lean-object"}}],
    accepted_module_pins:p.accepted_module_pins,protected_inputs:i.protected_before,
    canonical_native_reach_depth_bound:"45 * N * N",depth_zero_exactly_at_native_seed:true,nonseed_native_predecessor_has_strictly_smaller_depth:true,
    original_45_native_profile_coordinates_retained:true,chosen_witness_only:true,same_reset_DFA_and_least_Reach_preserved:true,
    existing_collectors_and_raw_safety_preserved:true,all_45_original_finish_sources_preserved:true,
    arbitrary_boolean_assignment_ranked:false,quotient_profile_rank_bound_claimed:false,concrete_dimacs_map_claimed:false,full_native_cnf_equivalence_claimed:false,
    invariant_existence_asserted:false,all_time_196_claim:false,native_queries:0,arithmetic_trajectories:0,
    assembly_compiler_calls:0,assembly_checker_calls:0,assembly_controls:0,assembly_archive_downloads:0,assembly_archive_scans:0,refs_changed:0,main_changed:false,
    prior_compile_history:{global_target_compile_ordinal:p.global_target_compile_ordinal,repaired_source_local_attempt:p.repaired_source_local_attempt,
      original_failed_compile_receipt_sha256:p.original_failed_compile_receipt_sha256,original_failed_source_sha256:p.original_failed_source_sha256,
      original_failure_directory:"history/original_failed_compile",original_failure_preserved:true,accepted_import_rebuilds:0},
    original_evidence_custody:{original_stdout:desc("original_stdout.log"),original_provider_run:desc("provider/original_run.json"),original_provider_jobs:desc("provider/original_jobs.json"),
      original_provider_artifacts:desc("provider/original_artifacts.json"),original_ordered_diagnostic_inventory:desc("decoder/original_ordered_inventory.json"),
      decoder:desc("decoder/decode_owned_stdout.js"),decoder_peer_review:desc("decoder/independent_source_review.json"),decoder_actual_invocation:desc("decoder/original_invocation.json"),
      fixed_roles:25,exact_raw_bodies:22,original_stdout_fetches:1,original_decoder_invocations:1,
      original_query_in_same_stdout:true,raw_receipts_reserialized:false,
      protected_snapshot:desc("derived/protected_snapshot.json"),protected_snapshot_is_derived_metadata:true},
    original_archive:{artifact_id:input.artifact.id,run_id:input.run.id,name:input.artifact.name,bytes:input.artifact.size_in_bytes,sha256:input.artifact.digest.replace(/^sha256:/,""),
      archive_downloaded:false,archive_scanned:false,all_member_bodies_read:false,metadata_only_observed:true,whole_original_archive_retained_by_original_provider:true},
    original_evidence_validation:{status:v.status,metadata_checks:v.checks,source:desc("validation/validate_original_official.js"),result:desc("validation/metadata_readback.json"),
      independent_primary_acceptance:"ROOT_SEPARATE_REVIEW_REQUIRED"},
    separate_uncombined_groups:{incoming_profile:{modules:9,endpoints:62},anchored_successor:{modules:4,endpoints:16},reachable_cutoff:{modules:4,endpoints:10},inactive_tail:{modules:2,endpoints:19},profile_witness:{modules:1,endpoints:9},reverse_collectors:{modules:1,endpoints:4},RcLeastWitness:{modules:1,endpoints:8}},
    P196:"UNRESOLVED",original_dfa_lower_bound:21,full_saved_native22_refutation:"UNPROVED"
  };
  check(primary.modules[0].endpoints.length===8&&primary.incomplete_modules===0,"common complete schema");
  check(Object.keys(primary.accepted_module_pins).length===79&&Object.keys(primary.protected_inputs).length===1188,"exact unchanged maps");
  return {primary,assembly:{schema:"p196-depth-compact-primary-metadata-assembly-v1",status:"PASS_COMPACT_DEPTH_PRIMARY_METADATA",checks,
    original_receipts_reserialized:false,compiler_calls:0,checker_calls:0,archive_calls:0,proof_calls:0,independent_primary_acceptance:"ROOT_REVIEW_REQUIRED"}};
}