/* Source-only metadata function; no freezer, wrapper, filesystem, or proof invocation. */
function(freezer,files,inventory,endpoint,originalReceipt){
 const constants={};for(const m of freezer.matchAll(/^([A-Z_]+) = '([^']*)'$/gm))constants[m[1]]=m[2];
 const C=constants,base="anchored_successor_normalization/native/lean/",stem=base+C.MOD.replaceAll(".","/");
 const cp="profile_reach_loop_cut/first_compile/compile_history/ProfileReachLoopCut/attempt_0001";
 const allowed=Object.fromEntries(inventory.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]).sort(([a],[b])=>a<b?-1:a>b?1:0));
 const closure=Object.fromEntries([...Object.entries(allowed),[C.MOD,{source:C.SOURCE,object:C.OBJECT}]].sort(([a],[b])=>a<b?-1:a>b?1:0));
 const row={name:"ProfileReachLoopCut",module:C.MOD,namespace:C.NS,endpoints:[...endpoint.endpoints],
 source:stem+".lean",source_sha256:C.SOURCE,object:stem+".olean",object_sha256:C.OBJECT,object_bytes:182928,
 compile_receipt:cp+"/receipt.json",compile_receipt_sha256:C.COMP,compile_log:cp+"/compiler.log",compile_log_sha256:originalReceipt.compiler_log_sha256,
 source_snapshot:cp+"/source.lean.snapshot",compile_harness_sha256:C.HARNESS};
 const plan={
 schema:"p196-profile-reach-loop-cut-first-official-plan-v1",status:"PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY",
 source_packet_commit:C.COMMIT,source_packet_subdirectory:C.SUBDIR,source_endpoint_plan_sha256:C.SPLAN,published_endpoint_plan_sha256:C.PUBLISHED_PLAN,
 import_inventory_sha256:C.INV,module_count:1,endpoint_count:1,modules:[row],files,accepted_module_pins:allowed,closures:{ProfileReachLoopCut:closure},
 accepted_import_module_count:80,accepted_imports_compiled:0,accepted_imports_replayed:0,source_recompile:false,compiler_sha256:C.COMPILER,checker_sha256:C.CHECKER,
 per_step_seconds:1200,address_space_limit_bytes:8*1024**3,allowed_axioms:["propext","Classical.choice","Quot.sound"],
 prior_reachable_verification_sha256:C.PRIMARY,prior_anchored_verification_sha256:C.ANCHOR,prior_bridge_verification_sha256:C.BRIDGE,
 prior_inactive_tail_verification_sha256:C.INACTIVE,prior_native_imports_restoration_sha256:C.RESTORATION,prior_native_witness_verification_sha256:C.NATIVE_REPORT,
 restored_imports_receipt_sha256:C.EXTRA_RESTORATION,concrete_profile_witness_transport_scope:true,prior_profile_witness_verification_sha256:C.PROFILE_REPORT,
 new_reverse_collector_clause_correspondence:false,prior_reverse_verification_sha256:C.REVERSE_REPORT,
 compiled_only_result_commit:"efbea1fff78df79778657881dd43ae1d9057a5ca",
 compiled_only_acceptance_commit:"f62931db4a90dd80da47bf00ee3f9a2dbe3ecd03",
 compiled_only_source_commit:"714b5048370f5c398219e8b9694756343d82e19f",
 compiled_only_report_sha256:C.COMPILED_REPORT,original_compile_run:51808834293,original_compile_job:160168863006,
 original_compile_artifact:17858035732,original_compile_archive_sha256:"8b4c322fec155a66a16e7b70377607b4a18900987d27016c201f1d42fff04816",
 original_compile_archive_downloaded:false,original_evidence_custody:"SELECTED_ORIGINAL_STDOUT_BYTES",
 original_compile_readback_sha256:C.COMPILED_READBACK,original_compile_evidence_manifest_sha256:C.EVIDENCE_MANIFEST,
 original_stdout_sha256:C.ORIGINAL_STDOUT,original_stdout_decode_sha256:C.DECODE_RECEIPT,
 independent_compiled_only_review_sha256:C.COMPILED_REVIEW,scope_template_review_sha256:C.SCOPE_REVIEW,
 original_precompile_failure_sha256:C.OLD_FAILURE,
 original_restoration_failure_sha256:C.OLD_RESTORATION_FAILURE,
 original_failed_workflow_observation_sha256:C.OLD_OBSERVATION,
 original_prior_workflow_run:51802359926,original_prior_workflow_target_calls:0,
 observed_target_compilations:1,
 original_runtime_ready_sha256:C.ORIGINAL_RUNTIME_READY,
 original_runtime_ready_path:"profile_reach_loop_cut/first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json",
 fresh_official_runtime_destination:"/workspace/scratch/41adaf5a294f/profile_reach_loop_cut/first_compile/hosted_official_runtime",
 prior_rc_verification_sha256:C.RC_REPORT,prior_depth_verification_sha256:C.DEPTH_REPORT,new_profile_reach_loop_cut:true,chosen_witness_only:true,
 concrete_dimacs_map_claimed:false,full_native_cnf_equivalence_claimed:false
 };
 for(const[k,v]of Object.entries(plan))if(v===undefined)throw Error("Undefined expected plan field "+k);
 if(Object.keys(allowed).length!==80||Object.keys(closure).length!==81||endpoint.endpoints.length!==1)throw Error("Expected source scope");
 return plan;
}
