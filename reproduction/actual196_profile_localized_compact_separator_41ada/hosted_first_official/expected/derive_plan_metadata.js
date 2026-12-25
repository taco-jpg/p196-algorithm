/* Source-only metadata function; no freezer, wrapper, filesystem, or proof invocation. */
function(freezer,files,inventory,endpoint,originalReceipt){
 const constants={};for(const m of freezer.matchAll(/^([A-Z_]+) = '([^']*)'$/gm))constants[m[1]]=m[2];
 const C=constants,base="anchored_successor_normalization/native/lean/",stem=base+C.MOD.replaceAll(".","/");
 const cp="profile_localized_compact_separator/first_compile/compile_history/ProfileLocalizedCompactSeparator/attempt_0001";
 const allowed=Object.fromEntries(inventory.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]).sort(([a],[b])=>a<b?-1:a>b?1:0));
 const closure=Object.fromEntries([...Object.entries(allowed),[C.MOD,{source:C.SOURCE,object:C.OBJECT}]].sort(([a],[b])=>a<b?-1:a>b?1:0));
 const row={name:"ProfileLocalizedCompactSeparator",module:C.MOD,namespace:C.NS,endpoints:endpoint.endpoints.map(name=>{if(!name.startsWith(C.NS+'.'))throw Error('Exact qualified endpoint namespace');return name.slice(C.NS.length+1);}),
 source:stem+".lean",source_sha256:C.SOURCE,object:stem+".olean",object_sha256:C.OBJECT,object_bytes:96456,
 compile_receipt:cp+"/receipt.json",compile_receipt_sha256:C.COMP,compile_log:cp+"/compiler.log",compile_log_sha256:originalReceipt.compiler_log_sha256,
 source_snapshot:cp+"/source.lean.snapshot",compile_harness_sha256:C.HARNESS};
 const plan={
 schema:"p196-profile-localized-compact-separator-first-official-plan-v1",status:"PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY",
 source_packet_commit:C.COMMIT,source_packet_subdirectory:C.SUBDIR,source_endpoint_plan_sha256:C.SPLAN,published_endpoint_plan_sha256:C.PUBLISHED_PLAN,
 import_inventory_sha256:C.INV,module_count:1,endpoint_count:4,modules:[row],files,accepted_module_pins:allowed,closures:{ProfileLocalizedCompactSeparator:closure},
 accepted_import_module_count:85,accepted_imports_compiled:0,accepted_imports_replayed:0,source_recompile:false,compiler_sha256:C.COMPILER,checker_sha256:C.CHECKER,
 per_step_seconds:1200,address_space_limit_bytes:8*1024**3,allowed_axioms:["propext","Classical.choice","Quot.sound"],
 prior_reachable_verification_sha256:C.PRIMARY,prior_anchored_verification_sha256:C.ANCHOR,prior_bridge_verification_sha256:C.BRIDGE,
 prior_inactive_tail_verification_sha256:C.INACTIVE,prior_native_imports_restoration_sha256:C.RESTORATION,prior_native_witness_verification_sha256:C.NATIVE_REPORT,
 restored_imports_receipt_sha256:C.EXTRA_RESTORATION,concrete_profile_witness_transport_scope:true,prior_profile_witness_verification_sha256:C.PROFILE_REPORT,
 new_reverse_collector_clause_correspondence:false,prior_reverse_verification_sha256:C.REVERSE_REPORT,
 compiled_only_result_commit:"50ef80b2cdad46d151ddbf54d42a42ffb0d51220",
 compiled_only_acceptance_commit:"50ef80b2cdad46d151ddbf54d42a42ffb0d51220",
 compiled_only_source_commit:"8871cc05cfbb2f3fc990f4ac074671b6d3c31e03",
 compiled_only_report_sha256:C.COMPILED_REPORT,original_compile_run:51856008686,original_compile_job:160319695374,
 original_compile_artifact:17876251906,original_compile_archive_sha256:"a8583fb7236e869e30ee5ca6453f164699bd12bbfe8caa4dd64ff0729f469a32",
 original_compile_archive_downloaded:false,original_evidence_custody:"SELECTED_ORIGINAL_STDOUT_BYTES",
 original_root_checks_sha256:C.ROOT_CHECKS,original_compile_evidence_manifest_sha256:C.EVIDENCE_MANIFEST,
 original_stdout_sha256:C.ORIGINAL_STDOUT,original_diagnostic_inventory_sha256:C.DIAGNOSTIC_INVENTORY,
 independent_compiled_only_review_sha256:C.COMPILED_REVIEW,scope_template_review_sha256:C.SCOPE_REVIEW,
 global_target_compile_ordinal:1,original_compile_attempt:1,
 original_runtime_ready_sha256:C.ORIGINAL_RUNTIME_READY,
 original_runtime_ready_path:"profile_localized_compact_separator/first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json",
 fresh_official_runtime_destination:"/workspace/scratch/41adaf5a294f/profile_localized_compact_separator/first_compile/hosted_official_runtime",
 prior_rc_verification_sha256:C.RC_REPORT,new_profile_localized_compact_separator:true,chosen_witness_only:true,candidate_cut_support_required:true,both_native_transition_columns_preserved:true,
 concrete_dimacs_map_claimed:false,full_native_cnf_equivalence_claimed:false
 };
 for(const[k,v]of Object.entries(plan))if(v===undefined)throw Error("Undefined expected plan field "+k);
 if(Object.keys(allowed).length!==85||Object.keys(closure).length!==86||endpoint.endpoints.length!==4)throw Error("Expected source scope");
 return plan;
}
