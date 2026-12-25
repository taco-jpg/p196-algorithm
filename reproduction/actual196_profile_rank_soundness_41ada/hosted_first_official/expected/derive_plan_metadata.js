// Pure metadata assembly of expected bytes. Never invokes Python or a proof helper.
export const deriveExpectedPlan = function(freezer,files,inventory,endpoint,originalReceipt){
 const constants={};for(const m of freezer.matchAll(/^([A-Z_]+) = '([^']*)'$/gm))constants[m[1]]=m[2];
 const C=constants,base="anchored_successor_normalization/native/lean/",stem=base+C.MOD.replaceAll(".","/");
 const cp="profile_rank_soundness/first_compile/compile_history/ProfileRankSoundness/attempt_0001";
 const allowed=Object.fromEntries(inventory.modules.map(r=>[r.module,{source:r.source_sha256,object:r.object_sha256}]).sort(([a],[b])=>a<b?-1:a>b?1:0));
 const closure=Object.fromEntries([...Object.entries(allowed),[C.MOD,{source:C.SOURCE,object:C.OBJECT}]].sort(([a],[b])=>a<b?-1:a>b?1:0));
 const row={name:"ProfileRankSoundness",module:C.MOD,namespace:C.NS,endpoints:[...endpoint.endpoints],source:stem+".lean",source_sha256:C.SOURCE,object:stem+".olean",object_sha256:C.OBJECT,object_bytes:92000,compile_receipt:cp+"/receipt.json",compile_receipt_sha256:C.COMP,compile_log:cp+"/compiler.log",compile_log_sha256:originalReceipt.compiler_log_sha256,source_snapshot:cp+"/source.lean.snapshot",compile_harness_sha256:C.HARNESS};
 const plan={schema:"p196-profile-rank-soundness-first-official-plan-v1",status:"PREPARED_PENDING_INDEPENDENT_REVIEW_AND_FIRST_OFFICIAL_REPLAY",
 source_packet_commit:C.COMMIT,source_packet_subdirectory:C.SUBDIR,source_endpoint_plan_sha256:C.SPLAN,published_endpoint_plan_sha256:C.PUBLISHED_PLAN,
 import_inventory_sha256:C.INV,module_count:1,endpoint_count:3,modules:[row],files,accepted_module_pins:allowed,closures:{ProfileRankSoundness:closure},
 accepted_import_module_count:79,accepted_imports_compiled:0,accepted_imports_replayed:0,source_recompile:false,compiler_sha256:C.COMPILER,checker_sha256:C.CHECKER,
 per_step_seconds:1200,address_space_limit_bytes:8*1024**3,allowed_axioms:["propext","Classical.choice","Quot.sound"],
 prior_reachable_verification_sha256:C.PRIMARY,prior_anchored_verification_sha256:C.ANCHOR,prior_bridge_verification_sha256:C.BRIDGE,
 prior_inactive_tail_verification_sha256:C.INACTIVE,prior_native_imports_restoration_sha256:C.RESTORATION,prior_native_witness_verification_sha256:C.NATIVE_REPORT,
 restored_imports_receipt_sha256:C.EXTRA_RESTORATION,concrete_profile_witness_transport_scope:true,prior_profile_witness_verification_sha256:C.PROFILE_REPORT,
 new_reverse_collector_clause_correspondence:false,prior_reverse_verification_sha256:C.REVERSE_REPORT,
 compiled_only_result_commit:"8b46180e5f71f573aeebf518ccb4003f1c915a0a",compiled_only_source_commit:"c46d2e4fabb67021b0a385d112df08f75a30d79b",
 compiled_only_report_sha256:C.COMPILED_REPORT,original_compile_run:51777327965,original_compile_artifact:17845905222,original_compile_archive_sha256:C.ARCHIVE,
 original_compile_readback_sha256:C.INTAKE_READBACK,compiled_only_independent_review_sha256:C.INTAKE_REVIEW,original_custody_manifest_sha256:C.CUSTODY_MANIFEST,
 new_official_runtime_destination:"profile_rank_soundness/first_compile/hosted_official_runtime",original_runtime_ready_preserved:true,original_runtime_ready_sha256:C.ORIGINAL_RUNTIME_READY,
 prior_rc_verification_sha256:C.RC_REPORT,new_profile_rank_soundness:true,conditional_ranked_support_only:true,new_DFA_existence_asserted:false,
 native_rank_encoding_asserted:false,concrete_dimacs_map_claimed:false,full_native_cnf_equivalence_claimed:false};
 for(const[k,v]of Object.entries(plan))if(v===undefined)throw Error("Undefined plan field "+k);
 if(Object.keys(allowed).length!==79||Object.keys(closure).length!==80)throw Error("Closure count");
 return plan;
};
