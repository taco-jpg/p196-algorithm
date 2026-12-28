function checkThird1675803SourceMetadata(input) {
  const rows = [];
  function canon(x) {
    if (Array.isArray(x)) return x.map(canon);
    if (x && typeof x === "object") return Object.fromEntries(Object.keys(x).sort().map(k => [k, canon(x[k])]));
    return x;
  }
  function compact(x) {
    const s = JSON.stringify(x);
    return s && s.length > 1200 ? {json_characters:s.length, value_recorded_at_exact_input:true} : x;
  }
  function eq(id, actual, expected, evidence) {
    rows.push({id,pass:JSON.stringify(canon(actual))===JSON.stringify(canon(expected)),actual:compact(actual),expected:compact(expected),evidence});
  }
  function yes(id, value, evidence) { eq(id, value, true, evidence); }
  const req=input.current_request, api=input.api, root=input.root_static, pub=input.publication, closure=input.closure;
  eq("B001.required_field_count",Object.keys(req.required_fields).length,106,"current_review_request.required_fields");
  eq("B002.source_field_count",Object.keys(input.original_request.required_fields).length,101,"review_request.required_fields");
  for (const [key,expected] of Object.entries(input.original_request.required_fields)) {
    eq("API."+key,api[key],expected,"source_API."+key+" <-> review_request.required_fields."+key);
  }
  const actualPub={reviewed_commit:pub.commit,reviewed_tree:pub.tree,reviewed_owned_tree:pub.owned_tree,reviewed_parent:pub.parent,reviewed_prefix:pub.prefix};
  for(const [key,val] of Object.entries(actualPub)) eq("PUBLICATION."+key,val,req.required_fields[key],"independent immutable subject readback");
  eq("B003.current_request_projection",req.required_fields,{...input.original_request.required_fields,...actualPub},"101 source fields plus five current publication fields");
  eq("B004.review_schema",req.required_review_schema,"p196.independent.third_bounded_boolean_reflection_repair1.source_API_review.v1","current_review_request");
  eq("B005.review_status",req.required_review_status,"PASS_THIRD_PREIMAGE_MINIMIZATION0001_BOUNDED_BOOLEAN_REFLECTION_REPAIR1_SOURCE_API","current_review_request");
  eq("B006.source_pin",input.source_pin,{bytes:api.source_bytes,git_blob:api.source_git_blob,sha256:api.source_sha256},"verified whole source");
  yes("B007.source_whole_identity",input.source_verified,"whole source transport identity");
  eq("B008.API_status",api.status,"SOURCE_READY_FOR_INDEPENDENT_REVIEW_UNCOMPILED","source_API.status");
  eq("B009.Root_precheck_status",root.status,"PASS_ROOT_EXACT_SOURCE_LAYOUT_AND_API_PRECHECKS_PEER_PENDING","Root pre-peer record");
  eq("B010.Root_precheck_current_source",root.source,input.source_pin,"Root pre-peer source");
  eq("B011.Root_precheck_current_publication",root.publication,pub,"Root pre-peer publication");
  eq("B012.Root_adopted_count",root.Root_successful_comparisons,703,"Root pre-peer recorded checks; not rerun");
  eq("B013.Root_check_partition",[root.exact_text_comparisons,root.metadata_comparisons],[578,125],"Root pre-peer recorded check counts");
  eq("B014.Root_no_execution",[root.source_parses,root.finite_evaluations,root.table_evaluations,root.compiler_calls,root.kernel_calls,root.proof_replays],[0,0,0,0,0,0],"Root pre-peer execution counters");
  eq("B015.Root_not_prior_API_acceptance",root.source_API_accepted,false,"Root pre-peer scope");
  eq("B016.delta_current_source",input.delta.after,input.source_pin,"exact_source_delta.after");
  eq("B017.delta_previous_source",input.delta.before,{bytes:api.previous_source_bytes,git_blob:api.previous_source_git_blob,sha256:api.previous_source_sha256},"exact_source_delta.before");
  eq("B018.delta_span_count",input.delta.operation_count,1,"exact_source_delta");
  eq("B019.delta_inverse_scope",[input.delta.inverse_exact,input.delta.finite_or_proof_evaluations],[true,0],"adopted exact inverse, no replay");
  eq("B020.delta_pending_cells",input.delta.all_concrete_cells_pending,true,"exact_source_delta");
  eq("B021.manifest_target",input.manifest.target_source,input.source_pin,"source_manifest");
  eq("B022.manifest_parent",input.manifest.parent,pub.parent,"source_manifest");
  eq("B023.manifest_prefix",input.manifest.prefix,pub.prefix,"source_manifest");
  eq("B024.subject_readback",input.subject_readback.status,"PASS","independent subject readback");
  eq("B025.subject_paths",input.subject_readback.paths,29,"independent subject readback");
  eq("B026.subject_sole_parent",input.subject_parents,[pub.parent],"actual commit metadata");
  eq("B027.companion_readback",input.companion_readback.status,"PASS","independent companion readback");
  eq("B028.companion_paths",input.companion_readback.paths,3,"independent companion readback");
  eq("B029.companion_sole_parent",input.companion_parents,[pub.commit],"actual companion commit metadata");
  eq("B030.closure_current_target",closure.target.source,input.source_pin,"import_closure.target");
  eq("B031.closure_counts",[closure.accepted_dependency_modules,closure.required_dependency_modules,closure.modules.length,closure.target_closure_modules],[13,13,13,14],"accepted closure descriptors only");
  eq("B032.pending_FULL_array",closure.pending_FULL_dependency_modules,[],"import_closure; actual array type preserved");
  eq("B033.direct_imports",closure.direct_imports,["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"],"import_closure");
  eq("B034.unique_imports",new Set(closure.modules.map(x=>x.module)).size,13,"import_closure");
  eq("B035.target_uncompiled",[closure.target.object,closure.target.compiled],[null,false],"import_closure.target");
  eq("B036.reused_imports_no_execution",[closure.old_import_compiles,closure.old_import_replays,closure.activation_authorized],[0,0,false],"import_closure");
  const core=closure.modules.find(x=>x.module==="P196.FoldedDFAMonitor.FinitePrefixCertificate.Core");
  eq("B037.Core_source",[core.source_bytes,core.source_git_blob,core.source_sha256],[8142,"e2f8778a589af0f6ff302d2490cbb5a00c8d3ade","b0f93556db2b4dbf8674b9c9789b5052a537dc00f726cfe89db0f64a29148150"],"unchanged accepted Core descriptor");
  eq("B038.Core_object",[core.object_bytes,core.object_sha256],[280296,"ef1b6bf39f119f41f6d870ebdfd48ff4f3f57b5cce51a339391ec04eb1708b63"],"unchanged accepted Core descriptor");
  yes("S001.generic_excerpt_exact",input.source_text.includes(input.generic_text),"current source contains exact published generic excerpt");
  yes("S002.Bool_Iff_signature",input.primary_bool.includes("theorem and_eq_true_iff {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true :="),"Lean 4.19 primary Bool source");
  yes("S003.reflection_signature",input.primary_prelude.includes("theorem of_decide_eq_true [inst : Decidable p] : Eq (decide p) true → p"),"Lean 4.19 primary Prelude");
  yes("S004.successor_add_signature",input.primary_nat.includes("theorem succ_add : ∀ (n m : Nat), (succ n) + m = succ (n + m)"),"Lean 4.19 primary Nat source");
  yes("S005.explicit_codegen_gate",input.primary_basic.includes("!preDef.kind.isTheorem && !preDef.modifiers.isNoncomputable"),"Lean 4.19 elaborator");
  yes("S006.explicit_nonrecursive_branch",input.primary_main.includes("if preDef.modifiers.isNoncomputable then\n            addNonRec preDef\n          else\n            addAndCompileNonRec preDef"),"Lean 4.19 elaborator");
  yes("S007.noncomputable_tag_limit",input.primary_attr.includes("It is currently not used by the code generator."),"Lean 4.19 primary tag API");
  yes("S008.downstream_computational_use",input.downstream.includes("(ThirdPreimageMinimization0001.quotientTransitions.getD (thirdOf q) #[]).getD symbol 0"),"retained UniformThird1508 source");
  for(let i=0;i<api.endpoint_statements.length;i++) yes("S009.endpoint_statement_"+i,input.source_text.includes(api.endpoint_statements[i]),"exact current public endpoint text");
  eq("S010.semantic_observations",input.observations.observations.length,14,"independent manual generic/interface observations");
  eq("S011.no_unresolved_findings",input.observations.unresolved_findings,[],"independent semantic review");
  eq("S012.no_source_execution",input.calls,{compiler:0,proof:0,finite_evaluator:0,original:0,observer:0,decoder:0,archive:0,ref:0,activation:0},"current reviewer scope");
  eq("H001.failure_context_commit",api.Root_failure_commit,"e65a89d81e62d0a949b7f309db5f09e38fb80074","previous saved failure only");
  eq("H002.failure_scope_closed",api.old_actual_closed,{original:1,observer:1,decoder:1,archive:0},"closed actual failure scope");
  eq("H003.no_localization",[api.failed_declaration,api.prior_recursive_fix_success,api.saved_failure_has_accepted_object],["UNKNOWN","NOT_INFERRED",false],"saved OOM evidence boundary");
  eq("H004.syntactic_bounds_only",[api.syntactic_check_size_bound_only,api.kernel_memory_bound_proved,api.native_memory_bound_proved,api.performance_claim,api.measured_runtime],[true,false,false,false,false],"source_API resource claims");
  eq("H005.prior_proofs_not_replayed",api.prior_source_checks_replayed,0,"prior accepted source/API reuse");
  eq("H006.reviewer_incident_closed",input.reviewer_incident.status,"RESOLVED_REVIEWER_ONLY","preserved cached-read selector incident");
  return {schema:"p196.independent.third1675803.current_metadata_checks.v1",status:rows.every(x=>x.pass)?"PASS":"FAIL",checks:rows,successful_comparisons:rows.filter(x=>x.pass).length,failed_comparisons:rows.filter(x=>!x.pass).length,subject_execution:false,finite_evaluation:false};
}
