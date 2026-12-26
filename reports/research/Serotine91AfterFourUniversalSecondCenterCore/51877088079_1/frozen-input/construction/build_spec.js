
const cfg=load("UniversalCoreConfig"),base=load("UniversalBaseCenterPairPacketParsed");
const previous=JSON.parse(base.files["input.json"]),spec=JSON.parse(base.files["input.json"]);
const meta=JSON.parse(load("UniversalOwner:metadata").structuredContent.content);
const reviewRaw=load("UniversalOwner:review").structuredContent.content;
const review=JSON.parse(reviewRaw),classification=load("UniversalDependencyClassification");
const centers=load("UniversalOrdinaryOriginalLedgerParsed").accepted_imports;
const phase=load("PhaseFiveCoreActualAcceptedImport");
eq(centers[0].original_dependencies,previous.expected_all_dependencies,"center original context baseline");
eq(centers[1].original_dependencies,previous.expected_all_dependencies,"ordinary original context baseline");
eq(phase.original_dependencies,previous.expected_foundation_dependencies,"phase Foundation identity");
const scope={
 new_module_count:1,per_module_endpoint_counts:[1],new_endpoint_count:1,new_native_processes:3,
 old_module_count:6,old_native_processes:0,semantic_old_module_count:4,
 project_import_closure_count:5,staged_project_module_count:7,
 staged_provenance_only:classification.restoration,
 semantic_dependency_modules:classification.semantic,
 original_center_batch_context_count:3,original_center_batch_target_count:2,
 original_center_batch_selected_indices:[0,1],original_phase5_context_count:1,
 groups:cfg.scope_text
};
const sourceReview={
 status:"PASS_INDEPENDENT_SOURCE_API_FULL1_WITH_GENUINE_CONTEXTS_BOUND",
 reviewers:["support_witness_lean"],source_commit:cfg.source_owner,
 source_sha256:meta.source.sha256,audit_sha256:meta.audit.sha256,full_types:1,
 native_status:"NEW_FULL_CORE_REQUIRES_ORIGINAL_COMPILE_REPLAY_AUDIT",
 dependency_status:"SIX_GENUINE_ACCEPTED_OBJECTS_BOUND_WITH_ORIGINAL_BATCH_PREFIX",
 review_artifact:{git_blob:cfg.source_review_blob,
  url:"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+cfg.source_review_blob,
  ...textPin(reviewRaw)},
 local_review_path:"reviews/ElevenSixFourteenAfterFourUniversalSecondCenterCore/support_source_review.json",
 mathematical_review_check_count:review.independent_check_count,
 mathematical_review_finding_count:review.mathematical_finding_count,
 source_authorship:"direct196_frontier",controller_authorship:"verification_route",
 independent_controller_reviewer:"root",final_controller_review:"NOT_YET_PERFORMED",
 source_review_scope:"STATIC_SOURCE_API_MATH_FULL_CORE_NOT_EXECUTED",
 raw_review_status_is_preserved_in_payload:true,scope
};
const short=cfg.module.split(".").pop();
spec.schema="p196-r91-"+cfg.slug+"-input-v1";
spec.branch=cfg.branch;
spec.modules=[{
 module:cfg.module,endpoints:meta.endpoints,audit_layout:meta.audit_layout,
 audit_header:meta.audit_header,type_examples:meta.type_examples,
 source:{path:"sources/"+short+".lean.txt",original_commit:cfg.source_owner,
  original_path:cfg.source_directory+"/"+short+".lean.txt",bytes:meta.source.bytes,sha256:meta.source.sha256},
 imports:meta.imports,audit_path:"audits/"+short+".lean.txt",
 audit:{original_commit:cfg.source_owner,original_path:cfg.source_directory+"/ImportedAudit.lean.txt",
  bytes:meta.audit.bytes,sha256:meta.audit.sha256},
 source_review:sourceReview,mathematical_group:"after_four_universal_second_center_core"
}];
spec.source_review={...sourceReview,source_review_count:1};
spec.new_endpoint_groups={after_four_universal_second_center_core:meta.endpoints};
spec.scope=scope;
spec.center_batch_acceptances=centers;
spec.phase5_core_acceptances=[phase];
spec.expected_center_original_dependencies=centers[0].original_dependencies;
spec.semantic_dependency_modules=classification.semantic;
spec.restoration_only_modules=classification.restoration;
spec.expected_all_dependencies={
 ...previous.expected_all_dependencies,
 ...Object.fromEntries(centers.map(p=>[p.module,identity(p)])),
 [phase.module]:identity(phase)
};
delete spec.same_scope_retry;
spec.controller_model={
 baseline_candidate:"a239c8e8531b4728d044c3d84f15da5d5041034e",
 baseline_directory:base.directory,
 baseline_genuine_carrier:"121dcda229eed6a4fe49c05f76ee75a1893007d9",
 baseline_original_run:51860485470,
 baseline_packet:textPin(load("UniversalBaseCenterPairPacketBody")),
 baseline_payload_subtree:"8a58c0f38c807372c3bb724a9c6421c7adc8f4f2",
 baseline_final_controller_review:load("UniversalOrdinaryOriginalLedgerParsed").controller_review,
 baseline_prior_failure_preserved:true,
 required_restoration_mode:"ORIGINAL_BATCH_CONTEXT_WITH_ACCEPTED_PREFIX",
 original_context_counts:{NineTailStep:1,MirroredNineTailStep:1,center_batch:3,Phase5C:1},
 original_center_module_order:centers[0].original_module_order,
 original_center_expected_prefix_by_index:centers.map(p=>p.expected_prior_targets),
 both_center_descriptors_verbatim:true,phase5_descriptor_verbatim:true,
 actual_execution_helper:previous.controller_model.actual_execution_helper,
 driver_native_call_block:previous.controller_model.driver_native_call_block,
 inherited_runtime_and_original_foundation_transport_unchanged:true,
 copied_descriptor_count:{NineTailStep:15,MirroredNineTailStep:15,each_center_index:16,Phase5C:15},
 full_original_intake_ledgers_retained:true,
 new_sources_compiled_by_author:0,controller_executions_by_author:0,old_native_stages:0,
 controller_authorship:"verification_route",source_authorship:"direct196_frontier",
 independent_source_reviewer:"support_witness_lean",independent_controller_reviewer:"root",
 activation_owner:"root",inventory_frozen:[cfg.module],source_is_generic_core:true
};
check(!JSON.stringify(spec).includes("PENDING"),"operational input readiness guard");
check(Object.keys(spec.expected_all_dependencies).length===6,"old6 map");
store("UniversalSpec",spec);store("UniversalScope",scope);store("UniversalSourceReviewSummary",sourceReview);
return {input:textPin(jsonText(spec)),scope,unchanged_sections:Object.keys(previous).filter(k=>k in spec&&canon(previous[k])===canon(spec[k]))};
