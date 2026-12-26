function buildSevenRestoration(I,P,D){
 const clone=x=>JSON.parse(JSON.stringify(x)),before=I.baseline.value,v=clone(before),S=P.projection;
 v.schema="p196-clock-boundary-seven-original-import-restoration-v1";
 v.status="FROZEN_SEVEN_SOURCE_VERIFICATION_WITH_EXACT_ORIGINALS";v.ready=false;
 v.source_checkpoint=I.checkpoint.commit;
 v.source_checkpoint_note="All seven current source texts were read in full at CP145. Their physical paths preserve earlier checkpoint attribution; the witness was added at CP145. This metadata does not alter or activate any CI cohort.";
 v.source_checkpoint_provenance={commit:I.checkpoint.commit,tree:I.checkpoint.tree,sole_parent:I.checkpoint.parents[0],publication:I.checkpoint.publication,inherited_source_aliases:I.checkpoint.aliases,committed_source_readbacks:I.source_readbacks};
 v.baseline_restoration=I.baseline.pin;
 v.official_success_authentication_basis=I.basis.pin;
 v.source_packet={combined_inventory:D.projection,metadata_comparison:D.comparison,projection_utility:D.utility,std2_consumer_api:I.std2_api,closed_source_reviews:S.source_reviews};
 v.scope=clone(S.scope);v.subjects=clone(S.subjects);v.imports=clone(S.imports);v.external=clone(S.external);
 v.foundation_bundle.selected=clone(P.foundation);v.original_objects=clone(P.original_objects);
 v.selected_official_modules=[];v.selected_std2_modules=[I.appended_std2_row.module];
 v.prior_std2_verification=clone(I.prior_std2_verification);
 v.source_reviews=[...new Map(S.source_reviews.flatMap(r=>[r.review,r.comparison]).map(p=>[p.git_blob,clone(p)])).values()];
 v.stage_needs={
 current_sources:S.subjects.map(s=>({path:s.stored_source,...s.source})),current_source_count:7,
 required_gate_metadata:["RESTORATION.json","OFFICIAL_AUTHENTICATION_BASIS.json"],
 official_authentication_basis:I.basis.pin,
 prior_std2_metadata:{result:I.prior_std2_verification.result,authentication:I.prior_std2_verification.authentication,retention:I.prior_std2_verification.custody.retention,root_review:I.prior_std2_verification.custody.root_review,publication:I.prior_std2_verification.custody.publication},
 single_shared_import_root:{originals:87,new_destinations:7,total:94},
 compile_order:S.subjects.map(s=>s.module),new_source_axiom_commands:16,required_synthetic_cases:36,
 selected_official_modules:[],selected_std2_modules:[I.appended_std2_row.module],
 full_historical_authentication_records_preserved:true,bounded_std2_gzip_and_raw_verification_required_before_installation:true,
 no_existing_source_rebuilds:true,no_active103_dependency:true,
 controller_workflow_configuration_and_fixture_scope:"RUNTIME_AUTHORING_PENDING",
 candidate_readiness_and_root_activation:"PENDING",
 branch:"ci/494839-clock-boundary-seven-source-verification",
 workflow:".github/workflows/p196_clock_boundary_seven_source_verification.yml"
 };
 v.method={inventory_projection:"Exact seven current source texts/imports/axiom commands and all86 selected historical original records independently match the immutable94bde basis; the current source texts were fully read at CP145.",mathematical_source_review:"Existing closed full source/math/API peers reused; no closed mathematics, finite census, selector, model, or proof was repeated.",original_identity_policy:"All86 historical original records, qualifications and import lists are unchanged. Exactly one original Std2 success is appended with its complete original cost and printed axioms.",original_payload_work:"NONE"};
 v.qualification={new_sources:"All seven sources remain NOT_INVOKED; source review does not assert kernel acceptance.",original_objects:"Fifty original foundations and36 other historical originals remain exact; one separately authenticated original Std2 success is imported without replay. None of the four historical official subjects is selected.",std2_original:"Committed gzip custody is closed. Bounded gzip decode plus complete expected raw size/SHA256/Git identity verification are mandatory before installation or reuse and have not been performed by this metadata work.",no_authentication_reclassification:true,inherited_foundation_bundle:"The unchanged native34 outer/inner descriptors, members and metadata bounds are retained; only the selected foundation projection changes.",ready:false};
 v.history={
 complete_predecessor_restoration:I.baseline.pin,predecessor_source_checkpoint:before.source_checkpoint,
 complete_official_authentication_basis:I.basis.pin,complete_previous_history:clone(before.history),
 complete_previous_source_packet:clone(before.source_packet),
 previous_configuration_fields_preserved_in_predecessor_and_whole_inverse:true,
 previous103_source_records_and_scope_preserved_in_predecessor:true,active103_unchanged:true,
 original_historical_official_success_batches_unchanged:true,
 prior_std2_complete_original_result:I.prior_std2_verification.result,
 prior_std2_both_original_successes_retained:true,
 unused_std2_source_and_object:"ClockZeroTwoRowSuffixFinite is preserved in original custody/history but excluded from this graph and restoration."
 };
 return v;
}
