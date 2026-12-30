function assembleNative33(input,H) {
 const clone=x=>JSON.parse(JSON.stringify(x));
 const flat=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const {base,e5,readiness,index,recent,subjectHistory,std2Bindings,sources,pins,reviews}=input;
 const m=clone(base), count=readiness.counts;
 const subjects=index.sources.map((r,i)=>{
   const prior=subjectHistory.subjects.find(x=>x.module===r.module), source=sources[r.pin.git_blob];
   if(!prior||!source||!eq(H.pin(source.text),r.pin))throw Error("source/history identity "+r.module);
   const commands=source.text.split("\n").filter(x=>/^#print axioms /.test(x));
   const namespaces=[...source.text.matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]);
   return {module:r.module,source:clone(r.pin),stored_source:r.path,imports:clone(r.imports),
     namespace:namespaces[0]||"",namespaces,source_print_commands:commands,
     printed_declarations:clone(r.printed_declarations),axiom_commands:clone(r.printed_declarations),
     planned_fully_qualified_print_commands:r.printed_declarations.map(x=>"#print axioms "+x),
     order:i,prior_status:prior.prior_status,status:"CURRENT_SOURCE_NATIVE_PENDING",
     current_verification_status:"NOT_INVOKED_IN_THIS_PROJECTED_SCOPE",
     verification_kind:prior.verification_kind,original_native195_record:clone(prior.original_native195_record),
     full_source_readback:true,source_projection_peer:flat(reviews.overlay)};
 });
 const foundations=readiness.originals.filter(x=>x.kind==="FOUNDATION").map(x=>clone(x.complete_retained_record));
 const others=readiness.originals.filter(x=>x.kind!=="FOUNDATION").map(x=>clone(x.complete_retained_record));
 const sourceReviews=[reviews.overlay,reviews.through27,reviews.through36,reviews.nocode].map(flat);
 m.schema="p196-through36-light-restoration-v1";
 m.status="COMPLETE_ORIGINAL_RESTORATION_33_SUBJECTS_PENDING";
 m.ready=false;
 m.source_checkpoint="ff5660cc8bb1df6d740ef097a1a7056a86014fd1";
 m.source_checkpoint_role="BASE_ONLY";
 m.source_checkpoint_note="CP175 is the fixed base only. All thirty-three current source texts are separately pinned; their presence at that base is not asserted.";
 m.source_checkpoint_provenance={
   base_checkpoint:m.source_checkpoint,role:"BASE_ONLY",source_presence_at_base:"NOT_ASSERTED",
   authority:{readiness:flat(pins.readiness),source_index:flat(pins.index),independent_overlay_review:flat(reviews.overlay)},
   separately_pinned_sources:subjects.map(x=>clone(x.source)),
   separately_pinned_source_reviews:clone(sourceReviews),
   retained_prior_base_provenance:clone(base.source_checkpoint_provenance)
 };
 m.baseline_restoration=flat(pins.base);
 m.source_packet={
   source_import_print_projection:flat(pins.index),readiness:flat(pins.readiness),
   companion_handoff:flat(pins.companionHandoff),companion_index:flat(pins.companionIndex),
   runtime_handoff:flat(pins.runtimeHandoff),runtime_index:flat(pins.runtimeIndex),
   independent_source_projection_review:flat(reviews.overlay),
   independent_source_projection_index:flat(pins.overlayIndex),
   independent_source_projection_handoff:flat(pins.overlayHandoff),
   source_reviews:clone(sourceReviews),scope:"EXACT_THIRTY_THREE_THROUGH36_LIGHT_SUBJECTS",
   review_scope:"Reuse the closed light declaration/import overlay peer and retained Through27, Through36 and NoCode proof peers. No proof or finite predicate was rerun.",
   original_readiness_pending_flags:"Historical readiness/source_overlay pending fields are preserved in the exact input; the later closed overlay peer is bound separately here.",
   subject_history:flat(pins.subjectHistory),recent_originals_api:flat(pins.recent)
 };
 m.scope={...clone(base.scope),subjects:33,original_dependencies:153,accepted191_dependencies:104,
   other_original_dependencies:49,total_modules:186,new_source_axiom_commands:200,
   planned_current_source_first_invocations:30,planned_qualification_gap_reverifications:3};
 m.subjects=subjects;
 m.imports=clone(readiness.imports);
 m.external=clone(readiness.external);
 m.foundation_bundle=clone(base.foundation_bundle);m.foundation_bundle.selected=foundations;
 m.original_objects=others;
 m.selected_official_modules=["P196.W20ScalarT240.Terminal45TenNineCut","P196.W20ScalarT240.Terminal45TwelveFourteenCut"];
 m.prior_std2_verification=clone(e5.prior_std2_verification);
 m.selected_std2_modules=["P196.W20ScalarT240.ClockZeroThreeRowCellFinite"];
 m.std2_metadata_bindings=clone(std2Bindings);
 m.recent_originals_api=flat(pins.recent);
 m.selected_recent_modules=clone(recent.selected_modules);
 m.recent_originals=clone(recent.original_objects);
 m.prior_recent_verifications=clone(recent.batches);
 m.recent_metadata_bindings=clone(recent.metadata_bindings);
 m.subject_history=clone(subjectHistory);
 m.source_reviews=sourceReviews;
 m.required_synthetic_cases=37;
 const stage=clone(base.stage_needs);
 Object.assign(stage,{
   current_sources:subjects.map(x=>x.stored_source),current_source_count:33,
   required_gate_metadata:["RESTORATION.json","OFFICIAL_AUTHENTICATION_BASIS.json","SUBJECT_HISTORY.json","RECENT_ORIGINALS_API.json",...Object.keys(std2Bindings),...Object.keys(recent.metadata_bindings)],
   single_shared_import_root:{originals:153,new_destinations:33,total:186},
   compile_order:subjects.map(x=>x.module),new_source_axiom_commands:200,required_synthetic_cases:37,
   selected_official_modules:clone(m.selected_official_modules),selected_std2_modules:clone(m.selected_std2_modules),
   selected_recent_modules:clone(m.selected_recent_modules),prior_std2_metadata:clone(e5.stage_needs.prior_std2_metadata),
   std2_metadata_bindings:clone(std2Bindings),recent_originals_api:flat(pins.recent),
   recent_metadata_bindings:clone(recent.metadata_bindings),subject_history:flat(pins.subjectHistory),
   branch:"ci/494839-through36-light-source-verification",
   workflow:".github/workflows/p196_through36_light_source_verification.yml",
   owned_prefix:"research/checkpoints/494839-through36-light-source-verification",
   planned_current_source_first_invocations:30,planned_qualification_gap_reverifications:3,
   bounded_std2_gzip_and_raw_verification_required_before_installation:true,
   bounded_recent_gzip_and_raw_verification_required_before_installation:true,
   no_accepted_original_recompiles:true,no_native195_raw_original_adoption:true,
   no_current_native47_subject_dependency:true,
   controller_workflow_configuration_and_fixture_scope:"SEPARATE_RUNTIME_CONTROLS_PENDING_FULL_EXECUTABLE_PEER",
   candidate_readiness_and_root_activation:"PENDING"
 });
 delete stage.no_current_native65_or_native195_or_sealed304_dependency;
 m.stage_needs=stage;
 m.method={
   inventory_projection:"Exact source-index order, all thirty-three complete immutable source headers and two hundred source-bound fully qualified print names; exact one hundred fifty-three original records and all186 import joins.",
   mathematical_source_review:"Reuse closed source/math/API reviews. This metadata assembly does not run Lean, a finite classifier, a recurrence or a prior extraction.",
   original_identity_policy:"All original records retain exact source/object/transport/cost/qualification fields. Full prior_official, official basis, qualified Forward and limits are unchanged from Forest7; the complete old Std2 descriptor is copied unchanged from e5b04.",
   recent_identity_policy:"The exact ten-row recent API selects five Native7, one Global96 and four Forest7 originals. Its thirteen pinned JSONs and six unchanged Std2 filenames are staged for authentication before mandatory bounded decode/raw identity verification.",
   subject_history_policy:"Thirty current source first invocations and three prior-process-pass global-receipt-gap reverifications remain pending. The Scaffold repaired predecessor history is preserved exactly; no failed or unobserved outcome is promoted.",
   controller_inspection:"No controller or fixture was executed by this metadata work. The old21fd source was read only to copy its six exact STD2_METADATA_PINS names and values.",
   original_payload_work:"NONE"
 };
 m.qualification={
   current_verification:"All33 current subjects remain uninvoked in this projected scope. Three have prior Native195 per-process passes but missing global receipts; they are current subjects and are never installed as retained originals.",
   original_objects:"All153 records preserve exact retained source/object/transport/cost/qualification fields. ActualPrefixForward remains QUALIFIED_LOCAL_DIAGNOSTIC_ONLY; official/canonical/ledger adoption is false.",
   foundation_bundle:"Complete archive, inner-stream, locator, member/byte counts and limits are unchanged from Forest7. Its selected records are the exact104 existing foundation records from readiness/e5b04.",
   recent_originals:"Ten exact successful original rows are authenticated from the immutable recent API; compressed and raw identity checks remain mandatory before installation. No raw object was read here.",
   historical_authentication:"Full prior_official and official authentication basis remain unchanged. Both historical selected official modules and the one selected Std2 original retain their complete prior history.",
   no_authentication_reclassification:true,
   native195:"No Native195 raw-recovered object is adopted as an original; all three qualification gaps and the Scaffold diagnosed-source successor history remain exact.",
   separate_native_scopes:"Current Native47 and all suffix/remaining22 work are outside this33-subject scope. No outcome is inferred from those separate scopes.",
   mathematical_limit:"The source set proves conditional actual carry/through36 restrictions. It does not instantiate missing shorter-provider certificates or assert cap existence/nonexistence.",
   old_subject_history:"The entire Forest7 predecessor, its source packet/checkpoint/qualification/subjects/history, and the selected e5b04 authentication provenance are preserved here or in the exact predecessor and whole inverse.",
   original_shorter4238:"Consumed; outcome UNOBSERVED. Neither its attempt nor results were accessed, and no retry was requested.",
   ready:false
 };
 m.history={
   complete_predecessor_restoration:flat(pins.base),predecessor_source_checkpoint:base.source_checkpoint,
   complete_previous_history:clone(base.history),previous_source_packet:clone(base.source_packet),
   previous_source_checkpoint_provenance:clone(base.source_checkpoint_provenance),
   previous_subjects:clone(base.subjects),previous_qualification:clone(base.qualification),
   complete_official_authentication_basis:clone(base.official_success_authentication_basis),
   exact_e5b04_original_pool_and_std2_history:flat(pins.e5),
   previous_original_records_preserved_without_modification:true,
   full_prior_official_and_basis_preserved:true,qualified_forward_and_limits_preserved:true,
   source_projection_history:{index:flat(pins.index),readiness:flat(pins.readiness),original_pending_flags_retained_in_those_inputs:true,closed_overlay_review:flat(reviews.overlay)},
   prior_recent_api_history:clone(recent.historical_recent65_preservation),
   current_three_gap_history:clone(subjectHistory.native195_global_receipt_gap)
 };
 m.execution=clone(base.execution);
 return m;
}