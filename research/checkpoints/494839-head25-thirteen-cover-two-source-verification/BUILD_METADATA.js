function buildHead13Metadata(input,pinText){
 const clone=v=>JSON.parse(JSON.stringify(v));
 const b=input.baseline,c=input.contract,f=c.official_forward;
 const api={
  schema:f.api_schema,status:f.api_status,
  selected_modules:clone(f.selected_modules),
  original_objects:[clone(f.original_row)],
  batches:{forward_official:clone(f.batch)},
  batch_contracts:{forward_official:clone(f.batch_contract)},
  metadata_bindings:clone(f.metadata_bindings),
  counts:clone(f.counts),
  provenance_binding:clone(f.provenance_binding),
  provenance_review:clone(f.provenance_review),
  historical_original_row:clone(input.forwardProposal.historical_original_row),
  historical_qualified_forward_original:clone(b.qualified_forward_original),
  current_binding_status:"PUBLISHED_EXACT_SOURCE_AND_RAW_OBJECT_PROVENANCE_BINDING_APPROVED",
  raw_decode_and_identity_verification:"MANDATORY_PENDING_BEFORE_INSTALL",
  runtime_contract:clone(input.contractPin),
  qualification:f.note,
  raw_verification_completed:false,new_source_compiles:0,old_proof_replays:0,
  original_payload_actions:0,canonical_acceptance:false,ledger_adoption:false
 };
 const apiText=JSON.stringify(api,null,2)+"\n",apiPin=pinText(apiText);
 const history={
  schema:c.subject_history_schema,
  status:"EXPLICIT_TWO_FIRST_INVOCATIONS_NO_OBSERVED_FAILURE_CLAIM",
  subjects:c.subjects.map(s=>({
   module:s.module,current_source:clone(s.source),previous_source:clone(s.previous_source),
   prior_status:s.prior_status,verification_kind:s.verification_kind,preparation_kind:s.preparation_kind,
   source_changed:false,original_subject_invocation_observed:false,original_failure_claimed:false,
   new_source_invoked:false,successful_original_recompile:false,source_peer:clone(c.source_review)
  })),
  counts:{current_source_first_invocations:2,observed_failure_repair_invocations:0,qualification_gap_reverifications:0,accepted_original_recompiles:0},
  original_native33_result:clone(input.native33ResultPin),
  prior_subjects_must_be_disjoint:true,source_readiness:clone(c.source_projection),
  canonical_acceptance:false,ledger_adoption:false,native195_raw_objects_adopted:0
 };
 const historyText=JSON.stringify(history,null,2)+"\n",historyPin=pinText(historyText);
 const r=clone(b);
 r.schema=c.restoration_schema;r.status=c.restoration_status;r.ready=false;
 r.repository=c.repository;
 r.source_checkpoint=c.source_checkpoint;
 r.source_checkpoint_note="CP209 is the fixed base only. The two current source bodies and their exact metadata are staged separately; source presence at the base is not assumed.";
 r.source_checkpoint_role=c.source_checkpoint_role;
 r.source_checkpoint_provenance={base_checkpoint:c.source_checkpoint,role:"BASE_ONLY",source_presence_at_base:"NOT_ASSUMED",authority:clone(input.contractPin),separately_pinned_sources:c.subjects.map(s=>({module:s.module,source:clone(s.source)})),separately_pinned_source_reviews:[clone(c.source_review)],retained_prior_base_provenance:clone(b.source_checkpoint_provenance)};
 r.baseline_restoration=clone(input.baselinePin);
 r.source_packet={
  source_import_print_projection:clone(c.source_projection),cone_index:clone(input.coneIndexPin),cone_handoff:clone(input.coneHandoffPin),
  runtime_contract:clone(input.contractPin),source_peer:clone(c.source_review),source_peer_handoff:clone(c.source_peer_handoff),closed_source_API:clone(c.closed_source_API),
  corrected_author13_API:clone(input.correctedAuthorApiPin),called_type_metadata_amendment:clone(input.apiAmendmentPin),
  independent_cone_comparison:clone(input.coneComparisonPin),independent_original_metadata_comparison:clone(input.originalComparisonPin),
  scope:"EXACT_TWO_HEAD25_THIRTEEN_COVER_SOURCES",
  review_scope:"Reuse the closed 5001-check source/math/API peer. New work checks source/import/original metadata only; no finite predicate or proof evaluation.",
  prior_source_peer_pending_snapshot_retained:true,subject_history:historyPin
 };
 r.scope=clone(c.scope);r.subjects=clone(c.subjects);r.imports=clone(c.imports);
 r.external=clone(input.manifest.external_toolchain_modules);
 r.original_objects=clone(c.original_objects.filter(o=>o.qualification!=="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY"));
 r.source_reviews=[clone(c.source_review)];
 r.required_synthetic_cases=c.required_synthetic_cases;
 r.stage_needs={...clone(c.stage_needs),metadata_files:c.stage_needs.required_aliases.length};
 r.method={
  inventory_projection:"Exactly two unchanged source headers and six fully qualified printed declarations; complete59-module closure with50 foundation and7 other original imports.",
  mathematical_source_review:"The existing5001 source/math/API peer and corrected called-API amendment are reused. No classifier, transition or kernel proof is evaluated.",
  original_identity_policy:"All54 non-Forward original rows selected from Core1 remain exact. GuardedForward and PrefixTreeMembership append from the frozen inherited inventory without qualification changes. Forward alone uses the explicitly approved identical-source/identical-raw official producer row.",
  recent_identity_policy:"Native33 f2cf0809, its selected2 records, full33-outcome history and all ten metadata filenames remain unchanged. Official Forward uses a separate one-batch API and five original files.",
  historical_identity_policy:"Full foundation bundle, prior_official, authentication basis, prior Std2 and historical qualified Forward descriptors and all bounds remain unchanged.",
  subject_history_policy:"Two first invocations, no observed failure repair and no qualification-gap reverification. Active small11 is unchanged.",
  controller_inspection:"No controller or fixture invocation; executable gates and immutable activation remain separate.",
  original_payload_work:"NONE"
 };
 r.qualification={
  current_verification:"Both exact current sources remain NOT_INVOKED.",
  original_objects:"Exact original source/raw/transport/process/axiom/cost/qualification records are retained. All raw installation gates remain mandatory.",
  foundation_bundle:"Complete50-row Core1 foundation bundle is unchanged, including archive, cache, locator and bounds.",
  historical_authentication:"Historical official, Std2 and qualified Forward descriptors remain exact. The later approved Forward producer binding is separately recorded.",
  approved_Forward_overlay_only:true,
  GuardedForward:"QUALIFIED_LOCAL_PASS",
  PrefixTreeMembership:"QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING",
  native195:"No Native195 unresolved object is adopted.",
  mathematical_limit:"Native preparation only; no cap conclusion, new provider theorem or P196 verdict.",
  original_shorter4238:"Consumed; outcome UNOBSERVED. No attempt/result access and no retry.",
  raw_verification_completed:false,canonical_acceptance:false,ledger_adoption:false,small11_unchanged:true,ready:false
 };
 r.history={
  complete_predecessor_restoration:clone(input.baselinePin),
  complete_previous_history:clone(b.history),
  previous_source_checkpoint:b.source_checkpoint,previous_source_checkpoint_provenance:clone(b.source_checkpoint_provenance),
  previous_source_packet:clone(b.source_packet),previous_subjects:clone(b.subjects),previous_scope:clone(b.scope),
  previous_subject_history:clone(b.subject_history),previous_source_reviews:clone(b.source_reviews),
  previous_qualification:clone(b.qualification),previous_method:clone(b.method),previous_stage_needs:clone(b.stage_needs),
  historical_Forward_original_row:clone(input.forwardProposal.historical_original_row),
  approved_Forward_provenance_binding:clone(f.provenance_binding),
  approved_Forward_provenance_review:clone(f.provenance_review),
  official_Forward_publication:clone(f.metadata_bindings.RECENT_FORWARD_OFFICIAL_PUBLICATION_JSON||f.metadata_bindings["RECENT_FORWARD_OFFICIAL_PUBLICATION.json"]),
  complete_Native33_history_retained:clone(input.native33Api.prior_native33_complete_history),
  source_projection:clone(c.source_projection),original_reuse:clone(c.original_reuse),
  source_API_original_pending_flags:"Preserved in the exact original cone/author packet. The later closed5001 source peer and API amendment are separately bound.",
  active_small11_restoration_unchanged:clone(input.small11Pin),
  shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_NO_RETRY_NO_RESULT_INTAKE"
 };
 r.subject_history=history;
 r.execution={metadata_projection_method:"Pure immutable JSON/source-header/full-record comparisons only.",compiler_invocations:0,subject_invocations:0,controller_invocations:0,fixture_invocations:0,original_object_payload_reads:0,original_archive_opens:0,original_artifact_requests:0,transition_or_census_evaluations:0,host_probes:0,ref_actions:0};
 r.forward_official_originals_api=apiPin;
 r.selected_forward_official_modules=clone(f.selected_modules);
 r.forward_official_originals=[clone(f.original_row)];
 r.prior_forward_official_verifications={forward_official:clone(f.batch)};
 r.forward_official_metadata_bindings=clone(f.metadata_bindings);
 r.forward_provenance_binding=clone(f.provenance_binding);
 r.forward_provenance_review=clone(f.provenance_review);
 r.dependency_order=clone(c.dependency_order);r.original_order=clone(c.original_order);
 r.runtime_routes={branch:c.branch,workflow:c.workflow,owned_prefix:c.owned_prefix,protocol_prefix:c.protocol_prefix};
 const restorationText=JSON.stringify(r,null,2)+"\n";
 return {api,apiText,apiPin,subjectHistory:history,subjectHistoryText:historyText,subjectHistoryPin:historyPin,restoration:r,restorationText,restorationPin:pinText(restorationText)};
}
