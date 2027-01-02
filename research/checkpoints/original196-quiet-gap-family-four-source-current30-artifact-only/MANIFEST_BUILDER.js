function buildFamilyFourManifest(B) {
 const m=JSON.parse(B.current33_manifest.text),pr=JSON.parse(B.providers.text),cat=JSON.parse(B.catalog.text);
 const specs=JSON.parse(B.target_specs.text),drivers=JSON.parse(B.driver_specs.text),review=JSON.parse(B.source_review_map.text);
 const budget=JSON.parse(B.budget.text),model=JSON.parse(B.control_metadata.text),rows=pr.accepted_pairs.concat(pr.compiled_proof_providers);
 m.status="PREPARED_NOT_FROZEN_NOT_ACTIVATED";m.owner_anchor=model.owner;m.prefix=model.prefix;m.claim_marker=model.claim;
 m.workflow_path=".github/workflows/"+model.stem+".yml";m.workflow_job_name="Original196 quiet-gap family four current30 artifact-only";
 for(const k of ["controller","launcher","action","workflow"])m[k+"_identity"]=B[k].identity;
 m.source_catalog=B.catalog.identity;m.provider_catalog=B.providers.identity;m.excluded_prior_source_ids=model.excluded;
 m.prior_source_current_disposition="FOUR_FRESH_FAMILY_SOURCES_EXACT_CURRENT30_NO_REPLAY";
 m.source_selection={schema:"P196_FAMILY_FOUR_FRESH_CURRENT30_SOURCE_SELECTION_V1",source_count:4,
   source_order:specs.map(t=>({module:t.module,source:t.source})),inline_audit_vector:[10,4,4,3],imported_audit_vector:[10,4,4,3],
   imported_full_type_vector:[10,6,7,3],source_diagnostic_vector:[0,0,0,0],selected_target_dependencies:cat.selected_target_dependencies,
   native_entries_at_preparation:0,data_only_targets:[],
   scope:"Four exact reviewed family statements: k=4 parent obstruction, positive-padding inverse-stock grammar, a necessary SAME-successor counted-base parent, and uniform two-original-step exclusion for the explicit nineParent branch. No new joint-fibre uniqueness or literal196 all-time safety claim.",
   drivers:specs.map(s=>({module:s.module,identity:drivers[s.module].identity,types:s.type_checks,inline_audits:s.audits,imported_audits:s.imported_audits}))};
 m.provider_policy={count:30,required_union:30,retained_unused:0,full_union_after_all_selected_PASS:34,source_union:pr.authorities.source_union,authorities:pr.authorities,
   source_object_bytes_unchanged:true,project_source_compiles:0,project_source_replays:0,archive_donors:0,
   raw_Git_objects:rows.filter(x=>x.transport.kind==="RAW_GIT").length,bounded_zlib_objects:rows.filter(x=>x.transport.kind==="BOUNDED_ZLIB_GIT").length,
   foundation_compressed_payload:rows[0].transport.payload,foundation_original_object:rows[0].object,source_bytes:pr.source_bytes,object_bytes:pr.object_bytes,
   legacy_qualification:"The complete executed original33 qualification catalogue is validated in its literal historical context. Exactly29 selected full rows are installed; its four unselected modules remain historical evidence only. The thirtieth family row joins its original three-stage PASS to the later complete RAW physical readback. No accepted compiler or checker replay.",
   compiled_original_FULL_PASS_providers:pr.compiled_proof_providers.map(x=>({module:x.module,source:x.source,object:x.object})),
   qualification:"All30 exact original copy qualifications are required before the four fresh-source binding wait."};
 m.read_only_route={...m.read_only_route,normal_all_PASS_GETs:408,conservative_ungated_GET_bound:525,static_identity_superset_count:300,copy_blob_reads:60,
   fixed_miscellaneous_allowance:16,binding_wait_normal:9,binding_wait_maximum:104,entry_revalidations:12,artifact_metadata_normal:11,artifact_metadata_maximum:33,
   qualification:"Inherited286-identity superset plus14 new pinned catalogue/policy/family records. Metadata caches prevent repeated qualification reads. Only30 selected sources and object payloads are installed. No original job-log or archive endpoint is authorized. Existing750/150 guards and finite deadline still control actual entry."};
 m.artifact_accounting={probe:1,initial_context_metadata:1,per_entered_target_compile:1,per_entered_target_final_result:1,all4_target_artifacts:8,cohort_final:1,
   maximum_modeled_controller_artifacts:11,separate_workflow_fallback:1,maximum_modeled_total_artifacts:12,maximum_controller_artifacts:15,maximum_including_fallback:16,
   overwrite:false,denial_stops_fallback:true};
 m.execution_budget={model:B.budget.identity,bounded:true,maximum_native_processes:12,source_count:4,stages_per_entered_target:3,
   maximum_target_reserve_seconds:5260,final_reserve_seconds:1010,entry_cutoff_after_actual_job_start:13530,
   qualification:"256 native-stage patterns and5 cutoff prefixes (1280 cases), sole selected edge4<-2. Native1200s/8GiB/one-thread,750/150 requests,19800s cohort,21600s job and15+1 artifact caps remain literal. Completion of all sources is not guaranteed."};
 m.root_binding_details={...m.root_binding_details,source_binding_count:4,current_admission_schema:model.admission,
   admission_delimiters:["<!-- "+model.admission+" -->","<!-- /"+model.admission+" -->"],
   creation:"Root supported create_file without SHA for exactly four fresh global source paths after the actual original run, validated probe and exact30-copy context. Each complete success/readback and sole-added commit is required.",
   stage_witness:"Targets1/2/3 import copied providers only. Target4 imports target2 and requires its same-run compiler, same-object official checker, exact full-type imported audits and both immutable artifact carriers. No continuation or replay is authorized.",
   typed_renderer:B.renderer.identity};
 m.activation_policy={...m.activation_policy,sole_added_activation_file:model.prefix+"/ACTIVATE.json"};
 m.review_evidence={executed_control_basis:{controller:B.current33_controller.identity,prepared_manifest:B.current33_manifest.identity,INDEX:B.current33_index.identity,retained_native_receipt:B.first89_receipt.identity},
   original_qualification_bases:JSON.parse(B.current33_manifest.text).review_evidence.original_qualification_bases,
   exact_delta:B.controller_delta.identity,source_review:review,family_original_helper:B.family_original_helper.identity,family_physical_helper:B.family_physical_helper.identity,
   current30_selection_helper:B.wrapper_helper.identity,copy_checker:B.copy_checker.identity,copy_checks:B.copy_checks.identity,copy_check_input_map:B.copy_check_input_map.identity,
   current_distinct_control_review:null,
   author_checks:"Actual immutable record and physical predicates, exact inverse/function comparisons, source-loop metadata, literal imported drivers, actual renderer/typed admission fixtures and finite bounds are preserved in the final API. Python and native remain unexecuted locally.",
   qualification:"Four closed source peers, zero native entries. Root alone may close current control and fill only the declared three freeze fields."};
 m.preparation={object_payloads_acquired:0,accepted_provider_compiles:0,accepted_provider_replays:0,native_processes:0,source_entry_claims:0,ref_mutations:0,
   source_text_readbacks:4,copied_source_text_identities_bound:30,source_status:"FOUR_EXACT_SOURCE_REVIEWS_CLOSED_NATIVE_PENDING",distinct_source_native_entries:0,Python_fixture_execution:"UNEXECUTED",
   qualification:"Only immutable saved UTF8 evidence and inert blobs. Physical binary provenance remains the completed Root readback; no new artifact acquisition."};
 return m;
}
