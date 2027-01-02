function buildManifest(I,U){
 const M=JSON.parse(I.basis_manifest),D=I.data,P=I.policy,oldReview=M.review_evidence;
 M.status="INERT_PREPARED_PENDING_DISTINCT_ROOT_CONTROL";
 M.prefix=D.scope.prefix;M.owner_anchor=D.scope.owner;M.claim_marker=D.scope.claim;
 M.workflow_path=".github/workflows/"+D.scope.stem+".yml";M.workflow_job_name=D.scope.job;
 for(const[k,ik]of [["controller_identity","controller"],["launcher_identity","launcher"],["action_identity","action"],["workflow_identity","workflow"],["source_catalog","catalog"],["provider_catalog","providers"]])M[k]=I.pins[ik];
 M.unentered_original_admissions=[D.scope.sourceIDs[0]];
 M.excluded_prior_source_ids=I.excluded;
 M.prior_source_current_disposition="ONE_HELD_FIRST_CONTINUATION_ONE_FRESH_KEYED_PARENT_CURRENT24";
 M.zero_entry_continuation_policy=P;M.zero_entry_continuation_policy_identity=I.pins.policy;
 M.source_selection={count:2,ordered_source_identities:D.catalog.sources.map(t=>t.source_identity),ordered_modules:D.catalog.sources.map(t=>t.module),audit_vector:[5,3],inline_audits:8,imported_audits:8,full_imported_type_vector:[6,4],full_imported_types:10,same_run_edges:D.catalog.selected_target_dependencies,fresh_target_indices:[2],continued_target_indices:[1],required_copied_union:24,retained_unused_copies:0,full_union_after_all_PASS:26,qualification:"Exact old mixed4 target4 b87 first-entry continuation, then the fresh aecf attachment. Original b87 remains UNENTERED_BLOCKED/0/null in the saved run; its first continuation uses the unchanged accepted Bad source/object. Fresh aecf requires b87 same-run compile, official kernel, exact typed imported driver and both immutable original carriers before local intent. No b832 recursive continuation, source replay, accepted rebuild, all-width/global196 claim, c18 or7ba selection."};
 const pp=M.provider_policy;
 pp.raw_Git_objects=20;pp.bounded_zlib_objects=4;pp.full_union_after_all_selected_PASS=26;
 pp.compiled_proof_modules=D.providers.compiled_proof_providers.map(p=>p.module);
 pp.current_exact_union_catalog=I.pins.providers;
 delete pp.accepted_safe_ancestry_copy_authority;
 pp.accepted_bad_singleton_copy_authority=D.providers.accepted_bad_singleton_copy_authority;
 pp.qualification="Canonical12 and the next11 exact proof-copy tuples are literal to the executed mixed4 context. The old SafeAncestry row is excluded; the twelfth proof row is the exact accepted BadSingleton source/object. Its original imported expected-name rejection remains literal. Separate Root adoption validates the already collected compiler/kernel/full11-type-driver results and corrected Audit namespace; separate original-object transport and full physical readback qualify the bounded zlib payload. No copied source is compiled, no accepted checker is rerun, no unused provider is installed.";
 M.read_only_route.qualification="All original finite HTTP/native/artifact/wall/denial guards remain unchanged. Only the exact b87 first-continuation contents path replaces the prior b832 allowance. Saved UTF8 records are fetched by their immutable Git blobs; no original job-log or artifact archive endpoint is read. Current b832 remains excluded and its held record is untouched.";
 delete M.read_only_route.additional_safe_metadata_pins;
 delete M.read_only_route.qualification_metadata_unique_pin_superset;
 M.read_only_route.historical_inherited_fixed_preparation_hydration_bound=122;
 M.read_only_route.additional_bad_original_metadata_pins=9;M.read_only_route.additional_bad_physical_metadata_pins=4;
 M.read_only_route.additional_zero_entry_pins=14;
 M.read_only_route.hydration_source_payload_reads=52;
 M.read_only_route.fixed_preparation_hydration_read_bound=156;
 const ac=M.artifact_accounting;delete ac.all4_target_artifacts;ac.all2_target_artifacts=4;ac.maximum_modeled_controller_artifacts=7;ac.maximum_modeled_total_artifacts=8;
 M.execution_budget={model:I.pins.budget,target_native_process_maximum:6,verification_stages_per_entered_target:3,per_process_limits_unchanged:true,job_and_wall_deadlines_unchanged:true,qualification:"Two possible selected first entries under unchanged1200s/8GiB/1thread and19800s cohort/21600s job. Target reserve5620, final1010 and entry cutoff13170 remain literal, including actual60s continuation guards with3*120s conservative reserve. Neither target completion nor later admission is guaranteed."};
 M.root_binding_details={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",continued_schema:P.current_binding_schema,source_binding_count:2,source_binding_exact_field_counts:[36,31],current_admission_schema:D.scope.admission_schema,admission_exact_keys:["schema","repository","run_id","run_attempt","head","manifest","zero_entry_adoption","entries"],admission_run_id_type:"STRING_EXACTLY_MATCHING_GITHUB_RUN_ID",run_attempt_type:"NUMBER_1",creation:"After exact current24 hydration and qualified probe, Root creates only b87's absent first-continuation path and aecf's fresh global path, each through supported create_file without SHA. The original b87 global file remains literal and is checked again before each native stage.",stage_witness:"Current target1 resolves exact copied Bad; current target2 resolves actual same-run target1 three-gate PASS and both original carriers. The historical target4 summary remains blocked/0/null. The previous mixed4 target3 b832 is not selected and has no recursive continuation.",typed_renderer:I.pins.renderer,failure_disposition:"Each created current path remains held on every outcome. Maximum one actual compiler entry per selected source; no unchanged failed replay or recursive continuation.",current_paths_absence:"NOT_QUERIED_OR_RESERVED_BY_PREPARATION",historical_owner_anchor:P.original_owner_anchor,current_owner_anchor:D.scope.owner};
 M.activation_policy.sole_added_activation_file=D.scope.prefix+"/ACTIVATE.json";
 M.review_evidence={
   retained_executed_mixed4:{manifest:I.pins.basis_manifest,controller:I.pins.basis_controller,source_catalog:I.pins.original_catalog,provider_catalog:I.pins.original_providers,Root_control:oldReview.current_distinct_control_review,source_packets:oldReview.source_packets},
   inherited_accepted_provider_qualification:oldReview.inherited_accepted_provider_qualification,
   source_review:{status:"CLOSED_DISTINCT_SOURCE_REVIEWS",selected_source_ids:D.scope.sourceIDs,peers:D.catalog.sources.map(t=>t.source_review.peer||t.source_review),qualification:"Existing complete mathematical source/API peers remain mandatory. No source body, public type or exact imported driver is changed by this profile."},
   source_packets:[{...oldReview.source_packets[3],historical_parent_native_pending:oldReview.source_packets[3].parent_native_pending,parent_native_pending:false,current_copied_parent:D.bad,original_global_binding:I.pins.b87_original_binding},D.catalog.sources[1].source_review],
   source_author_driver_identities:D.catalog.sources.map(t=>t.imported_audit_source_identity),
   bad_original_validator:I.pins.bad_original_helper,bad_physical_validator:I.pins.bad_physical_helper,held_first_entry_helper:I.pins.zero_helper,
   original_record_checkers:{bad_original:I.pins.bad_original_checker,bad_physical:I.pins.bad_physical_checker,zero_entry:I.pins.zero_checker},
   original_record_checks:{bad_original:I.pins.bad_original_checks,bad_physical:I.pins.bad_physical_checks,zero_entry:I.pins.zero_checks},
   controller_delta:I.pins.controller_delta,controller_function_inventory:I.pins.controller_inventory,
   current_distinct_control_review:{status:"PENDING_DISTINCT_ROOT_CONTROL"},
   Root_freeze_review:{status:"PENDING_ROOT_FREEZE"},
   qualification:"Static preparation only. Root separately reviews the assembled control, freezes only the three declared fields and performs any actual staging/activation/creation. All original evidence remains literal; no new native or claim authority is inferred."
 };
 M.preparation={author:"environment_recovery",status:"INERT_COMPLETE_INPUTS_PENDING_DISTINCT_ROOT_CONTROL",native_processes:0,python_fixture:{status:"UNEXECUTED",source:I.pins.python_fixture,native_processes:0,repository_mutations:0},source_claims:0,ref_mutations:0,original_endpoint_calls:0,source_proof_edits:0,actual_record_predicates:155};
 const diagnostics=U.pythonJSONConstant(I.controller,"SOURCE_DIAGNOSTICS").value;
 M.diagnostic_policy={schema:"P196_KEYED_PARENT_TRANSFER_CURRENT24_DIAGNOSTIC_POLICY_V1",ordered_counts:[0,0],complete_source_diagnostics:diagnostics,permitted_command:"check",eval_or_reduce:false,imported_type_check_names_empty:true,complete_reviewed_type_driver_bytes_retained:true};
 delete M.accepted_safe_ancestry_copy_authority;
 M.accepted_bad_singleton_copy_authority=D.providers.accepted_bad_singleton_copy_authority;
 return M;
}
