function buildPart03FreshEnvelope(i,H,U) {
 const parse=k=>JSON.parse(i[k]),copy=v=>JSON.parse(JSON.stringify(v)),assert=(v,m)=>{if(!v)throw Error(m);};
 const one=(s,a,b)=>{assert(s.split(a).length===2,"Unique envelope replacement "+a.slice(0,70));return s.replace(a,b);};
 const cfg=parse("config"),c=parse("catalog"),review=parse("source_review"),bm=parse("basis_manifest"),oldC=parse("basis_catalog"),P=parse("providers");
 const source=c.sources[0].source_identity.git_blob;
 let renderer=i.fresh_renderer;
 renderer=one(renderer,"renderObservationNineAuthority","renderPart03FreshOneAuthority");
 renderer=renderer.replaceAll("original196-prebadge-observation-cache-and-remaining-nine-current11-artifact-only",cfg.stem);
 renderer=one(renderer,'catalog.sources.length===9&&providers.count===11&&providers.accepted_pairs.length===6&&providers.compiled_proof_providers.length===5','catalog.sources.length===1&&providers.count===14&&providers.accepted_pairs.length===6&&providers.compiled_proof_providers.length===8');
 renderer=one(renderer,"Observation nine-source/eleven-copy cardinality differs","Part03 one-source/fourteen-copy cardinality differs");
 const order=renderer.match(/ const ordered=\[[^\n]*\];/);assert(order,"Original renderer source order");renderer=renderer.replace(order[0]," const ordered="+JSON.stringify([source])+";");
 const start=renderer.indexOf(' ensure(eq(sr,'),end=renderer.indexOf('\n const initial=',start);assert(start>=0&&end>start,"Exact source review renderer block");
 renderer=renderer.slice(0,start)+' ensure(eq(sr,'+JSON.stringify(review)+')&&eq(sr.selected_source_ids,ordered),"Exact closed local Part03 source review required");\n'+
 ' ensure(eq(m.unentered_original_admissions,[])&&!Object.hasOwn(m,"zero_entry_continuation_policy")&&!Object.hasOwn(m,"global_continuation_entry_prefix")&&m.prior_source_current_disposition==='+JSON.stringify(cfg.disposition)+',"No continuation authority is selected");\n'+
 ' ensure(eq(m.source_selection.fresh_target_indices,[1])&&eq(m.source_selection.continued_target_indices,[])&&eq(catalog.selected_target_dependencies,[])&&catalog.actual_selected_required_union===14&&providers.required_union===14&&providers.unused_providers===0,"Exact one fresh source and copied closure required");\n'+
 ' ensure(eq(catalog.audit_vector,[1])&&eq(catalog.imported_full_type_vector,[1])&&eq(catalog.source_diagnostic_vector,[82])&&catalog.sources[0].entry_kind==="FRESH_ORIGINAL"&&catalog.sources[0].original_catalog_sequence===null&&catalog.sources[0].native_entries_at_preparation===0,"Exact one-type/audit/82-diagnostic contract");\n'+
 ' ensure(!m.excluded_prior_source_ids.includes(ordered[0])&&'+JSON.stringify(oldC.sources.map(t=>t.source_identity.git_blob))+'.every(s=>m.excluded_prior_source_ids.includes(s)),"Consumed predecessor and five held consumer sources remain excluded");'+renderer.slice(end);
 renderer=one(renderer,"input.original_successes.length===9","input.original_successes.length===1");
 renderer=one(renderer,"Exactly nine supported original create-file successes required","Exactly one supported original create-file success required");
 renderer=renderer.replaceAll("FFBA_ROOT_OBSERVATION_CACHE_REMAINING_NINE11_FIRST_ENTRY_ADMISSIONS_V1",cfg.admission_schema);
 const workflow=i.basis_workflow.replaceAll(bm.prefix,cfg.prefix)
  .replaceAll(bm.prefix.split("/").at(-1),cfg.stem)
  .replaceAll(bm.workflow_job_name,cfg.job_name)
  .replace("  six-once:","  one-once:")
  .replace("Wait for one fresh and five first-continuation Root bindings, then verify once","Wait for the fresh Part03 Root binding, then verify once");
 const budget={schema:"P196_PART03_FRESH_ONE_CURRENT14_FINITE_BUDGET_V1",controller:H(i.controller),source_count:1,selected_edges:[],copy_count:14,
 limits:{per_process_seconds:1200,address_space_bytes:8589934592,threads:1,cohort_budget_seconds:19800,job_timeout_seconds:21600,artifact_controller_cap:23,artifact_total_cap:24,request_cap:750,entry_request_reserve:150,binding_wait_seconds:600,binding_max_polls:20,response_bytes:8388608},
 immutable_GETs:{inherited_current14_upper_bound:115,removed_five_zero_entry_input_and_policy_GETs:17,retained_copy_qualification_upper_bound:98},
 actual_run_metadata_GETs:4,current_path_absence_GETs:0,binding_wait_GETs:{normal:3,conservative:41},entered_target_GETs:3,
 artifacts:{probe:1,initial_context:1,compile:1,result:1,cohort_final:1,controller_total:5,workflow_fallback:1,total:6,controller_cap:23,total_cap:24,metadata_GETs:5},
 normal_all_PASS_GETs:113,conservative_all_entered_GETs:151,inherited_conservative_six_target_upper_bound:369,
 maximum_project_processes:3,probe_processes:1,maximum_target_reserve_seconds:5620,final_preservation_reserve_seconds:1010,entry_cutoff_seconds_after_actual_job_start:13170,
 unused_extra_reserved_seconds:360,cohort_budget_seconds:19800,job_timeout_seconds:21600,
 qualification:"All runtime/HTTP/artifact caps and the conservative current14 entry cutoff remain unchanged. The unused 3*120 seconds reserve is retained. One fresh source is admitted only after the exact fourteen-copy context. No future native completion is promised; no continuation or accepted replay is authorized."};
 const m=copy(bm);m.prefix=cfg.prefix;m.claim_marker=cfg.claim_marker;m.workflow_path=".github/workflows/"+cfg.stem+".yml";m.workflow_job_name=cfg.job_name;
 m.controller_identity=H(i.controller);m.source_catalog=H(i.catalog);m.provider_catalog=H(i.providers);m.workflow_identity=H(workflow);
 m.unentered_original_admissions=[];
 const el=i.controller.match(/^EXCLUDED_PRIOR_SOURCES = ([^\n]*)$/m);assert(el,"Controller exclusion constant");m.excluded_prior_source_ids=el[1].match(/[0-9a-f]{40}/g);
 m.prior_source_current_disposition=cfg.disposition;
 m.source_selection={schema:"P196_PART03_SINGLETON_MAP_FRESH_ONE_CURRENT14_SELECTION_V1",source_count:1,source_order:[{module:c.sources[0].module,source:c.sources[0].source_identity}],inline_audit_vector:[1],imported_audit_vector:[1],imported_full_type_vector:[1],source_diagnostic_vector:[82],selected_target_dependencies:[],fresh_target_indices:[1],continued_target_indices:[],native_entries_at_preparation:0,unselected_count:5,held_consumers_excluded:oldC.sources.slice(1).map(t=>({module:t.module,source:t.source_identity,status:"HELD_FIRST_CONTINUATION_UNUSED_NATIVE_ENTRY",native_entries:0})),scope:"Fresh measured local Part03 repair only; all five already-held consumer first-continuation records remain immutable and unselected. No all-time original196 safety claim."};
 m.provider_policy.full_union_after_all_selected_PASS=15;
 m.read_only_route={...bm.read_only_route,normal_all_PASS_GETs:113,conservative_ungated_GET_bound:151,qualification:"Literal fresh-only GET route restored from executed current11. Only the selected fresh global source path is admitted; no continuation contents path is permitted. All fourteen copy validators and immutable original authorities remain literal."};
 m.artifact_accounting={probe:1,initial_context_metadata:1,per_entered_target_compile:1,per_entered_target_final_result:1,all1_target_artifacts:2,cohort_final:1,maximum_modeled_controller_artifacts:5,separate_workflow_fallback:1,maximum_modeled_total_artifacts:6,maximum_controller_artifacts:23,maximum_including_fallback:24,overwrite:false,denial_stops_fallback:true,capacity_changed:false};
 m.execution_budget={model:H(JSON.stringify(budget,null,2)+"\n"),bounded:true,maximum_native_processes:3,source_count:1,stages_per_entered_target:3,maximum_target_reserve_seconds:5620,final_reserve_seconds:1010,entry_cutoff_after_actual_job_start:13170,unused_extra_reserved_seconds:360,qualification:budget.qualification};
 m.root_binding_details={schema:"FFBA_ROOT_CONNECTOR_CONDITIONAL_SOURCE_FILE_BINDING_V2",source_binding_count:1,source_binding_exact_field_counts:[31],current_admission_schema:cfg.admission_schema,admission_exact_keys:["schema","repository","run_id","run_attempt","head","manifest","entries"],admission_run_id_type:"STRING_EXACTLY_MATCHING_GITHUB_RUN_ID",run_attempt_type:"NUMBER_1",admission_delimiters:["<!-- "+cfg.admission_schema+" -->","<!-- /"+cfg.admission_schema+" -->"],creation:"Root alone creates the exact fresh 6dbea global file without SHA after the current qualified probe and fourteen-copy context. No held original or first-continuation file is overwritten.",stage_witness:"Compile, same-object official checker and complete typed/axiom imported driver remain independently required.",typed_renderer:H(renderer),failure_disposition:"The fresh path stays consumed on any actual entry. Five held first-continuation consumers remain excluded; no recursive continuation.",current_paths_absence:"NOT_QUERIED_OR_RESERVED_BY_PREPARATION",current_owner_anchor:8302706624};
 m.activation_policy={...bm.activation_policy,sole_added_activation_file:cfg.prefix+"/ACTIVATE.json"};
 delete m.global_continuation_entry_prefix;delete m.zero_entry_continuation_policy;delete m.zero_entry_continuation_policy_identity;
 m.review_evidence=copy(bm.review_evidence);delete m.review_evidence.retained_continuation_guard_basis;delete m.review_evidence.five_zero_entry_helper;
 m.review_evidence.source_review=review;
 m.review_evidence.inherited_executed_current14={controller:H(i.basis_controller),prepared_manifest:H(i.basis_manifest),frozen_manifest:parse("failure_receipt").input_manifest,source_catalog:H(i.basis_catalog),provider_catalog:H(i.providers),Root_control:{git_blob:"4bc351785e0bf601722f04bd9f9e4a3b58f3719e"},mandatory_complete_input_map:H(i.current14_input_map),copy_validator_functions_literal:true};
 m.review_evidence.fresh_authority_function_donor={controller:H(i.fresh_donor),renderer:H(i.fresh_renderer),status:"EXECUTED_FRESH_ORIGINAL_SOURCE_PROTOCOL",new_source_replay:false};
 m.review_evidence.current_failure={receipt:H(i.failure_receipt),summary:H(i.failure_summary),compile_entries:1,compile_exit_code:1,wall_timeout:false,held_consumer_entries:[0,0,0,0,0],Root_owns_original_endpoint:true};
 m.review_evidence.current_distinct_control_review={status:"PENDING_DISTINCT_ROOT_CONTROL",identity:null};m.review_evidence.Root_freeze_review={status:"PENDING_DISTINCT_ROOT_CONTROL",identity:null};
 m.preparation={...bm.preparation,source_proof_edits:0,qualification:"Control-only fresh selection. No Python/native execution, current source path query, claim, activation or original endpoint action."};
 return{renderer,workflow,budget:JSON.stringify(budget,null,2)+"\n",manifest:JSON.stringify(m,null,2)+"\n"};
}