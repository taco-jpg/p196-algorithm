function finalizeRestorationRepair(I, H) {
 const texts={...I.core.texts}, aliases={}, stringify=o=>JSON.stringify(o,null,2)+"\n";
 const old=Object.fromEntries(I.manifest.files.map(r=>[r.path,r]));
 const put=(p,x)=>{texts[p]=typeof x==="string"?x:stringify(x);return {path:p,...H.pinText(texts[p])};};
 const pin=p=>texts[p]!==undefined?H.pinText(texts[p]):I.inputPins[p]??old[p];
 const desc=p=>({path:p,bytes:pin(p).bytes,sha256:pin(p).sha256,git_blob:pin(p).git_blob});
 const history="history/before_restoration_repair1/";
 for(const p of Object.keys(I.core.texts))if(old[p])aliases[history+p]={...old[p],path:history+p};
 for(const [p,d]of Object.entries(I.outerPins))aliases[history+p]={path:history+p,mode:"100644",...d};
 aliases[history+"Root_independent_hosted_review.json"]={path:history+"Root_independent_hosted_review.json",mode:"100644",...I.priorReview.operations_review};
 aliases[history+"Root_independent_decoder_source_review.json"]={path:history+"Root_independent_decoder_source_review.json",mode:"100644",...I.priorReview.decoder_review};
 const failureMap={
 "failure/restoration_driver_log.log":"history/restoration_repair1_actual_failure/restoration_driver_log.log",
 "failure/failure.json":"history/restoration_repair1_actual_failure/failure.json",
 "failure/complete_custody_manifest.json":"history/restoration_repair1_actual_failure/complete_custody_manifest.json",
 "failure/dependency_readback.json":"history/restoration_repair1_actual_failure/dependency_readback.json"
 };
 for(const [key,path]of Object.entries(failureMap))aliases[path]={path,mode:"100644",...I.inputPins[key]};
 put("construction/restoration_repair1.js",I.constructor.raw);
 put("construction/finalize_restoration_repair1.js",I.finalizer_raw);
 put("validation/check_restoration_repair1_discriminators.js",I.checker.raw);
 put("validation/check_restoration_repair1_discriminators_continuation.js",I.continuation.raw);
 put("validation/restoration_repair1_static_checks.json",I.staticReview);
 put("validation/restoration_repair1_review_input_omission.json",I.reviewException);
 put("validation/restoration_repair1_review_input_alias_correction.json",I.reviewResolution);
 put("derivation/restoration_repair1/exact_program_deltas.json",{
  schema:"p196.rolling32.restoration_repair1.exact_program_derivation.v1",
  donor_commit:I.config.operations_commit,donor_tree:I.config.operations_tree,
  operations:I.core.exact_source_operations,operation_count:I.core.exact_source_operations.length,
  substitutions:I.core.exact_source_operations.reduce((n,x)=>n+x.occurrences,0),
  affected_programs:["restore_inputs.py","workflow.yml.draft","run_first_compile.py"],
  other_programs_unchanged:true,mathematical_source_unchanged:true,
  derivation_status:"CONSTRUCTED_BY_EXACT_OCCURRENCE_REPLACEMENT_WITH_INVERSE_EQUALITY",
  prior_accepted_derivative_checks_replayed:0,subject_calls:0,execution_authorized:false
 });
 put("derivation/restoration_repair1/input_custody.json",{
  schema:"p196.rolling32.restoration_repair1.retained_input_custody.v1",
  exact_input_checks:I.inputChecks,checks:I.inputChecks.length,
  source_inputs_are_retained_raw_bytes:true,source_or_guard_evaluations:0,
  actual_original_requests:0,actual_decoder_calls:0,
  input_aliases:Object.fromEntries(Object.entries(I.inputPins).map(([p,v])=>[p,{path:failureMap[p]??p,...v}]))
 });
 put("derivation/restoration_repair1/construction_intent.json",I.constructorIntent);
 put("derivation/restoration_repair1/static_comparison_intents.json",{
  initial:I.checkerIntent,continuation:I.continuationIntent,subject_calls:0,
  prior_passed_current_rows_replayed:0,prior_accepted_source_or_math_checks_replayed:0
 });
 put("history/restoration_repair1_executor_availability_failure.json",I.executorFailure);
 put("metadata/restoration_repair1_history_classification.json",{
  schema:"p196.rolling32.restoration_repair1.history_classification.v1",
  donor_operations_commit:I.config.operations_commit,
  retained_previous_root_review:I.priorReview,
  adopted_previous_current_checks:I.priorReview.current_checks,
  adopted_earlier_checks:I.priorReview.prior_checks_adopted_without_replay,
  prior_checks_replayed:0,
  previous_validation_files_are_historical:true,
  previous_validation_prefixes:["validation/","derivation/","construction/preflight_repair1.js","construction/finalize_preflight_repair1.js"],
  current_evidence_paths:["validation/restoration_repair1_static_checks.json","derivation/restoration_repair1/exact_program_deltas.json"],
  limitation:"Prior PASS rows remain authentic observations of their listed selectors. They did not cover the actual restorer requirements-status discriminator or produced import-pair count; they do not establish successful source execution.",
  matched_inherited_schemas:[
   {name:"p196-candidate110-seven-cell-accepted-imports-v1",scope:"Current accepted-imports data, dependency guard and compile helper agree byte-for-byte on this retained schema."},
   {name:"p196-hosted-rolling-pair-residue-memory-0001-source-manifest-v1",scope:"Current manifest and coordinator agree; old spelling is intentionally retained."},
   {name:"p196-hosted-rolling-pair-residue-memory-0001-restored-inputs-v1",scope:"Unchanged produced receipt schema; coordinator consumes the exact current status and unchanged protected map."}
  ],
  historical_pending_API_fields:"The source/API records correctly preserve the then-pending Generic16 dependency. Genuine Generic16 FULL separately discharges the current operations prerequisite.",
  current_static_review_input_omission_preserved:true,
  current_static_review_input_omission_resolved:true,
  original_scopes:I.core.closed_scopes,
  new_actual_scope:{source_commit:null,run_id:null,job_id:null,original_requests:0,decoder_calls:0,archive_requests:0,activation_calls:0}
 });
 put("metadata/restoration_repair1_discriminator_summary.json",{
  schema:"p196.rolling32.restoration_repair1.current_discriminator_summary.v1",
  status:I.staticReview.status,checks:I.staticReview.total,passed:I.staticReview.passed,failures:I.staticReview.failures.length,
  categories:["strict requirements status and false pending flag","produced restoration receipt fields","current schemas and exact source/API selectors","genuine additional FULL supplier selectors","14 imports,15 closure,28 physical import paths","operative accepted-import and execution-input digests","38 restoration,39 compile,61 official protections","seven source-parent paths and sparse checkout","bootstrap aliases","seven ordered endpoints,60/60/60 seconds,8GiB,j1,s262144,fatal warnings","27 dispatch fields and37-role intake metadata","both permanently closed prior actual scopes"],
  program_calls:0,guard_calls:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_requests:0,ref_calls:0,
  no_runtime_success_claim:true,execution_authorized:false
 });
 const checkInputMap={schema:"p196.rolling32.restoration_repair1.static_input_map.v1",raws:{}};
 for(const [path,value]of Object.entries(I.staticInputPins))checkInputMap.raws[path]={path:failureMap[path]??path,...value};
 checkInputMap.decoderPin=I.decoderPin;
 checkInputMap.manifestPins_origin={path:history+"source_manifest.json",...I.outerPins["source_manifest.json"]};
 checkInputMap.note="Current modified raw paths resolve from this package; unchanged rows resolve from retained exact paths. failure/* keys resolve through the stated saved-export aliases. No subject evaluation is performed by the static checker.";
 put("validation/restoration_repair1_check_input_map.json",checkInputMap);
 const request=JSON.parse(I.oldRequest), dr=JSON.parse(I.oldDecoderRequest), plan=JSON.parse(texts["plan.json"]), dc=JSON.parse(texts["owned_decoder/binding_contract.json"]);
 request.historical_preflight_request={path:history+"review_request.json",...I.outerPins["review_request.json"]};
 dr.historical_preflight_request={path:history+"owned_decoder/review_request.json",...I.outerPins["owned_decoder/review_request.json"]};
 const acceptedParent={commit:I.config.operations_commit,tree:I.config.operations_tree,prefix:I.config.package,manifest:I.outerPins["source_manifest.json"],request:I.outerPins["review_request.json"],accepted_operations:I.priorReview.commit,accepted_current_checks:I.priorReview.current_checks,earlier_checks_adopted:I.priorReview.prior_checks_adopted_without_replay,accepted_checks_replayed:0,known_actual_restoration_failure:I.core.closed_scopes[1]};
 request.historical_accepted_parents=[request.accepted_parent];dr.historical_accepted_parents=[dr.accepted_parent];
 request.accepted_parent=acceptedParent;dr.accepted_parent=acceptedParent;
 const rf=request.required_review_fields,df=dr.required_review_fields;
 Object.assign(rf,{
  plan_sha256:pin("plan.json").sha256,coordinator_sha256:pin("run_first_compile.py").sha256,
  restorer_sha256:pin("restore_inputs.py").sha256,workflow_sha256:pin("workflow.yml.draft").sha256,
  owned_decoder_contract_sha256:pin("owned_decoder/binding_contract.json").sha256,
  branch:plan.branch,workflow_path:plan.workflow_path,
  restoration_repair:"exact_requirements_status_repair1",
  requirements_status:"BOUND_EXACT_ACCEPTED_CORE_AND_GENERIC16_FULL_INPUTS",
  source_api_pending_false_conjunct_preserved:true,restoration_receipt_import_pairs:14,
  current_static_discriminators_reviewed:true,current_static_discriminator_check_count:I.staticReview.total,
  prior_actual_scopes_closed:true,prior_current_workflow_attempts:2,
  prior_current_target_compile_calls:0,prior_current_official_helper_calls:0
 });
 Object.assign(df,{
  contract_sha256:pin("owned_decoder/binding_contract.json").sha256,
  contract_bytes:pin("owned_decoder/binding_contract.json").bytes,
  original_intake_contract_sha256:pin("original_intake_contract.json").sha256,
  plan_sha256:pin("plan.json").sha256,branch:plan.branch,workflow_path:plan.workflow_path,
  accepted_donor_operations_commit:I.config.operations_commit,
  restoration_repair:"exact_requirements_status_repair1",
  prior_actual_scopes_closed:true,prior_actual_scope_count:2
 });
 const dispatch=JSON.parse(texts["activation_dispatch_contract.json"]);
 dispatch.required_review_fields_count=Object.keys(rf).length;
 dispatch.required_decoder_review_fields_count=Object.keys(df).length;
 put("activation_dispatch_contract.json",dispatch);
 const metadataDeltas=[];
 for(const [p,v]of Object.entries(texts))if(old[p]&&!["restore_inputs.py","workflow.yml.draft","run_first_compile.py"].includes(p)){
  const after=H.pinText(v);if(after.git_blob!==old[p].git_blob)metadataDeltas.push({path:p,before:{bytes:old[p].bytes,sha256:old[p].sha256,git_blob:old[p].git_blob},after,before_alias:history+p});
 }
 put("derivation/restoration_repair1/current_metadata_deltas.json",{
  schema:"p196.rolling32.restoration_repair1.current_metadata_deltas.v1",
  donor_commit:I.config.operations_commit,changes:metadataDeltas,
  outer_manifest_and_requests_separately_bound:true,subject_source_changes_only_in_exact_program_deltas:true,
  unchanged_Lean:true,unchanged_requirements_and_maps:true,unchanged_decoder_and_producer:true
 });
 const manifest={...I.manifest};
 manifest.status="INERT_STRUCTURAL32_RESTORATION_REPAIR1_PENDING_CURRENT_INDEPENDENT_REVIEW";
 manifest.current_scope="STRUCTURAL32_RESTORATION_REPAIR1_NOT_ACTIVATED";
 manifest.current_branch=plan.branch;manifest.current_workflow=plan.workflow_path;
 manifest.historical_current_preflight_repair=manifest.current_preflight_repair;delete manifest.current_preflight_repair;
 manifest.current_restoration_repair=I.core.repair;
 manifest.prior_accepted_operations=I.priorReview;
 manifest.current_delta_comparisons=desc("validation/restoration_repair1_static_checks.json");
 manifest.historical_descriptor_classification=desc("metadata/restoration_repair1_history_classification.json");
 manifest.retained_history="All 228 donor package paths remain. Every changed donor body and outer control is additionally aliased under history/before_restoration_repair1. Both failed actual scopes and the precise missed restorer discriminator are retained. The new302 static observations do not imply execution. No prior successful comparison or proof was replayed.";
 const rows=new Map(I.manifest.files.map(r=>[r.path,{...r}]));
 for(const [path,row]of Object.entries(aliases))rows.set(path,row);
 for(const [path,raw]of Object.entries(texts))rows.set(path,{path,mode:"100644",...H.pinText(raw)});
 manifest.files=Array.from(rows.values()).sort((a,b)=>a.path.localeCompare(b.path));manifest.file_count=manifest.files.length;
 put("source_manifest.json",manifest);
 request.source_manifest=desc("source_manifest.json");dr.source_manifest=desc("source_manifest.json");
 request.plan=desc("plan.json");dr.plan=desc("plan.json");request.coordinator=desc("run_first_compile.py");
 request.restorer=desc("restore_inputs.py");request.workflow=desc("workflow.yml.draft");
 request.decoder_contract=desc("owned_decoder/binding_contract.json");dr.contract=desc("owned_decoder/binding_contract.json");
 dr.intake_contract=desc("original_intake_contract.json");
 request.exact_derivation=desc("derivation/restoration_repair1/exact_program_deltas.json");dr.exact_derivation=request.exact_derivation;
 request.current_metadata_comparisons=desc("validation/restoration_repair1_static_checks.json");dr.current_data_checks=request.current_metadata_comparisons;
 request.current_metadata_deltas=desc("derivation/restoration_repair1/current_metadata_deltas.json");
 request.validation_adoption=desc("metadata/current_validation_adoption.json");
 request.discriminator_summary=desc("metadata/restoration_repair1_discriminator_summary.json");
 request.current_closed_failure=I.core.closed_scopes[1];dr.current_closed_failure=I.core.closed_scopes[1];
 request.prior_actual_scopes=I.core.closed_scopes;dr.prior_actual_scopes=I.core.closed_scopes;
 request.historical_construction_comparisons=request.construction_comparisons;
 request.construction_comparisons=request.exact_derivation;
 request.author_current_data_checks=I.staticReview.total;request.resolved_current_selector_failures=0;
 request.resolved_current_review_input_omissions=1;
 request.required_reviewed_commit_rule="The exact immutable current restoration-repair1 operations commit, sole parent d659ba9a70aa0d69ec9dca2183437095388f3ab0. Prior source reviews are retained but cannot authorize this distinct branch.";
 request.review_scope=[
  "Adopt the exact prior702 and earlier1787 accepted source observations without replay; retain both real setup failures and the missed restorer status/receipt-count coverage.",
  "Review the strict single requirements status correction and restoration receipt import-pair count13 to14; no pending-API waiver or alternative status is introduced.",
  "Review the fresh restoration-repair1 workflow scope and dependent plan/coordinator/decoder-intake metadata pins.",
  "Consume the new302 static data-to-consumer comparisons across restorer,installer,dependency guard,coordinator,compile helper and official receipt producer/consumer fields.",
  "Confirm actual current source/API schemas,14 FULL imports/15 closure,28 import paths,38 restoration/39 compile/61 official protections,seven endpoints and60/60/60 bounds.",
  "Preserve the source9311 bytes,37-role decoder,producer,requirements,accepted imports and all protection maps exactly.",
  "No subject,guard,compiler,kernel,decoder,original,archive,fixture or activation call is authorized; Root owns any later activation and genuine intake."
 ];
 dr.review_scope="Adopt unchanged37-role decoder/producer and prior byte-helper review without replay. Review only current restoration-repair1 branch/workflow,exact plan/manifest/contract/intake pins and both permanently closed prior actual scopes. Future actual bindings remain null.";
 request.required_review_fields_count=Object.keys(rf).length;dr.required_review_fields_count=Object.keys(df).length;
 rf.source_manifest_sha256=pin("source_manifest.json").sha256;df.source_manifest_sha256=pin("source_manifest.json").sha256;
 request.historical_publication_readback_and_outer_checks=request.publication_readback_and_outer_checks;delete request.publication_readback_and_outer_checks;
 request.current_publication_readback="A separate exact immutable publication/readback companion is required before Root adoption.";
 put("review_request.json",request);put("owned_decoder/review_request.json",dr);
 const allRows=[...manifest.files,...["source_manifest.json","review_request.json","owned_decoder/review_request.json"].map(path=>({path,mode:"100644",...H.pinText(texts[path])}))].sort((a,b)=>a.path.localeCompare(b.path));
 return {schema:"p196.rolling32.restoration_repair1.final_packet.v1",status:"FROZEN_SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW",parent:I.config.operations_commit,root_base:I.config.operations_tree,prefix:I.config.package,texts,aliases,rows:allRows,manifest_rows:manifest.files.length,package_paths:allRows.length,operations_fields:Object.keys(rf).length,decoder_fields:Object.keys(df).length,source_changes:I.core.exact_source_operations,static_comparisons:I.staticReview.total,execution_authorized:false,source_calls:0,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,ref_calls:0};
}
return finalizeRestorationRepair;