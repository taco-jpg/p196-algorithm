function assembleCanonicalRepairPacket(S0,D,root,artifacts,H){
 const S=JSON.parse(JSON.stringify(S0)),C=S.config,files={};
 const addRaw=(path,raw,known=false)=>{const p=H.pinText(raw);files[path]={raw,pin:p,known_existing:known||knownPins.has(p.git_blob)};};
 const addValue=(path,v)=>addRaw(path,JSON.stringify(v,null,2)+"\n");
 const knownPins=new Set(Object.values(D).map(x=>x.pin.git_blob));
 for(const row of Object.values(artifacts.sourceFiles))knownPins.add(row.pin.git_blob);
 for(const row of Object.values(artifacts.checkpointFiles))knownPins.add(row.pin.git_blob);
 knownPins.add(root.pin.git_blob);
 for(const[p,row]of Object.entries(S.aliases))files[p]={pin:row,known_existing:true};
 for(const[p,row]of Object.entries(S.raws))files[p]={raw:row.raw,pin:row.pin,known_existing:knownPins.has(row.pin.git_blob)};
 const pin=p=>files[p].pin,desc=p=>({path:p,...pin(p)}),plan=JSON.parse(files["plan.json"].raw);
 for(const[name,raw]of Object.entries(artifacts.code))addRaw("metadata/"+name,raw);
 addValue("metadata/construction_configuration.json",C);
 addValue("metadata/construction_incidents.json",artifacts.incidents);
 addValue("metadata/new_current_comparisons_initial.json",artifacts.initial);
 addValue("metadata/new_schema_predicates_initial.json",artifacts.schemaInitial);
 addValue("metadata/new_current_findings_resolution.json",artifacts.resolution);
 addValue("metadata/current_decoder_spans.json",artifacts.decoderSpans);
 addValue("metadata/new_current_comparison_summary.json",{
  schema:"p196-canonical-repair1-current-source-comparison-summary-v1",status:"PASS_CURRENT_CHANGED_SOURCE_AND_METADATA",
  initial_successes:370,initial_failed_records_preserved:1,supplementary_schema_successes:7,supplementary_schema_failed_records_preserved:1,
  narrow_resolution_successes:11,current_decoder_span_successes:6,total_success_records:394,current_unresolved_findings:0,
  effective_initial_checks_after_resolution:371,effective_schema_checks_after_resolution:8,
  old_successful_validator_replays:0,source_or_fixture_execution:0,compiler_calls:0,original_calls:0,decoder_calls:0,
  comparisons_refer_to_exact_versions:"Initial E-state bytes and their immutable records are retained; final guard/plan/coordinator/dispatch changes are covered only by the narrow resolution delta."
 });
 for(const p of ["require_actual_dependencies.py","plan.json","run_first_compile.py","metadata/named_dispatch_fields.json","activation_dispatch_contract.json"])
  addRaw("history/before_guard_schema_refinement/"+p,artifacts.beforeCorrection.raws[p].raw);
 const derivations=[];
 for(const[p,row]of Object.entries(S.derivations)){
  const record={schema:"p196-canonical-repair1-exact-program-derivation-v1",path:p,...row,current:pin(p),
   operations_count:row.operations.length,substitutions:row.operations.reduce((n,x)=>n+x.count,0),
   final_exactness:"Initial current forward/inverse comparisons plus the saved narrow final correction compose without replaying accepted comparisons.",
   source_evaluations:0,old_validator_replays:0};
  const path="derivations/"+p.replaceAll("/","__")+".json";addValue(path,record);derivations.push({path:p,record:desc(path),donor:row.donor,current:pin(p),operations:record.operations_count,substitutions:record.substitutions});
 }
 addValue("metadata/exact_program_derivations.json",{schema:"p196-canonical-repair1-exact-program-derivations-v1",
  donor_commit:C.donor_commit,Root_donor_operations:C.donor_root_review,program_files:10,changed_programs:derivations.length,
  unchanged_generic_helper:{path:"official/replay_owned_module.py",...pin("official/replay_owned_module.py")},
  operations:derivations.reduce((n,x)=>n+x.operations,0),substitutions:derivations.reduce((n,x)=>n+x.substitutions,0),
  derivations,program_execution_calls:0});
 addValue("metadata/input_reference.json",{schema:"p196-canonical-repair1-current-input-reference-v1",source_commit:C.source_commit,
  source:C.source,Root_source_API_commit:C.Root_source_API_commit,Root_source_API_record:root.pin,
  accepted_operations_donor:{commit:C.donor_commit,prefix:C.donor_package,manifest:D["source_manifest.json"].pin,request:D["review_request.json"].pin,Root_review:C.donor_root_review,accepted_current_checks:998,replayed:0},
  current_repair_source_inventory:desc("history/parent_source_inventory.json"),prior_failed_original:C.old_failed_original,
  checkpoint:{commit:artifacts.checkpointCommit,prefix:artifacts.checkpointPrefix,exact_readback_paths:17},
  external_source_execution_calls:0,old_validator_replays:0});
 addValue("history/closed_failed_original.json",C.old_failed_original);
 addRaw("history/accepted_operations_actual_boundary.json",artifacts.acceptedOriginalBoundary.raw,true);
 addValue("history/checkpointA_exact_readback.json",artifacts.checkpointReadback);
 addRaw("README.md","# Canonical path elaboration repair 1: inert operations\n\nThis packet binds the exact 13,283-byte material source repair accepted by Root. It retains all fourteen accepted imports and their original bytes. It prepares one new strict target compilation, one kernel replay of that same produced object, and one fresh ordered four-endpoint axiom audit. The stages retain 120/120/60-second limits, 8 GiB, one Lean thread, stack 262144, and fatal warnings.\n\nThe prior 13,142-byte attempt failed with no object. Its original and decoder allowances remain permanently closed. The new source has three changed proof bodies; all definitions, all twenty-one declaration headers, and the four public statements remain unchanged. The earlier twenty-header list is retained as a historical subset.\n\nBoth required helper aliases and the exact twenty-file repaired source directory are covered by the workflow. Forty restored inputs, thirty-nine content locators, forty-one compile protections, and sixty-three official protections are bound. All actual source/run/job/object receipts remain null. Root owns independent operations adoption, any later activation, and all original intake.\n\nThe mathematical scope is still conditional on a supplied saved Path and matching terminal. This packet does not establish arbitrary-word path existence, a closed/safe monitor witness, original-196 trace authenticity, or a P196 result.\n");
 const manifest={schema:"p196-hosted-saved-table-canonical-path-0001-elaboration-repair1-source-manifest-v1",status:"SOURCE_ONLY_CURRENT_REPAIRED_OPERATIONS",
  module:C.module,source:C.source,source_commit:C.source_commit,Root_source_API_commit:C.Root_source_API_commit,
  files:Object.entries(files).map(([path,row])=>({path,mode:"100644",...row.pin,custody:row.known_existing?"EXACT_EXISTING_GIT_BLOB_ALIAS":"NEW_EXACT_TEXT_BODY"})).sort((a,b)=>a.path.localeCompare(b.path)),
  file_count:Object.keys(files).length,self_and_outer_requests_excluded:true,source_only:true,subject_calls:0,activation_authorized:false};
 addValue("source_manifest.json",manifest);
 const fields=JSON.parse(JSON.stringify(D["review_request.json"].value.required_review_fields));
 for(const k of Object.keys(fields))if(k in plan)fields[k]=plan[k];
 Object.assign(fields,{status:plan.required_review_status,compile_status:plan.required_compile_status,decoder_status:plan.required_decoder_status,
  source_manifest_sha256:pin("source_manifest.json").sha256,plan_sha256:pin("plan.json").sha256,coordinator_sha256:pin("run_first_compile.py").sha256,
  source_static_review_sha256:root.pin.sha256,source_API_evidence_sha256:pin("compile_source/independent_Lean_API_evidence.json").sha256,
  source_api_review_sha256:root.pin.sha256,source_api_evidence_sha256:pin("compile_source/independent_Lean_API_evidence.json").sha256,
  source_Root_API_adoption_sha256:root.pin.sha256,parent_source_files:20,parent_source_prefix:C.source_prefix,
  source_commit:C.source_commit,current_Root_source_API_schema:root.value.schema,
  actual_declaration_count:21,all_21_declaration_headers_unchanged:true,material_source_edit_count:3,
  unchanged_failed_source_retry_authorized:false,prior_original_scope_permanently_closed:true,prior_decoder_scope_permanently_closed:true,
  prior_failed_run_id:52132670072,prior_failed_job_id:161202952564,bootstrap_helper_aliases_present:true,changed_programs:9});
 const request={schema:"p196-canonical-bridge-repair1-operations-review-request-v1",status:"REQUEST_INDEPENDENT_CURRENT_SOURCE_ONLY_REVIEW",
  review_subject:"The immutable commit containing this request and current exact source manifest; supply the actual full reviewed_commit.",
  package:C.package,module:C.module,source:C.source,source_commit:C.source_commit,Root_source_API_commit:C.Root_source_API_commit,Root_source_API_record:root.pin,
  source_manifest:desc("source_manifest.json"),plan:desc("plan.json"),required_status:plan.required_review_status,required_compile_status:plan.required_compile_status,
  required_decoder_status:plan.required_decoder_status,required_review_fields:fields,required_review_field_count:Object.keys(fields).length,
  current_comparisons:{summary:desc("metadata/new_current_comparison_summary.json"),initial:desc("metadata/new_current_comparisons_initial.json"),
   schema:desc("metadata/new_schema_predicates_initial.json"),resolution:desc("metadata/new_current_findings_resolution.json"),decoder_spans:desc("metadata/current_decoder_spans.json"),
   successful_records:394,unresolved_findings:0,old_validator_replays:0},
  exact_derivations:desc("metadata/exact_program_derivations.json"),donor_operations:S.current_donor,
  review_requirements:["Review current executable conditions against the actual frozen inputs and genuine new Root API schema.",
   "Adopt the old 998 operations bindings and all imported source/object bytes without replay; retain the failed original and initial current findings.",
   "Check exact forty restoration inputs, thirty-nine locators, current checkout count/sum/max/tree, both helper aliases, twenty source-directory files, and all current dispatch digests.",
   "Check the new 37-role producer/decoder paths, five unchanged byte helpers and whole UTF8 preparse cap without invoking either program.",
   "Publish distinct consumable operations and decoder SOURCE verdicts. Root alone may activate after their exact readbacks."],
  stage_limits:{compile:120,kernel:120,fresh_four_endpoint_audit:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true},
  scope:plan.mathematical_source_scope,prior_failed_original:C.old_failed_original,source_only:true,actual:null,
  compiler_calls:0,decoder_calls:0,original_calls:0,proof_calls:0,ref_mutations:0,execution_authorized:false};
 addValue("review_request.json",request);
 const dc=JSON.parse(files["owned_decoder/binding_contract.json"].raw),dec=pin("owned_decoder/decode_owned_original.js"),producer=pin("print_retained_diagnostics.py");
 const df={status:plan.required_decoder_status,module:C.module,source_sha256:C.source.sha256,source_bytes:C.source.bytes,endpoint_count:4,
  decoder_function:dc.function_name,decoder_function_name:dc.function_name,decoder_sha256:dec.sha256,decoder_git_blob:dec.git_blob,decoder_bytes:dec.bytes,
  producer_sha256:producer.sha256,producer_git_blob:producer.git_blob,producer_bytes:producer.bytes,
  contract_sha256:pin("owned_decoder/binding_contract.json").sha256,contract_bytes:pin("owned_decoder/binding_contract.json").bytes,
  stdout_export_contract_sha256:pin("stdout_export_contract.json").sha256,original_intake_contract_sha256:pin("original_intake_contract.json").sha256,
  plan_sha256:pin("plan.json").sha256,source_manifest_sha256:pin("source_manifest.json").sha256,accepted_donor_operations_commit:C.donor_commit,
  decoder_roles:37,maximum_original_log_utf8_bytes:67108864,maximum_file_bytes:4194304,maximum_total_bytes:16777216,chunk_bytes:3072,
  unchanged_byte_helpers:5,whole_UTF8_gate_bytes:566,whole_UTF8_preparse_gate_unchanged:true,actual_original_bindings_all_null:true,actual_binding_required_before_invocation:true,
  decoder_calls:0,producer_calls:0,fixture_calls:0,original_log_reads:0,archive_reads:0,compiler_calls:0,proof_calls:0,source_only:true,execution_authorized:false,full_kernel_acceptance:false,
  actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null,P196:"UNRESOLVED",
  role_projection_sha256:pin("owned_decoder/role_projection.json").sha256,branch:C.branch,workflow_path:C.workflow,
  prior_original_scope_permanently_closed:true,prior_decoder_scope_permanently_closed:true};
 const decoderRequest={schema:"p196-canonical-bridge-repair1-owned-decoder-source-review-request-v1",status:"REQUEST_INDEPENDENT_CURRENT_DECODER_SOURCE_REVIEW",
  package:C.package,module:C.module,required_status:plan.required_decoder_status,required_review_fields_count:Object.keys(df).length,required_review_fields:df,
  source_manifest:desc("source_manifest.json"),plan:desc("plan.json"),decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),
  contract:desc("owned_decoder/binding_contract.json"),stdout_contract:desc("stdout_export_contract.json"),intake_contract:desc("original_intake_contract.json"),
  role_projection:desc("owned_decoder/role_projection.json"),exact_derivation:desc("derivations/owned_decoder__decode_owned_original.js.json"),
  unchanged_byte_spans:desc("metadata/current_decoder_spans.json"),accepted_parent:S.current_donor,
  source_only:true,execution_authorized:false,decoder_evaluation_authorized:false,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_log:null,
  current_review_scope:"Current exact producer/decoder bytes, paths, caps, plan, manifest and future actual-binding boundary only. No fixture or source execution."};
 addValue("owned_decoder_review_request.json",decoderRequest);
 return{files,manifest,request,decoder_request:decoderRequest,config:C,counts:S.counts,derivations:S.derivations,
  planned_parent:artifacts.checkpointCommit,planned_base_tree:artifacts.checkpointTree};
}
