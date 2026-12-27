function finalizeNN22NilControls(state,donor,H){
 const s=JSON.parse(JSON.stringify(state)),c=s.config,f=s.files,p=s.plan;
 const j=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 function put(path,raw){s.raw[path]=raw;f[path]={path,mode:"100644",...H.pinText(raw)};return f[path];}
 function desc(path){const x=f[path];return {path,bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob};}
 const op=clone(JSON.parse(donor["review_request.json"]).required_review_fields);
 for(const k of Object.keys(op))if(Object.hasOwn(p,k))op[k]=clone(p[k]);
 Object.assign(op,{
  plan_sha256:f["plan.json"].sha256,coordinator_sha256:f["run_first_compile.py"].sha256,source_manifest_sha256:null,
  source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,source_git_blob:c.target.source.git_blob,
  source_api_review_commit:c.independent_source_API.commit,namespace:c.target.namespace,Root_source_API_commit:c.Root_source_API.commit,
  source_proof_unchanged:true,decoder_function_name:c.decoder_function,compiler_timeout_seconds:c.compiler_timeout_seconds,
  repair_status:p.required_repair_status,branch:c.branch,workflow_path:c.workflow_path,
  source_preparation_commit:c.target.source_commit,source_unchanged_from_current_API:true,material_source_changed:true,
  prior_failed_original_run_id:c.prior_failed_attempt.actual.run_id,prior_failed_original_closed:true,
  prior_failed_compiler_invocations:1,unchanged_resource_bounds:true
 });
 const dec=clone(JSON.parse(donor["owned_decoder/review_request.json"]).required_review_fields);
 Object.assign(dec,{
  source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,decoder_function:c.decoder_function,decoder_function_name:c.decoder_function,
  decoder_sha256:f["owned_decoder/decode_owned_original.js"].sha256,decoder_git_blob:f["owned_decoder/decode_owned_original.js"].git_blob,decoder_bytes:f["owned_decoder/decode_owned_original.js"].bytes,
  producer_sha256:f["print_retained_diagnostics.py"].sha256,producer_git_blob:f["print_retained_diagnostics.py"].git_blob,producer_bytes:f["print_retained_diagnostics.py"].bytes,
  contract_sha256:f["owned_decoder/binding_contract.json"].sha256,contract_bytes:f["owned_decoder/binding_contract.json"].bytes,
  stdout_export_contract_sha256:f["stdout_export_contract.json"].sha256,original_intake_contract_sha256:f["original_intake_contract.json"].sha256,
  plan_sha256:f["plan.json"].sha256,source_manifest_sha256:null,accepted_donor_operations_commit:c.donor.commit,
  role_projection_sha256:f["owned_decoder/role_projection.json"].sha256,branch:c.branch,workflow_path:c.workflow_path,
  repair_status:"PASS_CANDIDATE110_NEW_NEGATIVE_CONSTRAINTS_FINAL_NIL_BRANCH_REPAIR1_DECODER_BINDING",
  prior_failed_original_closed:true,current_source_preparation_commit:c.target.source_commit
 });
 const dispatch=clone(s.dispatch_contract);
 dispatch.required_review_fields_count=Object.keys(op).length;dispatch.required_decoder_review_fields_count=Object.keys(dec).length;
 put("activation_dispatch_contract.json",j(dispatch));s.dispatch_contract=dispatch;
 put("validation/input_reference.json",j({schema:"p196-NN22-final-nil-repair1-current-binding-input-reference-v1",
  comparator:desc("validation/compare_current_bindings_initial.js"),
  comparator_input:"All current path descriptors and exact raw bodies named below; accepted donor bodies are retained under the historical alias prefix.",
  current_paths:Object.keys(f).filter(path=>!path.startsWith("history/accepted_NN22_first_compile_packet/")).sort().map(path=>desc(path)),
  accepted_donor_commit:c.donor.commit,accepted_donor_alias_prefix:"history/accepted_NN22_first_compile_packet/",
  current_result:desc("validation/current_binding_rollup.json"),old_checks_replayed:0,subject_calls:0
 }));
 const manifest={schema:"p196-hosted-candidate110-new-negative22-source-manifest-v1",status:"INERT_FINAL_NIL_BRANCH_REPAIR1_OPERATIONS_AND_DECODER_SOURCE",
  module:c.target.module,package:c.new_prefix,source_preparation_commit:c.target.source_commit,source:c.target.source,
  mathematical_source_status:"UNCOMPILED",accepted_dependencies:13,target_closure:14,endpoint_count:3,
  prospective_original_paths:36,prospective_compile_protections:37,prospective_official_protections:59,
  immediate_accepted_donor:c.donor.commit,retained_donor_paths:375,
  files:Object.values(f).sort((a,b)=>a.path.localeCompare(b.path)).map(x=>({path:x.path,mode:x.mode,bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob})),
  excluded_current_controls:["source_manifest.json","review_request.json","owned_decoder/review_request.json"],
  actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,
  source_only:true,execution_authorized:false,old_proof_replays:0,compiler_calls:0,decoder_calls:0,original_requests:0,ref_mutations:0,activation_owner:"Root",P196:"UNRESOLVED"};
 manifest.file_count=manifest.files.length;
 put("source_manifest.json",j(manifest));s.manifest=manifest;
 op.source_manifest_sha256=f["source_manifest.json"].sha256;dec.source_manifest_sha256=f["source_manifest.json"].sha256;
 s.ops_required_fields=op;s.decoder_required_fields=dec;
 const request={
  schema:"p196-NN22-final-nil-repair1-current-operations-source-review-request-v1",
  status:"INDEPENDENT_CURRENT_OPERATIONS_AND_DECODER_SOURCE_REVIEW_REQUESTED",package:c.new_prefix,module:c.target.module,
  source:c.target,source_API:c.independent_source_API,Root_source_API:c.Root_source_API,
  source_manifest:desc("source_manifest.json"),plan:desc("plan.json"),coordinator:desc("run_first_compile.py"),
  requirements:desc("requirements.json"),dependency_guard:desc("require_actual_dependencies.py"),
  official_wrapper:desc("official/run_same_object.py"),official_helper:desc("official/replay_owned_module.py"),
  decoder:desc("owned_decoder/decode_owned_original.js"),decoder_contract:desc("owned_decoder/binding_contract.json"),
  exact_derivation:desc("derivations/summary.json"),current_metadata_comparisons:desc("validation/current_binding_rollup.json"),
  required_status:p.required_review_status,required_compile_status:p.required_compile_status,required_decoder_status:p.required_decoder_status,
  required_review_fields_count:Object.keys(op).length,required_review_fields:op,
  required_reviewed_commit_rule:"Bind the exact current immutable operations commit, tree and sole parent; no invented candidate or execution identifiers.",
  required_typed_values:Object.fromEntries(Object.entries(op).map(([k,v])=>[k,v===null?"null":Array.isArray(v)?"array":typeof v])),
  accepted_donor:c.donor,prior_closed_failure:c.prior_failed_attempt,
  review_scope:[
   "Review only the current changed-source operations and bindings; adopt accepted donor reviews and all prior proof results without replay.",
   "Exact current source/API fields and all executable digest, status, count, byte-sum, maximum, source-size, origin and resource guards.",
   "Thirty-six restored paths and payloads; thirteen accepted imports/fourteen target closure; thirty-seven compile and fifty-nine official protections.",
   "One first 600-second compile of the new 124122-byte source, one 180-second same-object kernel replay and one 180-second fresh three-endpoint imported audit.",
   "Current thirty-seven-role producer/decoder and exact whole-log intake limits; five byte helpers and the 566-byte UTF8 gate remain unchanged.",
   "The prior failed original and decoder are permanently closed. The material two-edit source repair is preserved; no old-source attempt is reopened."
  ],
  excluded:["No subject, compiler, kernel, producer, decoder, parser or fixture invocation.","No original log/archive reads, workflow activation or ref mutation.","No physical computation, old proof or accepted-validator replay."],
  source_only:true,execution_authorized:false,expected_actual_source_commit:null,expected_actual_run_id:null,expected_actual_job_id:null,
  actual_object:null,actual_receipts:null,activation_owner:"Root",P196:"UNRESOLVED"
 };
 put("review_request.json",j(request));s.request=request;
 const dr={
  schema:"p196-NN22-final-nil-repair1-current-decoder-source-review-request-v1",status:"INDEPENDENT_CURRENT_DECODER_SOURCE_REVIEW_REQUESTED",
  package:c.new_prefix,module:c.target.module,required_status:p.required_decoder_status,
  required_review_fields_count:Object.keys(dec).length,required_review_fields:dec,
  source_manifest:desc("source_manifest.json"),plan:desc("plan.json"),decoder:desc("owned_decoder/decode_owned_original.js"),
  producer:desc("print_retained_diagnostics.py"),contract:desc("owned_decoder/binding_contract.json"),
  stdout_contract:desc("stdout_export_contract.json"),intake_contract:desc("original_intake_contract.json"),
  role_projection:desc("owned_decoder/role_projection.json"),exact_derivation:desc("derivations/owned_decoder__decode_owned_original.js.json"),
  unchanged_byte_spans:desc("validation/current_decoder_spans.json"),accepted_parent:s.decoder_contract.accepted_donor,
  source_only:true,execution_authorized:false,decoder_evaluation_authorized:false,
  actual_decoder_binding:null,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_log:null,
  review_scope:"Current exact rename/path/protocol derivative and producer-role binding only. Preserve all thirty-seven roles, order, body/chunk limits, whole UTF8 guard and byte helpers. No decoder, observer, fixture or original calls."
 };
 put("owned_decoder/review_request.json",j(dr));s.decoder_request=dr;
 return s;
}
return {finalizeNN22NilControls};
