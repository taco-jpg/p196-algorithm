return function finalizeNewNegativeReviewPacket(s,c,oldRequests,H) {
"use strict";const J=x=>JSON.stringify(x,null,2)+"\n",pin=H.pinText;
function put(path,raw){s.raw[path]=raw;s.files[path]={path,mode:"100644",...pin(raw)};}
function desc(path){const f=s.files[path];if(!f)throw new Error("current descriptor "+path);return {path,bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob};}
const p=s.plan;
const f=JSON.parse(JSON.stringify(oldRequests.ops.required_review_fields));
for(const k of Object.keys(f))if(Object.prototype.hasOwnProperty.call(p,k))f[k]=p[k];
for(const key of ["accepted_donor_FULL_sha256","accepted_donor_inventory_sha256","accepted_donor_requirements_sha256","dependency_projection_sha256"])delete f[key];
Object.assign(f,{status:p.required_review_status,compile_status:p.required_compile_status,decoder_status:p.required_decoder_status,
 module:c.target.module,namespace:c.target.namespace,endpoints:c.target.endpoints,decoder_function_name:s.decoder_contract.function_name,
 source_api_review_commit:c.independent_source_API.commit,Root_source_API_commit:c.current_Root_source_API.commit,
 source_Root_API_adoption_sha256:c.current_Root_source_API.record.sha256,
 compiler_timeout_seconds:600,official_timeout_per_step:180,scheduled_proof_stage_budget_seconds:960,
 compile_child_outer_timeout_seconds:660,official_child_outer_timeout_seconds:420,
 address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true,
 decoder_source_reviewed:true,source_proof_unchanged:true,target_source_modified_for_audit:false,
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_object:null,actual_compile_receipt:null,actual_kernel_receipt:null,actual_axiom_receipt:null});
for(const row of s.dispatch_contract.bindings)f[row.field]=row.identity?.sha256||null;
const df=JSON.parse(JSON.stringify(oldRequests.decoder.required_review_fields));
Object.assign(df,{status:p.required_decoder_status,module:c.target.module,source_sha256:c.target.source.sha256,source_bytes:c.target.source.bytes,
 endpoint_count:3,decoder_function:s.decoder_contract.function_name,decoder_function_name:s.decoder_contract.function_name,
 decoder_sha256:desc("owned_decoder/decode_owned_original.js").sha256,decoder_git_blob:desc("owned_decoder/decode_owned_original.js").git_blob,decoder_bytes:desc("owned_decoder/decode_owned_original.js").bytes,
 producer_sha256:desc("print_retained_diagnostics.py").sha256,producer_git_blob:desc("print_retained_diagnostics.py").git_blob,producer_bytes:desc("print_retained_diagnostics.py").bytes,
 contract_sha256:desc("owned_decoder/binding_contract.json").sha256,contract_bytes:desc("owned_decoder/binding_contract.json").bytes,
 stdout_export_contract_sha256:desc("stdout_export_contract.json").sha256,original_intake_contract_sha256:desc("original_intake_contract.json").sha256,
 plan_sha256:desc("plan.json").sha256,source_manifest_sha256:null,accepted_donor_operations_commit:c.combined_donor.commit,
 role_projection_sha256:desc("owned_decoder/role_projection.json").sha256,branch:c.branch,workflow_path:c.workflow_path,
 actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_original_log:null,actual_decoder_binding:null});
const co=s.raw["run_first_compile.py"],ow=s.raw["official/run_same_object.py"];
const directReview=[...new Set([...co.matchAll(/review\['([^']+)'\]/g),...ow.matchAll(/review\['([^']+)'\]/g)].map(z=>z[1]))];
const absent=directReview.filter(k=>k!=="reviewed_commit"&&!Object.prototype.hasOwnProperty.call(f,k));
if(absent.length)throw new Error("missing consumer fields "+absent.join(","));
s.dispatch_contract.required_review_fields_count=Object.keys(f).length;s.dispatch_contract.required_decoder_review_fields_count=Object.keys(df).length;
put("activation_dispatch_contract.json",J(s.dispatch_contract));
put("metadata/current_consumer_coverage.json",J({schema:"p196.new_negative22.current_consumer_coverage.v1",operations_required_fields:Object.keys(f),operations_required_fields_count:Object.keys(f).length,decoder_required_fields:Object.keys(df),decoder_required_fields_count:Object.keys(df).length,actual_direct_review_selectors:directReview,exact_dispatch_fields:s.dispatch_contract.bindings.map(z=>z.field),dispatch_field_count:27,reviewed_commit_rule:"The independent reviewer must bind the actual final immutable operations commit. Root uses it as the activation candidate's sole expected parent.",manifest_rule:"The two outer requests bind the actual final source manifest; the manifest excludes itself and these requests to avoid a cycle.",source_evaluations:0}));
put("source_only_boundary.json",J({schema:"p196.new_negative22.current_source_only_boundary.v1",status:"INERT_COMPLETE_SOURCE_PENDING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW",source:c.target,source_API:c.independent_source_API,Root_source_API:c.current_Root_source_API,current_accepted_dependencies:13,complete_target_closure:14,restoration_paths:35,payload_locators:35,prospective_compile_protections:36,prospective_official_protections:58,checkout_payloads:20,checkout_bytes:1357572,checkout_maximum_payload_bytes:800836,ordered_endpoint_count:3,diagnostic_roles:37,first_compile_timeout_seconds:600,official_timeout_per_step:180,scheduled_proof_stage_budget_seconds:960,source_workload_unmeasured:true,source_unchanged:true,source_status:"UNCOMPILED",actual_compile_object:null,actual_source_commit:null,actual_run_id:null,actual_job_id:null,original_requests:0,decoder_invocations:0,compiler_calls:0,kernel_calls:0,fresh_axiom_calls:0,old_import_recompiles:0,old_accepted_proof_replays:0,execution_authorized:false,activation_owner:"Root",publication_does_not_activate:true,expected_success_custody_limit:"Each exported body remains capped at4MiB and total16MiB. Any omitted/oversized body blocks actual acceptance; runtime and object sizes are unmeasured.",P196:"UNRESOLVED"}));
const exclude=new Set(["source_manifest.json","review_request.json","owned_decoder/review_request.json"]);
const rows=Object.values(s.files).filter(z=>!exclude.has(z.path)).sort((a,b)=>a.path.localeCompare(b.path));
const manifest={schema:"p196-hosted-candidate110-new-negative22-source-manifest-v1",status:"INERT_SOURCE_PENDING_INDEPENDENT_REVIEW",package:c.new_prefix,module:c.target.module,source:c.target.source,source_commit:c.target.source_commit,source_API:c.independent_source_API,Root_source_API:c.current_Root_source_API,accepted_dependencies:13,target_closure:14,counts:s.counts,files:rows,file_count:rows.length,self_and_two_outer_requests_excluded:true,retained_history:{SevenCell_paths:125,Concrete21_paths:139,input_checkpoint_commit:"c456b1d1a5689a663799bb883c0e14027ae20496",program_checkpoint_commit:"4c9d84c4920c0886705d89dfe9466ea198b4ee4c",prepublication_failures_and_corrections_preserved:true},source_only:true,execution_authorized:false,compiler_calls:0,decoder_calls:0,original_calls:0};
put("source_manifest.json",J(manifest));
f.source_manifest_sha256=s.files["source_manifest.json"].sha256;df.source_manifest_sha256=f.source_manifest_sha256;
const type=v=>v===null?"null":Array.isArray(v)?"array":Number.isInteger(v)?"integer":typeof v;
const request={schema:"p196-new-negative22-current-operations-source-review-request-v1",status:"INDEPENDENT_CURRENT_OPERATIONS_AND_DECODER_SOURCE_REVIEW_REQUESTED",
 package:c.new_prefix,module:c.target.module,source:c.target,source_API:c.independent_source_API,Root_source_API:c.current_Root_source_API,
 source_manifest:desc("source_manifest.json"),plan:desc("plan.json"),coordinator:desc("run_first_compile.py"),requirements:desc("requirements.json"),dependency_guard:desc("require_actual_dependencies.py"),official_wrapper:desc("official/run_same_object.py"),official_helper:desc("official/replay_owned_module.py"),
 decoder:desc("owned_decoder/decode_owned_original.js"),decoder_contract:desc("owned_decoder/binding_contract.json"),exact_derivation:desc("derivations/summary.json"),current_metadata_comparisons:desc("validation/current_binding_rollup.json"),
 required_status:p.required_review_status,required_compile_status:p.required_compile_status,required_decoder_status:p.required_decoder_status,
 required_review_fields_count:Object.keys(f).length,required_review_fields:f,required_reviewed_commit_rule:"Exact actual final immutable operations commit; no prefilled or invented activation identity.",required_typed_values:Object.fromEntries(Object.entries(f).map(([k,v])=>[k,type(v)])),
 source_only:true,execution_authorized:false,review_scope:["Ten reversible source derivatives from accepted13-import SevenCell and combined Concrete21 machinery; preserve accepted source/object identities without replaying donor validators.","Current exact mathematical source/API selectors,35restoration paths,20checkout payloads,36compile and58official protections, three qualified endpoints.","One new600s compile, one180s check of the exact produced object, one180s fresh imported3endpoint audit; no accepted dependency build.","All current executable source/status/count/sum/maximum/origin/hash gates and27actual dispatch selectors.","The new37role decoder source and producer with unchanged byte algorithms and bounded whole-original intake."],
 excluded:["No subject, compiler, kernel, producer, decoder or fixture evaluation.","No original log/archive read, workflow activation or ref mutation.","No physical calculation, accepted validator or prior proof replay."],
 expected_actual_source_commit:null,expected_actual_run_id:null,expected_actual_job_id:null,actual_object:null,actual_receipts:null,activation_owner:"Root",P196:"UNRESOLVED"};
put("review_request.json",J(request));
const dr={schema:"p196-new-negative22-owned-compile-official-decoder-source-review-request-v1",status:"INDEPENDENT_CURRENT_DECODER_SOURCE_REVIEW_REQUESTED",package:c.new_prefix,module:c.target.module,required_status:p.required_decoder_status,required_review_fields_count:Object.keys(df).length,required_review_fields:df,
 source_manifest:desc("source_manifest.json"),plan:desc("plan.json"),decoder:desc("owned_decoder/decode_owned_original.js"),producer:desc("print_retained_diagnostics.py"),contract:desc("owned_decoder/binding_contract.json"),stdout_contract:desc("stdout_export_contract.json"),intake_contract:desc("original_intake_contract.json"),role_projection:desc("owned_decoder/role_projection.json"),exact_derivation:desc("derivations/owned_decoder__decode_owned_original.js.json"),unchanged_byte_spans:desc("validation/current_decoder_spans.json"),
 accepted_parent:s.decoder_contract.accepted_donor,source_only:true,execution_authorized:false,decoder_evaluation_authorized:false,actual_decoder_binding:null,actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_log:null,
 review_scope:["Exact name/path derivative from the accepted Concrete21 decoder,37 ordered fixed roles shared with the producer.","Five byte helpers and566-byte whole UTF8 preparse gate unchanged; no decoder or fixture evaluation.","4MiB/file16MiBtotal3072bytechunks64MiBwhole UTF8 and complete record/order/duplicate/chunk/terminal checks.","Root must bind the exact final operations and actual source/run/job/workspace/whole-raw identity before a separate sole invocation."]};
put("owned_decoder/review_request.json",J(dr));s.request=request;s.decoder_request=dr;s.manifest=manifest;return s;
};