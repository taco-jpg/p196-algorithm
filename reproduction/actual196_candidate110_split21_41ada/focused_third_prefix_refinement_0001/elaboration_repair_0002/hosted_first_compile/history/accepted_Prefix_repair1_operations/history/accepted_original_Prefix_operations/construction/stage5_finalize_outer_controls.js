function finalizePersistentRegisterPacket(S,I,task,checks,comparisonSource,finalizerSource,H) {
 const O=JSON.parse(JSON.stringify(S.files)),C=S.config,P=S.plan,clone=x=>JSON.parse(JSON.stringify(x));
 const put=(path,value)=>{const raw=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n";return O[path]={raw,pin:H.pinText(raw),new_raw:true};};
 const desc=p=>({path:p,...O[p].pin});
 const generic=[["DepthThreeAliasSeparation0001",task.short],["depth_three_alias_separation_0001",task.snake],["depth-three-alias-separation-0001",task.kebab],["DEPTH_THREE_ALIAS_SEPARATION_0001","PERSISTENT_PREFIX_REGISTER_0001"],["depth_three_alias","persistent_prefix_register"]];
 const rename=s=>generic.reduce((x,[a,b])=>x.split(a).join(b),s);
 const names=x=>typeof x==="string"?rename(x):Array.isArray(x)?x.map(names):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[rename(k),names(v)])):x;
 if(checks.failed!==0)throw Error("Current binding failures remain");
 put("validation/current_source_data_comparisons.json",checks);
 put("validation/compare_current_source_data.js",comparisonSource);
 put("construction/stage5_finalize_outer_controls.js",finalizerSource);
 const oldQ=JSON.parse(I["review_request.json"].raw),oldD=JSON.parse(I["owned_decoder/review_request.json"].raw);
 const qfields=names(oldQ.required_review_fields),df=names(oldD.required_review_fields);
 for(const k of Object.keys(qfields))if(Object.hasOwn(P,k))qfields[k]=clone(P[k]);
 delete qfields.official_timeout_per_step;
 Object.assign(qfields,{status:P.required_review_status,compile_status:P.required_compile_status,decoder_status:P.required_decoder_status,
   namespace:C.namespace,module:C.module,endpoint_count:5,endpoints:C.endpoints,source_sha256:task.source.sha256,source_bytes:7372,source_git_blob:task.source.git_blob,
   source_api_review_commit:task.independent_API_commit,Root_source_API_commit:task.root_API_commit,
   source_API_target_selector:"generic_donor",
   compiler_timeout_seconds:120,official_timeout_by_stage:C.official_timeouts,same_object_kernel_timeout_seconds:120,fresh_imported_axiom_audit_timeout_seconds:60,
   decoder_function_name:P.owned_stdout_decoder.function_name,planned_fresh_endpoint_count:5,target_axiom_print_commands:5,
   parent_source_prefix:task.source_prefix,parent_source_files:5,both_bootstrap_aliases_present:true,source_directory_sparse_checkout_complete:true});
 Object.assign(df,{status:P.required_decoder_status,module:C.module,source_sha256:task.source.sha256,source_bytes:7372,endpoint_count:5,
   decoder_function:P.owned_stdout_decoder.function_name,decoder_function_name:P.owned_stdout_decoder.function_name,
   decoder_sha256:O["owned_decoder/decode_owned_original.js"].pin.sha256,decoder_git_blob:O["owned_decoder/decode_owned_original.js"].pin.git_blob,decoder_bytes:O["owned_decoder/decode_owned_original.js"].pin.bytes,
   producer_sha256:O["print_retained_diagnostics.py"].pin.sha256,producer_git_blob:O["print_retained_diagnostics.py"].pin.git_blob,producer_bytes:O["print_retained_diagnostics.py"].pin.bytes,
   contract_sha256:O["owned_decoder/binding_contract.json"].pin.sha256,contract_bytes:O["owned_decoder/binding_contract.json"].pin.bytes,
   stdout_export_contract_sha256:O["stdout_export_contract.json"].pin.sha256,original_intake_contract_sha256:O["original_intake_contract.json"].pin.sha256,
   plan_sha256:O["plan.json"].pin.sha256,accepted_donor_operations_commit:task.donor.commit,
   role_projection_sha256:O["owned_decoder/role_projection.json"].pin.sha256,branch:C.branch,workflow_path:C.workflow_path});
 const dispatch=JSON.parse(O["activation_dispatch_contract.json"].raw);
 dispatch.required_review_fields_count=Object.keys(qfields).length;
 dispatch.required_decoder_review_fields_count=Object.keys(df).length;
 put("activation_dispatch_contract.json",dispatch);
 const manifest={schema:"p196-hosted-persistent-prefix-register-0001-source-manifest-v1",
   status:"INERT_SOURCE_PENDING_INDEPENDENT_OPERATIONS_AND_DECODER_REVIEW",package:C.package,module:C.module,
   source:task.source,source_commit:task.source_commit,source_API:S.source_API,Root_source_API:S.Root_source_API,
   accepted_dependencies:13,target_closure:14,
   counts:{restoration_paths:35,payload_locators:35,compile_protections:36,official_protections:58,
     checkout_payloads:20,checkout_bytes:S.counts.checkout_bytes,checkout_maximum_payload_bytes:S.counts.checkout_max,
     endpoint_count:5,diagnostic_roles:37,dispatch_fields:27},
   source_directory:{commit:task.source_commit,prefix:task.source_prefix,files:5,inventory:desc("history/parent_source_inventory.json"),
     actual_directory_snapshot:desc("inputs/canonical_parent_source_directory.json"),both_workflow_consumers_bound:true},
   resource_contract:{compile_seconds:120,kernel_seconds:120,audit_seconds:60,address_space_limit_bytes:8589934592,lean_threads:1,stack_kib:262144,warning_as_error:true},
   files:Object.entries(O).map(([path,f])=>({path,mode:"100644",...f.pin})).sort((a,b)=>a.path.localeCompare(b.path)),
   file_count:Object.keys(O).length,self_and_two_outer_requests_excluded:true,
   donor:task.donor,retained_custody:"Exact donor sources and current reversible derivations are included. Historical validations and proof computations were not replayed.",
   source_only:true,execution_authorized:false,compiler_calls:0,kernel_calls:0,decoder_calls:0,original_calls:0,ref_calls:0};
 put("source_manifest.json",manifest);
 for(const row of dispatch.bindings)qfields[row.field]=O[row.path].pin.sha256;
 df.source_manifest_sha256=O["source_manifest.json"].pin.sha256;
 const request={schema:"p196-persistent-prefix-register-0001-current-operations-source-review-request-v1",
   status:"INDEPENDENT_CURRENT_OPERATIONS_AND_DECODER_SOURCE_REVIEW_REQUESTED",
   package:C.package,module:C.module,source:task.source,source_API:S.source_API,Root_source_API:S.Root_source_API,
   reviewed_template:task.donor,source_manifest:desc("source_manifest.json"),plan:desc("plan.json"),coordinator:desc("run_first_compile.py"),
   requirements:desc("requirements.json"),dependency_guard:desc("require_actual_dependencies.py"),
   official_wrapper:desc("official/run_same_object.py"),official_helper:desc("official/replay_owned_module.py"),
   decoder:desc("owned_decoder/decode_owned_original.js"),decoder_contract:desc("owned_decoder/binding_contract.json"),
   exact_derivation:desc("metadata/program_source_derivations.json"),current_metadata_comparisons:desc("validation/current_source_data_comparisons.json"),
   required_status:P.required_review_status,required_compile_status:P.required_compile_status,required_decoder_status:P.required_decoder_status,
   required_review_fields_count:Object.keys(qfields).length,required_review_fields:qfields,
   required_reviewed_commit_rule:"The exact final immutable current operations commit, never an invented activation identity.",
   required_typed_values:{integers:"Exact integers; booleans cannot satisfy integer fields.",booleans:"Exact JSON booleans.",nulls:"All future actual tuple, object and receipt fields remain null."},
   source_only:true,execution_authorized:false,
   review_scope:[
     "Ten exact current source derivatives from the accepted corrected DepthThree f8fede80 packet; no old validators or mathematical proofs.",
     "Exact original generic source, nested generic_donor peer selector, genuine Root generic adoption and thirteen unchanged accepted source/object pairs.",
     "Current restoration/checkout/compile/official protection fixtures and all 27 executable dispatch digests; both required helper aliases.",
     "The five exact original top-level source files must be present at plan.parent_source_prefix and selected by both workflow sparse checkout and artifact preservation.",
     "Compile120/kernel120/audit60, 8GiB, j1, stack262144, fatal warnings; one new target compile and separately receipted same-object stages.",
     "Current name-only 37-role producer/decoder derivatives, unchanged five byte helpers and complete 566-byte UTF8 gate; no source evaluation."
   ],
   excluded:["No subject/runtime/compiler/kernel/producer/decoder/fixture or finite physical computation.","No original/archive, ref or activation action.","No claim of stage2 accepted object, numeric-candidate correspondence or P196 resolution."],
   expected_actual_source_commit:null,expected_actual_run_id:null,expected_actual_job_id:null,actual_object:null,actual_receipts:null,
   activation_owner:"Root",P196:"UNRESOLVED",
   retained_comparisons:{source_API:632,source_static_observations:18,Root_distinct_source_bindings:36,old_comparisons_replayed:0},
   current_author_comparisons:{new_binding_comparisons:checks.passed,failed:checks.failed,exact_new_program_inverses:10,unchanged_decoder_spans:6},
   current_review_scope:"Independent current operations and decoder source acceptance are required before Root activation. Source/API acceptance is not compiled acceptance."};
 put("review_request.json",request);
 const decoderRequest={schema:"p196-persistent-prefix-register-0001-owned-compile-official-decoder-source-review-request-v1",
   status:"INDEPENDENT_CURRENT_DECODER_SOURCE_REVIEW_REQUESTED",package:C.package,module:C.module,
   required_status:P.required_decoder_status,required_review_fields_count:Object.keys(df).length,required_review_fields:df,
   source_manifest:desc("source_manifest.json"),plan:desc("plan.json"),decoder:desc("owned_decoder/decode_owned_original.js"),
   producer:desc("print_retained_diagnostics.py"),contract:desc("owned_decoder/binding_contract.json"),
   stdout_contract:desc("stdout_export_contract.json"),intake_contract:desc("original_intake_contract.json"),role_projection:desc("owned_decoder/role_projection.json"),
   exact_derivation:desc("derivations/owned_decoder__decode_owned_original.js.json"),unchanged_byte_spans:desc("validation/current_decoder_spans.json"),
   accepted_parent:task.donor,earlier_accepted_lineage:clone(oldD.accepted_parent),
   source_only:true,execution_authorized:false,decoder_evaluation_authorized:false,actual_decoder_binding:null,
   actual_source_commit:null,actual_run_id:null,actual_job_id:null,actual_log:null,
   review_scope:["Exact current module/path/protocol spelling derivative, 37 ordered roles and fixed paths.",
     "Five byte helpers and whole UTF8 preparse gate unchanged from the accepted donor.",
     "Root owns one future original request and one decoder invocation only after complete whole-raw custody and independent actual two-header binding.",
     "All actual values remain null and source review does not infer proof success."],
   current_review_scope:"Current exact producer/decoder bytes, paths, caps, plan and manifest bindings only; no source or fixture execution."};
 put("owned_decoder/review_request.json",decoderRequest);
 return {...S,files:O,manifest,request,decoder_request:decoderRequest};
}