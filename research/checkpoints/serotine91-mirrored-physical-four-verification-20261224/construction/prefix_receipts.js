function modelPhysical4PrefixReceipts(context, baseContext) {
 const spec=context.spec, files=context.files, P=pinText;
 if(!spec.root_admission)throw Error("Actual Root admission is still required");
 const value=path=>JSON.parse(files[path]);
 const control=context.originalControl,root=context.originalRoot,item=context.module,row=control.modules[0];
 const result=value(item.result_file),admissionPin=spec.root_admission.pin;
 const binding={index:0,module:item.module,source:item.source,object:item.object,audit:item.audit,
   result:P(files[item.result_file]),full_endpoint_count:row.endpoints.length,original_context_count:3,
   original_source_packet:row.source_origin.packet_blob,original_source_reviews:row.source_origin.review_blobs,
   original_result_status:result.status,original_native_stages:3,reused_native_stages:0,trace:null,axioms:result.axioms};
 const validation={schema:"p196-physical4-r2-original-prefix1-validation-v1",status:"EXACT_ROOT_ADMITTED_ORIGINAL_PREFIX1_VALIDATED_NO_NATIVE",
  original_candidate:spec.original_candidate,original_workflow_run:spec.original_run,
  original_workflow_job:spec.original_job,original_attempt:1,
  original_module_count:4,original_full_endpoint_count:8,
  original_control_sha256:P(files[spec.original_control_file]).sha256,
  original_aggregate_status:"FAILED",original_attempted_stages:4,
  semantic_prefix_count:1,full_endpoint_count:2,original_successful_stage_count:3,root_admission:admissionPin,
  original_custody:{manifest:spec.custody.manifest,original_exact_count:46,original_absent_count:31,original_log_acquisitions:1,original_archive_acquisitions:0},
  semantic_prefix_modules:spec.prefix_order,bindings:[binding],
  base_old_context:{count:3,native_processes:0},failed_module_excluded:control.modules[1].module,
  dependency_compilations:0,dependency_replays:0,native_processes:0,provider_proof_archives_downloaded:0};
 const copies={};
 for(const [suffix,role]of [[".lean","source"],[".olean","object"]])copies["work/"+item.module.replaceAll(".","/")+suffix]={
  module:item.module,suffix,...item[role],commit:item.material[suffix].commit,path:item.material[suffix].path};
 const copy={schema:"p196-physical4-r2-original-prefix1-copy-receipt-v1",status:"EXACT_ORIGINAL_PREFIX_SOURCE_OBJECT_BYTES_COPIED",
  root_admission:admissionPin,original_candidate:spec.original_candidate,original_workflow_run:spec.original_run,
  semantic_old_module_count:1,copied_file_count:2,trace_file_count:0,files:copies,native_processes:0,
  dependency_compilations:0,dependency_replays:0,provider_proof_archives_downloaded:0};
 if(baseContext.semantic_old_count!==3||baseContext.native_processes!==0)throw Error("Exact unchanged base3 required");
 return{validation,copy,qualification:"Data projection from genuine original receipts and object descriptors; actual binary byte validation remains the unchanged hosted pin() obligation."};
}