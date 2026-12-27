function verifyRemainingFiveActual352HostBoundary(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
function text(p,label){req(p&&typeof p.body==="string",label+" complete text");const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);checks.push(label+" exact whole bytes");return JSON.parse(p.body);}
const jobs=text(I.terminal_jobs,"terminal jobs"),a=text(I.activation,"current activation"),spec=text(I.host_spec,"selected host spec");
text(I.root_source_review,"Root source review");text(I.fresh_clearance,"fresh clearance");
const sourceId=U.rawIdentity(U.utf8Encode(I.host_source.body));U.assertIdentity(sourceId,norm(I.host_source.record),"host source");checks.push("Exact reviewed host source body");
const logId=U.rawIdentity(U.utf8Encode(I.original_log.body,33554432));U.assertIdentity(logId,norm(I.original_log.record),"original LOG");checks.push("Exact whole original LOG");
const e=I.execution,job=jobs.jobs.find(x=>x.id===e.job_id);
req(jobs.total_count===1&&jobs.jobs.length===1&&!!job,"Sole actual terminal job");
req(job.status==="completed"&&["success","failure"].includes(job.conclusion),"Terminal genuine job outcome");req(e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE"),"External terminal classification");
req(job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit,"Terminal exact source run attempt");
req(job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Workflow and displayed job identity");
req(job.head_branch===spec.branch,"Exact owned research branch");
for(const n of [2,3,5,6])req(job.steps.some(x=>x.number===n&&x.status==="completed"&&x.conclusion==="success"),"Metadata-completed required source/custody step"+n);if(e.terminal_outcome==="SUCCESS")req(job.steps.some(x=>x.number===4&&x.conclusion==="success"),"Successful native host step");
req(a.state==="ROOT_BOUND_ONE_NEXT18_PRIMARY_FOR_REMAINING5_AFTER340"&&a.base_commit===e.base_commit,"Exact active state and sole clean base");
req(a.workflow_name===spec.workflow.name&&a.job_name===spec.workflow.job_name&&a.job_key===spec.workflow.job_key,"Selected activation workflow identity");
req(a.controller_git_blob===norm(I.host_source.record).computed_git_blob&&a.spec_git_blob===norm(I.host_spec.record).computed_git_blob,"Activation exact host and spec");
req(a.root_host_review===norm(I.root_source_review.record).computed_git_blob&&a.fresh_carrier_clearance===norm(I.fresh_clearance.record).computed_git_blob,"Actual source review and fresh clearance bound");
req(a.parent_artifact_id===17964920078&&spec.parent.artifact.id===17964920078,"Sole selected current parent");
req(I.activation_delta.length===2&&I.activation_delta.some(x=>x.path===spec.workflow.active_path&&x.before===null&&x.after.sha===a.workflow_git_blob)&&I.activation_delta.some(x=>x.path===spec.workflow.activation_path&&x.before.sha==="b92bab7012dbcc7af98a3488bd0b63b2190f2201"&&x.after.sha===norm(I.activation.record).computed_git_blob),"Exact two-path activation");
const native=text(I.native_decoder,"native decoder result"),bindings=text(I.binding_decoder,"binding decoder result");
U.assertIdentity(norm(native.original_log),norm(I.original_log.record),"native same LOG");U.assertIdentity(norm(bindings.original_log),norm(I.original_log.record),"bindings same LOG");checks.push("Both decoded streams use the same authenticated original LOG");
req(native.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&native.files.length>0&&native.files.length<=106&&(e.terminal_outcome!=="SUCCESS"||native.files.length===106)&&native.raw_bytes===native.files.reduce((sum,f)=>sum+norm(f.record).bytes,0)&&Number.isSafeInteger(native.chunk_records)&&native.chunk_records>0,"Exact genuine native stream, complete106 required for success");
req(native.errors.length===0&&native.missing_members.length===0&&native.incomplete_transfers.length===0,"No missing or incomplete native originals");
req(bindings.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&bindings.files.length===2&&bindings.incomplete.length===0&&bindings.native31_files_added===0,"Two complete separate original bindings");
const expected=["receipts/current-component-binding.json","receipts/materialized-component-binding.json"];const bv={};
for(const member of expected){const f=bindings.files.find(x=>x.member===member);req(!!f,"Binding present "+member);U.assertIdentity(U.rawIdentity(U.utf8Encode(f.body)),norm(f.record),member);bv[member]=JSON.parse(f.body);const v=bv[member];req(v.source_commit===e.source_commit&&v.base_commit===e.base_commit&&v.run_id===e.run_id&&v.job_id===e.job_id&&v.attempt===1,"Binding actual execution "+member);req(v.workflow_name===spec.workflow.name&&v.job_name===spec.workflow.job_key&&v.root_input_review===a.root_host_review,"Binding workflow key and Root review "+member);}
req(bindings.reports.length===1&&bindings.reports[0].report.status==="ALL_TWO_ORIGINAL_BINDINGS_EXPORTED"&&bindings.reports[0].report.missing_originals.length===0&&bindings.reports[0].report.export_errors.length===0,"Original binding export completed");
const lines=I.original_log.body.split("\n");function marker(name){const hits=lines.filter(x=>x.includes(" "+name+" "));req(hits.length===1,"One original "+name+" marker");const raw=hits[0].slice(hits[0].indexOf(" "+name+" ")+name.length+2).replace(/\r$/,"");return{raw,record:U.rawIdentity(U.utf8Encode(raw)),value:JSON.parse(raw)};}
const source=marker("REMAINING5_NEXT18_SOURCE"),custody=marker("REMAINING5_NEXT18_CUSTODY"),compact=marker("REMAINING5_NEXT18_COMPACT");
req(source.value.status==="EXACT_SOURCE_GATE_PASSED"&&source.value.source_commit===e.source_commit&&source.value.selected_files===54&&source.value.provider_requests===0,"Actual source gate before intake");
req(source.value.new_modules===5&&source.value.full_endpoints===7&&source.value.explicit_arguments===96,"Actual selected five-module seven-endpoint96 scope");
const c=custody.value;req(c.status==="COMPLETE_OUTPUT_INVENTORY"&&Number.isSafeInteger(c.files)&&c.files>spec.counts.final_context_files&&c.files<=spec.limits.collection_file_limit&&c.custody_errors===0&&c.unverified_files===0&&c.fallback_upload_paths.length===0,"Complete bounded host custody");
req(c.whole_post_next18_verified===true&&c.retained_compact320_verified===true,"Whole selected current parent and retained compact authenticated by host");
req(c.request_counts.current_job_metadata_requests===1&&c.request_counts.parent_archive_endpoint_requests===1&&c.request_counts.parent_storage_transfers===1,"Exactly one observed current parent intake");
req(c.native_acceptance===false,"Host custody marker does not itself claim native admission");
const artifactOriginal=text(I.artifacts_metadata_original,"genuine current artifacts metadata");req(U.equalLosslessValues(artifactOriginal,I.artifacts_metadata),"Complete artifacts metadata matches current provider response");const artifacts=I.artifacts_metadata.artifacts;
req([1,2].includes(I.artifacts_metadata.total_count)&&artifacts.length===I.artifacts_metadata.total_count&&artifacts.every(x=>!x.expired&&x.workflow_run.id===e.run_id&&x.workflow_run.head_sha===e.source_commit),"One genuine primary and at most one genuine companion");
const primary=artifacts.find(x=>x.name==="original18-remaining5-post-next18-"+e.run_id+"-"+e.attempt),companion=artifacts.find(x=>x.name==="original18-remaining5-next18-compact-"+e.run_id+"-"+e.attempt);
req(primary&&Number.isSafeInteger(primary.id)&&Number.isSafeInteger(primary.size_in_bytes)&&primary.size_in_bytes>0&&/^sha256:[0-9a-f]{64}$/.test(primary.digest),"Actual primary metadata");
req(artifacts.every(x=>x===primary||x===companion),"No unexpected current artifact");
for(const ar of artifacts){req(Number.isSafeInteger(ar.id)&&Number.isSafeInteger(ar.size_in_bytes)&&ar.size_in_bytes>0&&/^sha256:[0-9a-f]{64}$/.test(ar.digest),"Well formed genuine artifact identity "+ar.id);req(I.original_log.body.includes(ar.digest.slice(7))&&I.original_log.body.includes("Artifact ID is "+ar.id),"Metadata joined to original upload receipt "+ar.id);}
const q=compact.value;let optional;
req(q.provider_requests===0&&q.native_processes===0,"Selector has zero provider and native actions");
if(q.status==="SELECTED_COMPLETE_COMPANION"){
 req(q.primary_artifact_id===primary.id&&q.native_acceptance===false,"Actual complete selection bound to genuine primary");
 req(Number.isSafeInteger(q.selected_existing_files)&&q.selected_existing_files>0&&q.complete_artifact_regular_files===q.selected_existing_files+1&&q.complete_artifact_regular_files<=spec.companion.maximum_files&&Number.isSafeInteger(q.selected_existing_bytes)&&q.selected_existing_bytes>0&&q.complete_uncompressed_bytes===q.selected_existing_bytes+norm(q.manifest_record).bytes&&q.complete_uncompressed_bytes<=spec.companion.maximum_bytes,"Complete bounded companion selection");
 req(q.original_outcome&&typeof q.original_outcome==="object","Genuine selector original native-outcome observation");
 optional={status:companion?"SELECTED_AND_UPLOADED":"SELECTED_BUT_NO_COMPANION_ARTIFACT",manifest_record:q.manifest_record,manifest_body_held:false,manifest_body_in_primary:false,artifact:companion||null,selected_existing_files:q.selected_existing_files,regular_files_including_manifest:q.complete_artifact_regular_files,complete_uncompressed_bytes:q.complete_uncompressed_bytes,original_outcome:q.original_outcome};
 if(companion)req(job.steps.some(x=>x.number===8&&x.status==="completed"&&x.conclusion==="success"),"Optional uploaded artifact joins completed upload step");
}else{
 req(q.status==="OMITTED_NO_PARTIAL_COMPANION_SELECTION"&&q.primary_retained===true&&q.native_acceptance_changed===false&&companion===undefined,"Optional omission preserves primary and native status");
 req(q.failure&&typeof q.failure.type==="string"&&typeof q.failure.message==="string","Exact genuine selection omission reason");
 optional={status:"OMITTED_NO_PARTIAL_COMPANION_SELECTION",failure:q.failure,artifact:null,manifest_body_held:false,manifest_body_in_primary:false};
}
req(I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false,"Current output ZIP bodies remain unrequested");
req(I.original_log_acquisition_requests===1,"Exactly one completed current original LOG request");
return{schema:"p196-root179-remaining5-actual352-host-boundary-review-v1",status:"PASS_GENUINE_CURRENT_REMAINING5_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING",execution:e,checks,check_count:checks.length,original_log:I.original_log.record,terminal_jobs:I.terminal_jobs.record,activation:I.activation.record,host_source:I.host_source.record,host_spec:I.host_spec.record,root_source_review:I.root_source_review.record,fresh_clearance:I.fresh_clearance.record,native_decoder:I.native_decoder.record,binding_decoder:I.binding_decoder.record,current_original_bindings:bindings.files.map(x=>({member:x.member,record:x.record})),original_markers:{source,custody,compact},artifacts_metadata:I.artifacts_metadata,object_payload:"ARTIFACT_ONLY_NOT_ACQUIRED",output_manifest_body:optional.status==="SELECTED_AND_UPLOADED"?"ARTIFACT_ONLY_IN_OPTIONAL_COMPANION_NOT_HELD":"OPTIONAL_NOT_AVAILABLE_OR_NOT_UPLOADED_NOT_HELD",primary_binding_body:"ARTIFACT_ONLY",binding_export_report_raw_body:"NOT_EXPORTED_REPORT_METADATA_ONLY_NO_RESERIALIZED_RAW_HASH_CLAIM",optional_companion_upload:optional,output_zip_body_requests:0,original_job_log_requests:1,native_admission:false,p196:"UNRESOLVED"};}