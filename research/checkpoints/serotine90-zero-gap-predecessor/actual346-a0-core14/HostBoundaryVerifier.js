function verifyA0Actual346HostBoundary(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
function text(p,label){req(p&&typeof p.body==="string",label+" complete text");const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);checks.push(label+" exact whole bytes");return JSON.parse(p.body);}
const jobs=text(I.terminal_jobs,"terminal jobs"),a=text(I.activation,"current activation"),spec=text(I.host_spec,"selected host spec");
text(I.root_source_review,"Root source review");text(I.fresh_clearance,"fresh clearance");
const sourceId=U.rawIdentity(U.utf8Encode(I.host_source.body));U.assertIdentity(sourceId,norm(I.host_source.record),"host source");checks.push("Exact reviewed host source body");
const logId=U.rawIdentity(U.utf8Encode(I.original_log.body,33554432));U.assertIdentity(logId,norm(I.original_log.record),"original LOG");checks.push("Exact whole original LOG");
const e=I.execution,job=jobs.jobs.find(x=>x.id===e.job_id);
req(jobs.total_count===1&&jobs.jobs.length===1&&!!job,"Sole actual terminal job");
req(job.status==="completed"&&job.conclusion==="success","Terminal job success");
req(job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit,"Terminal exact source run attempt");
req(job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Workflow and displayed job identity");
req(job.head_branch===spec.branch,"Exact owned research branch");
for(const n of [2,3,4,5,6,7,8])req(job.steps.some(x=>x.number===n&&x.status==="completed"&&x.conclusion==="success"),"Completed required workflow step"+n);
req(a.state==="ROOT_BOUND_ONE_SIX_COMPANION_FOR_A0_RETRY_CORE14"&&a.base_commit===e.base_commit,"Exact active state and sole clean base");
req(a.workflow_name===spec.workflow.name&&a.job_name===spec.workflow.job_name&&a.job_key===spec.workflow.job_key,"Selected activation workflow identity");
req(a.controller_git_blob===norm(I.host_source.record).computed_git_blob&&a.spec_git_blob===norm(I.host_spec.record).computed_git_blob,"Activation exact host and spec");
req(a.root_host_review===norm(I.root_source_review.record).computed_git_blob&&a.fresh_carrier_clearance===norm(I.fresh_clearance.record).computed_git_blob,"Actual source review and fresh clearance bound");
req(a.parent_artifact_id===17961220286&&spec.parent.artifact.id===17961220286,"Sole selected current parent");
req(I.activation_delta.length===2&&I.activation_delta.some(x=>x.path===spec.workflow.active_path&&x.before===null&&x.after.sha===a.workflow_git_blob)&&I.activation_delta.some(x=>x.path===spec.workflow.activation_path&&x.before.sha==="413e3f08593e0c450cca238f7c1a9135906fddaa"&&x.after.sha===norm(I.activation.record).computed_git_blob),"Exact two-path activation");
const native=text(I.native_decoder,"native decoder result"),bindings=text(I.binding_decoder,"binding decoder result");
U.assertIdentity(norm(native.original_log),norm(I.original_log.record),"native same LOG");U.assertIdentity(norm(bindings.original_log),norm(I.original_log.record),"bindings same LOG");checks.push("Both decoded streams use the same authenticated original LOG");
req(native.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&native.files.length===31&&native.raw_bytes===406446&&native.chunk_records===32,"Exact complete native31 transport");
req(native.errors.length===0&&native.missing_members.length===0&&native.incomplete_transfers.length===0,"No missing or incomplete native originals");
req(bindings.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&bindings.files.length===2&&bindings.incomplete.length===0&&bindings.native31_files_added===0,"Two complete separate original bindings");
const expected=["receipts/current-component-binding.json","receipts/materialized-component-binding.json"];const bv={};
for(const member of expected){const f=bindings.files.find(x=>x.member===member);req(!!f,"Binding present "+member);U.assertIdentity(U.rawIdentity(U.utf8Encode(f.body)),norm(f.record),member);bv[member]=JSON.parse(f.body);const v=bv[member];req(v.source_commit===e.source_commit&&v.base_commit===e.base_commit&&v.run_id===e.run_id&&v.job_id===e.job_id&&v.attempt===1,"Binding actual execution "+member);req(v.workflow_name===spec.workflow.name&&v.job_name===spec.workflow.job_key&&v.root_input_review===a.root_host_review,"Binding workflow key and Root review "+member);}
req(bindings.reports.length===1&&bindings.reports[0].report.status==="ALL_TWO_ORIGINAL_BINDINGS_EXPORTED"&&bindings.reports[0].report.missing_originals.length===0&&bindings.reports[0].report.export_errors.length===0,"Original binding export completed");
const lines=I.original_log.body.split("\n");function marker(name){const hits=lines.filter(x=>x.includes(" "+name+" "));req(hits.length===1,"One original "+name+" marker");const raw=hits[0].slice(hits[0].indexOf(" "+name+" ")+name.length+2).replace(/\r$/,"");return{raw,record:U.rawIdentity(U.utf8Encode(raw)),value:JSON.parse(raw)};}
const source=marker("A0_CORE14_RETRY_SIX_SOURCE"),custody=marker("A0_CORE14_RETRY_SIX_CUSTODY"),compact=marker("A0_CORE14_COMPACT");
req(source.value.status==="EXACT_SOURCE_GATE_PASSED"&&source.value.source_commit===e.source_commit&&source.value.selected_files===13&&source.value.provider_requests===0,"Actual source gate before intake");
req(source.value.new_modules===1&&source.value.full_endpoints===2&&source.value.explicit_arguments===14,"Actual selected one-module full14 scope");
const c=custody.value;req(c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.files===680&&c.custody_errors===0&&c.unverified_files===0&&c.fallback_upload_paths.length===0,"Complete680-file host custody");
req(c.whole_future_six_verified===true&&c.retained_compact320_verified===true,"Whole selected current parent and retained compact authenticated by host");
req(c.request_counts.current_job_metadata_requests===1&&c.request_counts.parent_archive_endpoint_requests===1&&c.request_counts.parent_storage_transfers===1,"Exactly one observed current parent intake");
req(c.native_acceptance===false,"Host custody marker does not itself claim native admission");
const artifacts=I.artifacts_metadata.artifacts;req(artifacts.length===2&&artifacts.every(x=>!x.expired&&x.workflow_run.id===e.run_id&&x.workflow_run.head_sha===e.source_commit),"Two genuine current unexpired artifacts");
const primary=artifacts.find(x=>x.id===17962717767),companion=artifacts.find(x=>x.id===17962474776);
req(primary&&primary.size_in_bytes===2074923245&&primary.digest==="sha256:817cdb7226c0ff1637649551b0e3fe92ffd1a0d06b90274435b67e5b514b88f4","Actual primary metadata");
req(companion&&companion.size_in_bytes===749499018&&companion.digest==="sha256:d8411dc792affa3e59a14575aa01c49491cd419e97a4665da445b95810791fe9","Actual companion metadata");
for(const ar of[primary,companion])req(I.original_log.body.includes(ar.digest.slice(7))&&I.original_log.body.includes("Artifact ID is "+ar.id),"Metadata joined to original upload receipt "+ar.id);
const q=compact.value;req(q.status==="COMPANION_SELECTION_COMPLETE"&&q.original_host_status==="A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED"&&q.primary_artifact_id===primary.id&&"sha256:"+q.primary_archive_sha256===primary.digest,"Actual companion bound to genuine primary");
req(q.selected_existing_files===464&&q.regular_files_including_manifest===465&&q.selected_existing_bytes===749066536&&q.total_bytes_including_manifest===749320266,"Complete bounded companion selection");
req(q.provider_requests===0&&q.native_processes===0&&q.native_acceptance===false,"Selector has no native or provider action");
req(I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false,"Current output ZIP bodies remain unrequested");
req(I.original_log_acquisition_requests===1,"Exactly one completed current original LOG request");
return{schema:"p196-root179-a0-actual346-host-boundary-review-v1",status:"PASS_GENUINE_CURRENT_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING",execution:e,checks,check_count:checks.length,original_log:I.original_log.record,terminal_jobs:I.terminal_jobs.record,activation:I.activation.record,host_source:I.host_source.record,host_spec:I.host_spec.record,root_source_review:I.root_source_review.record,fresh_clearance:I.fresh_clearance.record,native_decoder:I.native_decoder.record,binding_decoder:I.binding_decoder.record,current_original_bindings:bindings.files.map(x=>({member:x.member,record:x.record})),original_markers:{source,custody,compact},artifacts_metadata:I.artifacts_metadata,object_payload:"ARTIFACT_ONLY_NOT_ACQUIRED",output_manifest_body:"ARTIFACT_ONLY",primary_binding_body:"ARTIFACT_ONLY",binding_export_report_raw_body:"NOT_EXPORTED_REPORT_METADATA_ONLY_NO_RESERIALIZED_RAW_HASH_CLAIM",output_zip_body_requests:0,original_job_log_requests:1,native_admission:false,p196:"UNRESOLVED"};}