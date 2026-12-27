function verifyFull34RecoveryActualHostBoundary(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error("Full34 recovery host: "+m);checks.push(m);};
const RECOVERY_PRODUCER_BINDING = null;
req(RECOVERY_PRODUCER_BINDING!==null,"Recovery producer source/marker/custody interface is not yet bound; this draft is not an actual-input validator");
const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
function norm(r){
 req(r&&typeof r==="object","Complete byte record");
 const sizes=["bytes","size"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>r[k]);
 const hashes=["computed_git_blob","git_blob"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>r[k]);
 req(sizes.length>0&&sizes.every(x=>Number.isSafeInteger(x)&&x>=0&&x===sizes[0])&&hashes.length>0&&hashes.every(x=>/^[0-9a-f]{40}$/.test(x)&&x===hashes[0])&&/^[0-9a-f]{64}$/.test(r.sha256),"Unambiguous full byte identity");
 return{bytes:sizes[0],computed_git_blob:hashes[0],sha256:r.sha256};
}
function text(p,label){
 req(p&&typeof p.body==="string",label+" complete text");
 const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);
 checks.push(label+" exact whole bytes");return U.parseLosslessJSON(p.body).value;
}
function code(p,pin,label){
 req(p&&typeof p.body==="string",label+" complete source");
 const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);
 req(id.computed_git_blob===pin,label+" exact selected identity");return p.body;
}
const jobs=text(I.terminal_jobs,"terminal jobs"),activation=text(I.activation,"current activation");
const spec=text(I.host_spec,"selected host spec"),scope=text(I.component_scope,"literal full34 scope");
const aliasRows=[];
for(const [field,recordKey,leaf]of [
 ["root_review_file","root_admission_record","root.original.json"],
 ["peer_review_file","independent_review_record","peer.original.json"]
]){
 const path=spec.accepted_next18_input[field];
 req(typeof path==="string"&&path===RECOVERY_PRODUCER_BINDING.directory+"/accepted349/"+leaf,"Exact recovery authority path "+field);
 const rows=spec.source_files.filter(row=>row.path===path);
 req(rows.length===1,"Authority alias has exactly one authenticated fixed source record "+field);
 U.assertIdentity(norm(rows[0]),norm(spec.accepted_next18[recordKey]),"Authority alias preserves admitted349 full bytes "+field);
 aliasRows.push({field,path,record:norm(rows[0])});
}
const template=text(I.component_binding_template,"literal native binding template");
const parentCustody=text(I.parent_custody_review,"original362 custody review");
text(I.root_source_review,"Root current source review");text(I.fresh_clearance,"fresh sole-carrier clearance");
code(I.host_source,"e6ba04880bc55518bbc2355fae5b8d9a1977a492","host");
code(I.host_workflow,"9235667cdf321f797558b417beb310f14a71c6b2","workflow");
code(I.host_selector,"bcea0fbdf3240ea9eec8af1d7d44ac4aaf63e9dc","companion selector");
req(norm(I.host_spec.record).computed_git_blob==="d5ba308d58939c82181c8f953b77e2a52179533f"&&spec.schema==="p196-a0-full34-post-audit-host-spec-v1","Exact final host specification");
req(norm(I.component_scope.record).computed_git_blob==="59c84b3332703973dd03c252a837763a04d724b5"&&norm(I.component_binding_template.record).computed_git_blob==="b6f83064ce2be3a83d30e62a45926e4b3bd17ad2","Literal reviewed full34 component inputs");
req(norm(I.parent_custody_review.record).computed_git_blob==="cd82882fe84ecf36401b145d5f67c4a74f135808"&&parentCustody.status==="PASS_GENUINE_CURRENT_OLDEST_AUDIT_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING"&&parentCustody.native_admission===false,"362 supplies genuine custody only");
U.assertIdentity(norm(I.parent_custody_review.record),norm(spec.parent.root_custody_review_record),"bound362 custody");
same(spec.component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:34,native_stages:6},"Exact two full17 consumers and six stages");
same(spec.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Native cumulative1200 caps");
req(spec.component.native_prior_debits.wall_seconds===0&&spec.component.native_prior_debits.cpu_seconds===0&&spec.native_limits.overall_wall_seconds===1800&&spec.native_limits.overall_cpu_seconds===1800,"Zero current full34 prior debit and retained nominal limits");
req(spec.counts.base_objects===25&&spec.counts.base_context_files===60&&spec.counts.parent_objects===27&&spec.counts.parent_context_files===66&&spec.counts.initial_context_files===70&&spec.counts.final_objects===29&&spec.counts.final_context_files===72,"Exact25/60 then27/66 then27/70 then29/72");
req(spec.counts.accepted_dependency_compiles===0&&spec.counts.accepted_dependency_replays===0&&spec.counts.accepted_dependency_audits===0&&spec.counts.audit_objects_installed===0&&spec.counts.remaining3_objects_installed===0&&spec.counts.retained352_objects_installed===0,"No accepted dependency reruns or custody-only objects installed");
req(spec.output_raw_contract.success_native_files===49&&spec.output_raw_contract.separate_original_host_binding_files===2,"Native49 and separate2 contract");
req(spec.parent.artifact.id===17971991313&&spec.parent.artifact.bytes===6125726744&&spec.parent.artifact.sha256==="1869f872aa8d415f77778a978007b48d21681c679eb10db2a64eab18864df1d2"&&spec.parent.regular_files===413&&spec.parent.primary_payload_files===412,"Observed sole362 parent inventory");
req(spec.parent.root_native_admission===null&&spec.parent.independent_native_review===null&&spec.parent.role==="CUSTODY_ONLY_NO_AUDIT_OR_REMAINING3_NATIVE_CREDIT","No362 native admission transfer");
req(spec.accepted_next18.status==="ROOT_AND_INDEPENDENT_ADMITTED_A0_NEXT18"&&norm(spec.accepted_next18.root_admission_record).computed_git_blob==="3d16ce659a013504553e4b594dd2531a136f3ecd"&&norm(spec.accepted_next18.independent_review_record).computed_git_blob==="af055d51611849b9d1dc484f0ca585973eaf4b85","Exact admitted349 mathematical parent");
req(spec.derived_archive.extract_once===true&&spec.derived_archive.whole352_materializations===0&&spec.derived_archive.whole356_materializations===0&&spec.derived_archive.retire_only_after_complete_byte_authentication_and_component_close===true,"One protected temporary349 with virtual356/352");
req(spec.limits.parent_max_archive_bytes===12884901888&&spec.limits.collection_total_bytes===17179869184&&spec.native_limits.virtual_memory_bytes===8589934592,"Explicit finite12GiB parent16GiB custody8GiB native bounds");

req(I.original_log&&typeof I.original_log.body==="string","Complete genuine LOG body");
const logId=U.rawIdentity(U.utf8Encode(I.original_log.body,33554432));U.assertIdentity(logId,norm(I.original_log.record),"original LOG");checks.push("Exact whole original LOG");
const e=I.execution;
req(e&&e.attempt===1&&Number.isSafeInteger(e.run_id)&&e.run_id>0&&Number.isSafeInteger(e.job_id)&&e.job_id>0&&/^[0-9a-f]{40}$/.test(e.source_commit)&&/^[0-9a-f]{40}$/.test(e.base_commit),"Observed current execution tuple");
req(typeof I.runner_temp==="string"&&/^\/[^\\\0\r\n]+$/.test(I.runner_temp)&&!I.runner_temp.endsWith("/")&&!I.runner_temp.split("/").some(p=>p==="."||p===".."),"Exact safe current runner root");
const job=jobs.jobs.find(x=>x.id===e.job_id);
req(jobs.total_count===1&&jobs.jobs.length===1&&!!job,"Sole actual terminal job");
req(job.status==="completed"&&["success","failure"].includes(job.conclusion)&&e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE"),"Genuine terminal outcome");
req(job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch,"Current source run attempt branch");
req(job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Current workflow and displayed job");
for(const n of [2,3,5,6])req(job.steps.some(x=>x.number===n&&x.status==="completed"&&x.conclusion==="success"),"Required source and primary custody step"+n);
if(e.terminal_outcome==="SUCCESS")req(job.steps.some(x=>x.number===4&&x.status==="completed"&&x.conclusion==="success"),"Successful native host step");
req(activation.schema==="p196-a0-full34-post-audit-activation-v1"&&activation.state==="ROOT_BOUND_ONE_AUDIT_PRIMARY_FOR_FULL34"&&activation.base_commit===e.base_commit,"Exact active state and clean base");
same({workflow_name:activation.workflow_name,job_name:activation.job_name,job_key:activation.job_key},{workflow_name:spec.workflow.name,job_name:spec.workflow.job_name,job_key:spec.workflow.job_key},"Activation workflow identity");
req(activation.controller_git_blob===norm(I.host_source.record).computed_git_blob&&activation.spec_git_blob===norm(I.host_spec.record).computed_git_blob&&activation.workflow_git_blob===norm(I.host_workflow.record).computed_git_blob&&activation.selector_git_blob===norm(I.host_selector.record).computed_git_blob,"Exact four activated source pins");
req(activation.root_host_review===norm(I.root_source_review.record).computed_git_blob&&activation.fresh_carrier_clearance===norm(I.fresh_clearance.record).computed_git_blob&&activation.parent_artifact_id===17971991313,"Current source review and sole parent clearance");
req(Array.isArray(I.activation_delta)&&I.activation_delta.length===2&&I.activation_delta.some(x=>x.path===spec.workflow.active_path&&x.before===null&&x.after.sha===activation.workflow_git_blob)&&I.activation_delta.some(x=>x.path===spec.workflow.activation_path&&x.before.sha==="825afc94431b326644f0a36d407abdc0ad527e24"&&x.after.sha===norm(I.activation.record).computed_git_blob),"Exact two-path activation");
const native=text(I.native_decoder,"saved native decoder result"),bindings=text(I.binding_decoder,"saved binding decoder result");
U.assertIdentity(norm(native.original_log),norm(I.original_log.record),"native same LOG");U.assertIdentity(norm(bindings.original_log),norm(I.original_log.record),"bindings same LOG");
checks.push("Both saved decoder results refer to the exact whole original LOG");
const expectedNativeMembers=["full34-parent27-validation.json","stages/compiler-before-native/started.json","stages/compiler-before-native/process-result.json","stages/compiler-before-native/stdout.bin","stages/compiler-before-native/stderr.bin","compiler-before-native.json","stages/01-compile/started.json","stages/01-compile/process-result.json","stages/01-compile/stdout.bin","stages/01-compile/stderr.bin","stage-inputs/01-compile.json","stage-results/01-compile.json","stages/02-replay/started.json","stages/02-replay/process-result.json","stages/02-replay/stdout.bin","stages/02-replay/stderr.bin","stage-inputs/02-replay.json","stage-results/02-replay.json","stages/03-audit/started.json","stages/03-audit/process-result.json","stages/03-audit/stdout.bin","stages/03-audit/stderr.bin","stage-inputs/03-audit.json","stage-results/03-audit.json","stages/04-compile/started.json","stages/04-compile/process-result.json","stages/04-compile/stdout.bin","stages/04-compile/stderr.bin","stage-inputs/04-compile.json","stage-results/04-compile.json","stages/05-replay/started.json","stages/05-replay/process-result.json","stages/05-replay/stdout.bin","stages/05-replay/stderr.bin","stage-inputs/05-replay.json","stage-results/05-replay.json","stages/06-audit/started.json","stages/06-audit/process-result.json","stages/06-audit/stdout.bin","stages/06-audit/stderr.bin","stage-inputs/06-audit.json","stage-results/06-audit.json","stages/compiler-after-native/started.json","stages/compiler-after-native/process-result.json","stages/compiler-after-native/stdout.bin","stages/compiler-after-native/stderr.bin","compiler-after-native.json","full34-acceptance.json","attempt-result.json"];
req(native.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&Array.isArray(native.files)&&native.files.length>0&&native.files.length<=49&&(e.terminal_outcome!=="SUCCESS"||native.files.length===49),"Bounded genuine native49 stream");
req(native.errors.length===0&&native.missing_members.length===0&&native.incomplete_transfers.length===0&&native.raw_bytes===native.files.reduce((s,f)=>s+norm(f.record).bytes,0)&&Number.isSafeInteger(native.chunk_records)&&native.chunk_records>0,"No missing/incomplete native originals and exact total");
const nativeNames=native.files.map(f=>f.member);
req(new Set(nativeNames).size===nativeNames.length&&nativeNames.every(n=>expectedNativeMembers.includes(n)),"Only exact prospective native49 member names");
if(e.terminal_outcome==="SUCCESS")same(nativeNames.slice().sort(),expectedNativeMembers.slice().sort(),"Exact full-success49 member set");
const names=["receipts/current-component-binding.json","receipts/materialized-component-binding.json"];
req(bindings.status==="BOTH_ORIGINAL_BINDINGS_COMPLETE"&&bindings.files.length===2&&bindings.incomplete.length===0&&bindings.native31_files_added===0,"Two separate originals; legacy decoder zero-added field");
same(bindings.files.map(f=>f.member).sort(),names.slice().sort(),"Exact two binding names");
const values={};
for(const name of names){
 const f=bindings.files.find(x=>x.member===name);values[name]=text({body:f.body,record:f.record},"binding "+name);
 const b=values[name];
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(b[k],e[k],"Current binding execution "+name+" "+k);
 req(b.workflow_name===spec.workflow.name&&b.job_name===spec.workflow.job_key&&b.root_input_review===activation.root_host_review,"Current binding workflow/review "+name);
 req(b.schema==="p196-a0-full34-run-binding-v1"&&b.state==="ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34"&&b.supplier_mode==="RESTORE_ACCEPTED27_BUILD_FULL34"&&b.provider_requests_by_component===0,"Exact active full34 component binding "+name);
 U.assertIdentity(norm(b.controller_record),norm(spec.component.controller),"native controller "+name);
 U.assertIdentity(norm(b.scope_record),norm(spec.component.spec),"native scope "+name);
 same(b.parent,scope.admitted_parent,"Original base25 parent "+name);
 same(b.accepted_next18,spec.accepted_next18,"Literal admitted349 authority "+name);
 same(b.compact_parent,scope.accepted_next18_requirement.bound_compact_parent,"Local-only compact320 authority "+name);
}
const root=values[names[0]],bound=values[names[1]];
same(Object.keys(root).sort(),Object.keys(template).sort(),"Root binding exact template fields");
same(Object.keys(bound).sort(),Object.keys(root).sort(),"Materialized binding exact Root fields");
const currentFields=["state","source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","input_root","runtime_root","whole_current_carrier_custody","whole_compact_carrier_custody","accepted_next18_root","whole_next18_carrier_custody"];
for(const k of Object.keys(template))if(!currentFields.includes(k))same(root[k],template[k],"Literal unchanged native template field "+k);
for(const k of ["input_root","runtime_root","whole_current_carrier_custody"])req(root[k]===null,"Root binding retains pre-materialization NULL "+k);
req(root.whole_compact_carrier_custody===I.runner_temp+"/"+spec.paths.output_directory+"/"+spec.paths.compact_archive&&root.accepted_next18_root===I.runner_temp+"/"+spec.paths.accepted_next18_input_directory&&root.whole_next18_carrier_custody===I.runner_temp+"/"+spec.paths.output_directory+"/"+spec.paths.derived_next18_archive,"Exact compact and single temporary349 physical roots");
for(const k of Object.keys(root))if(!["input_root","runtime_root","whole_current_carrier_custody"].includes(k))same(bound[k],root[k],"Only three materialization substitutions "+k);
req(bound.input_root===I.runner_temp+"/"+scope.paths.input_directory&&bound.runtime_root===I.runner_temp+"/"+scope.paths.runtime_directory&&bound.whole_current_carrier_custody===root.whole_compact_carrier_custody,"Exact three effective path substitutions");
req(bindings.reports.length===1,"One original export report");
const report=bindings.reports[0].report;
req(report.schema==="p196-full34-host-original-component-bindings-export-v1"&&report.status==="ALL_TWO_ORIGINAL_BINDINGS_EXPORTED"&&report.source_commit===e.source_commit&&report.run_id===String(e.run_id)&&report.attempt===String(e.attempt),"Full34 binding export actual identity");
same(report.caps,spec.host_binding_export,"Exact bounded binding-export contract");
req(report.native_raw_members_added===0&&report.original_bytes_rewritten===0&&report.missing_originals_synthesized===0&&report.provider_requests===0&&report.native_processes===0&&report.native_acceptance_claimed===false,"No synthetic binding/native/provider action");
req(report.missing_originals.length===0&&report.export_errors.length===0,"Complete original-binding export");
same(Object.keys(report.files).sort(),names.slice().sort(),"Report exact two originals");
for(const name of names)U.assertIdentity(norm(report.files[name]),norm(bindings.files.find(f=>f.member===name).record),"report member "+name);
req(report.raw_original_bytes_read===bindings.files.reduce((s,f)=>s+norm(f.record).bytes,0)&&report.raw_original_bytes_read<=2097152&&report.raw_frame_console_bytes<=4194304,"Bounded complete raw binding bytes");

const lines=I.original_log.body.split(/\r?\n/);
function marker(name,required=true){
 const prefix=name+" ";
 const matches=lines.map(line=>line.replace(/^\uFEFF/,"").replace(/^\d{4}-\d{2}-\d{2}T\S+\s/,"")).filter(line=>line.startsWith(prefix));
 req(matches.length===(required?1:Math.min(matches.length,1)),"At most one exact "+name+" marker");
 if(!matches.length)return null;
 const raw=matches[0].slice(prefix.length);return{raw,record:U.rawIdentity(U.utf8Encode(raw,33554432)),value:U.parseLosslessJSON(raw).value};
}
const source=marker("FULL34_AUDIT_SOURCE"),custody=marker("FULL34_AUDIT_CUSTODY"),compact=marker("FULL34_AUDIT_COMPACT",false);
req(source.value.status==="EXACT_SOURCE_GATE_PASSED"&&source.value.source_commit===e.source_commit&&source.value.selected_files===26&&source.value.provider_requests===0,"Exact26-source gate before intake");
req(source.value.new_modules===2&&source.value.full_endpoints===2&&source.value.explicit_arguments===34,"Actual two full17 source scope");
const c=custody.value;
req(c.status==="COMPLETE_OUTPUT_INVENTORY"&&Number.isSafeInteger(c.files)&&c.files>66&&c.files<=spec.limits.collection_file_limit&&c.custody_errors===0&&c.unverified_files===0&&c.fallback_upload_paths.length===0,"Complete bounded current primary inventory");
norm(c.binding_record);
req(c.whole_audit_verified===true&&c.retained_compact320_verified===true&&c.native_acceptance===false,"Whole selected362 and retained compact320 custody without native admission");
same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one current parent intake");
const artifactOriginal=text(I.artifacts_metadata_original,"genuine current artifacts metadata");
same(artifactOriginal,I.artifacts_metadata,"Complete artifacts metadata wrapper");
const arts=I.artifacts_metadata.artifacts;
req(Number.isSafeInteger(I.artifacts_metadata.total_count)&&I.artifacts_metadata.total_count===arts.length&&arts.length>=1&&arts.length<=2&&new Set(arts.map(x=>x.id)).size===arts.length,"Only primary plus optional companion");
for(const art of arts)req(!art.expired&&Number.isSafeInteger(art.id)&&art.id>0&&Number.isSafeInteger(art.size_in_bytes)&&art.size_in_bytes>0&&/^sha256:[0-9a-f]{64}$/.test(art.digest)&&art.workflow_run.id===e.run_id&&art.workflow_run.head_sha===e.source_commit,"Observed exact current artifact "+art.name);
const primaryName="a0-full34-post-audit-"+e.run_id+"-"+e.attempt,companionName="a0-full34-audit-compact-"+e.run_id+"-"+e.attempt;
req(arts.every(x=>x.name===primaryName||x.name===companionName)&&arts.filter(x=>x.name===primaryName).length===1&&arts.filter(x=>x.name===companionName).length<=1,"Exact unique primary/companion names");
const primary=arts.find(x=>x.name===primaryName),companion=arts.find(x=>x.name===companionName)||null;
function uploaded(art){req(I.original_log.body.includes("Artifact ID is "+art.id)&&I.original_log.body.includes(art.digest.slice(7)),"Original upload receipt joins "+art.name);}
uploaded(primary);
let optional={status:"NO_SELECTED_COMPANION_OR_UPLOAD_OBSERVED",artifact:null,manifest_record:null,manifest_body_held:false,manifest_body_in_primary:false,does_not_change_native_acceptance:true};
if(compact){
 const o=compact.value;
 req(o.provider_requests===0&&o.native_processes===0,"Optional selection has no provider/native action");
 if(o.status==="SELECTED_COMPLETE_COMPANION"){
  req(job.steps.some(x=>x.number===7&&x.status==="completed"&&x.conclusion==="success"),"Actual selector completed after primary");
  req(o.primary_artifact_id===primary.id&&o.native_acceptance===false&&o.manifest_member==="p196-a0-full34-post-audit-companion/selection.json","Selected companion exact primary and manifest identity");
  const mr=norm(o.manifest_record);
  req(mr.bytes>0&&mr.bytes<=8388608&&Number.isSafeInteger(o.selected_existing_files)&&o.selected_existing_files>0&&o.complete_artifact_regular_files===o.selected_existing_files+1&&o.complete_artifact_regular_files<=2048&&Number.isSafeInteger(o.selected_existing_bytes)&&o.selected_existing_bytes>0&&o.complete_uncompressed_bytes===o.selected_existing_bytes+mr.bytes&&o.complete_uncompressed_bytes<=1610612736,"Complete finite companion selection, no truncation");
  req(o.original_outcome&&["A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED","FAILED_NO_FULL34_ACCEPTANCE"].includes(o.original_outcome.host_status),"Honest selected-companion native outcome");
  if(e.terminal_outcome==="SUCCESS")req(o.original_outcome.host_status==="A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED"&&o.original_outcome.failure===null&&o.original_outcome.native_failure===null,"Successful job selected original full34 outcome");
  optional={...optional,status:companion?"SELECTED_AND_UPLOADED_COMPLETE_COMPANION":"SELECTED_BUT_NO_COMPANION_ARTIFACT",artifact:companion,manifest_record:mr,manifest_body_held:false,manifest_body_in_primary:false,selection:compact};
  if(companion){req(job.steps.some(x=>x.number===8&&x.status==="completed"&&x.conclusion==="success"),"Genuine optional upload completion");uploaded(companion);}
 }else{
  req(o.status==="OMITTED_NO_PARTIAL_COMPANION_SELECTION"&&o.primary_retained===true&&o.native_acceptance_changed===false&&o.failure&&companion===null,"Entire companion omitted, primary/native result retained");
  optional={...optional,status:"OMITTED_NO_PARTIAL_COMPANION_SELECTION",selection:compact};
 }
}else req(companion===null,"No companion artifact without its genuine complete selection marker");
req(I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false,"Current output ZIP bodies remain unrequested");
req(I.original_log_acquisition_requests===1,"Exactly one completed original LOG acquisition");
return{
 schema:"p196-a0-full34-post-audit-actual-host-boundary-review-v1",
 status:"PASS_GENUINE_FULL34_POST_AUDIT_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING",
 execution:e,checks,check_count:checks.length,original_log:I.original_log.record,terminal_jobs:I.terminal_jobs.record,
 activation:I.activation.record,host_source:I.host_source.record,host_spec:I.host_spec.record,host_workflow:I.host_workflow.record,host_selector:I.host_selector.record,
 root_source_review:I.root_source_review.record,fresh_clearance:I.fresh_clearance.record,parent_custody_review:I.parent_custody_review.record,
 mathematical_parent:spec.accepted_next18,custody_only_parent:spec.parent.artifact,
 native_decoder:I.native_decoder.record,binding_decoder:I.binding_decoder.record,
 current_original_bindings:bindings.files.map(x=>({member:x.member,record:x.record})),
 original_markers:{source,custody,companion:compact},artifacts_metadata:I.artifacts_metadata,primary_artifact:primary,optional_companion_upload:optional,
 native_scope:spec.component.unchanged_scope,success_native_file_count:49,separate_original_bindings:2,
 primary_binding_body:"ARTIFACT_ONLY",object_payload:"ARTIFACT_ONLY_NOT_ACQUIRED",
 output_manifest_body:optional.manifest_record?"ARTIFACT_ONLY_IF_OPTIONAL_UPLOAD_SUCCEEDED":"NO_SELECTED_MANIFEST_OBSERVED",
 binding_export_report_raw_body:"NOT_EXPORTED_REPORT_METADATA_ONLY_NO_RESERIALIZED_RAW_HASH_CLAIM",
 output_zip_body_requests:0,original_job_log_requests:1,native_admission:false,p196:"UNRESOLVED"
};}
