function verifyCriticalAncestry3Recovery382ActualHostBoundary(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error("Critical ancestry3 recovery382 host: "+m);checks.push(m);};
req(I&&I.schema==="p196-critical-ancestry3-recovery382-actual-host-input-v1","Exact recovery382 actual host input schema");
const FIXED={"host_source":{"bytes":134872,"computed_git_blob":"668acaa30f51b7e12c020fe462eb2c4083573fca","sha256":"f7861bd75705d82b28af8f4af5d0ce565d76cd6ef2d67e723eab022e6577c5da"},"host_spec":{"bytes":72093,"computed_git_blob":"5870895794fe8d7ee87c2cf4cfafd06f0b2844c4","sha256":"f1b85494b7453ac4eb81af25a0bdcf642a1ab8f1bfd4d3460b5362209f319bfa"},"host_workflow":{"bytes":3203,"computed_git_blob":"6eaf96aafd7e39947a6d10298bd6e2209ec10613","sha256":"9d55ae5dc92b93c2a6b35bf042634e427fa2484803233e241a91861dd36995a7"},"inactive_activation":{"bytes":811,"computed_git_blob":"9a9dcafa6cbb39c4821767f15fbeacf9ff99fbf9","sha256":"bde5dc56f214d55ac44318b339369d950a30056d67010b2e150bff59b899af38"},"component_source":{"bytes":37066,"computed_git_blob":"23171a2b62bc9615f18fd5247d7c6cab1a32bf49","sha256":"9c520a6f6aa218650b4f5acfc480815719d6eacc6f5e043b3ea8aa0fe978bac6"},"component_scope":{"bytes":47201,"computed_git_blob":"2954c40d8094ef00e4cf3baa2aaef87c3f2f3039","sha256":"e3eb558543f2082ce6b94cdecbd8010644afd4153f647c69704d76abc43c0ed3"},"component_binding_template":{"bytes":1273,"computed_git_blob":"0def1b6c561bbd86a81fb493fc534d6f5deb6f38","sha256":"4ad45701a182fd4594ff1bc4191966c67c7cc0011de71960db49958e7d4c9920"},"foundation_authority":{"bytes":5695,"computed_git_blob":"13e2d761d4eebec5942198e0fe67983e635ff06e","sha256":"f2653762a2bab5d732ec563d890332bce9e9b42e0eb9ffca5942e5a33e8b7da3"},"prior_failure_authority":{"bytes":23273,"computed_git_blob":"b901a450ee3c69af6663bf69816abe8f1a882f0f","sha256":"4650ba540e41f8eb5faaa73654bf6b1e59a5d10aecfe28c3dda259a0621f4610"},"prior_failure_root":{"bytes":22768,"computed_git_blob":"c662b3cccf87f877080ff78a0b4c9fcaa10ee962","sha256":"fc484d7698b0c70c11aeb8d0dcf4cf355d2d07eaef890c4324ae69d9457cfeab"},"prior_failure_peer":{"bytes":13573,"computed_git_blob":"4a6b1c8829efc53f38fe5251bb3c200544932b1b","sha256":"abf89ee3a390fb7628c1eee4684a36680484d2095cd664237f1879952bd0b627"},"runtime_companion_authority":{"bytes":10477,"computed_git_blob":"88233106440bb30bff9fa38678509b641c10c665","sha256":"2ab1b34d54f1e4a2a0d879b67bec8eebbdb016dc94e15e4e91886a9ec91bcfbe"},"current_recovery_authority":{"bytes":43141,"computed_git_blob":"1f36b0b7f3e91886736463ee4543e095d1b9e8ef","sha256":"4fb297a6aac07dae25f585405119bc756c68ff6ff01b8201ec246c4eb452df83"}};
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

function authored(p,label){
 req(p&&typeof p.body==="string",label+" complete authored text");
 const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);
 const value=JSON.parse(p.body);req(value&&typeof value==="object"&&!Array.isArray(value),label+" retained authored object");return value;
}
function replaceOnce(body,oldValue,newValue,label){
 const at=body.indexOf(oldValue);req(at>=0&&body.indexOf(oldValue,at+oldValue.length)<0,label+" exact single source span");
 return body.slice(0,at)+newValue+body.slice(at+oldValue.length);
}

/* RECOVERY382_EXACT_AUTHORITY */
const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k);
const safeInt=(x,min=0)=>Number.isSafeInteger(x)&&x>=min;
const hex40=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
const safeAbs=x=>typeof x==="string"&&/^\/[^\\\0\r\n]+$/.test(x)&&!x.endsWith("/")&&!x.split("/").some(p=>p==="."||p==="..");
const nativePin=r=>{const p=norm(r);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob};};
const empty=x=>Array.isArray(x)&&x.length===0;
req(I.fixed&&Object.keys(I.fixed).sort().join("\n")===Object.keys(FIXED).sort().join("\n"),"Exact complete fixed recovery source roles");
for(const [role,pin]of Object.entries(FIXED)){
 code(I.fixed[role],pin.computed_git_blob,"Fixed recovery source "+role);
 U.assertIdentity(norm(I.fixed[role].record),pin,"Complete selected recovery source "+role);
}
for(const role of ["host_source","host_spec","host_workflow","inactive_activation","runtime_companion_authority"]){
 code(I[role],FIXED[role].computed_git_blob,"Exact actual selected role "+role);
 U.assertIdentity(norm(I[role].record),FIXED[role],"Actual source matches frozen role "+role);
 req(I[role].body===I.fixed[role].body,"Actual source body equals complete fixed role "+role);
}
const spec=text(I.host_spec,"Exact reviewed recovery382 specification");
const scope=text(I.fixed.component_scope,"Exact repaired ancestry3 native scope");
const nativeTemplate=text(I.fixed.component_binding_template,"Exact inactive repaired native binding");
const foundationAuthority=authored(I.fixed.foundation_authority,"Historical accepted Foundation authority");
const inactive=text(I.inactive_activation,"Exact clean-base inactive recovery activation");
const p=spec.parent,producer=spec.producer,rp=spec.retained_companion;
req(spec.schema==="p196-critical-ancestry3-recovery382-host-spec-v1"&&spec.state==="ROOT_BOUND_FAILED382_PRIMARY_FOR_ANCESTRY3_RETRY","Exact recovery382 host specification");
req(spec.repository==="taco-jpg/p196-algorithm"&&spec.branch==="research/serotine90-zero-gap-predecessor-20261224","Exact isolated repository and branch");
req(spec.source_files.length===24&&spec.source_preflight_count===27,"Exact24 supplied plus three host source roles");
req(Object.values(spec.future).every(v=>v===null),"Current execution is external to fixed source");
req(inactive.schema==="p196-critical-ancestry3-recovery382-activation-v1"&&inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.base_commit===null&&inactive.root_host_review===null&&inactive.fresh_carrier_clearance===null,"Exact inactive future activation");
req(inactive.workflow_git_blob===FIXED.host_workflow.computed_git_blob&&inactive.spec_git_blob===FIXED.host_spec.computed_git_blob&&inactive.controller_git_blob===FIXED.host_source.computed_git_blob&&inactive.parent_artifact_id===17985147567,"Inactive source and parent pins");
for(const [role,k]of [["component_source","controller"],["component_scope","scope"],["component_binding_template","inactive_binding"]])U.assertIdentity(FIXED[role],norm(spec.component[k]),"Exact selected native source "+role);
same(scope.prior_native_costs,{attempts:1,wall_seconds:154,cpu_seconds:141},"Native cumulative prior154/141");
same(spec.native_prior_debits,scope.prior_native_costs,"Host retains same genuine prior debit");
same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged1200 cumulative native caps");
same(spec.native_group_caps,scope.native_group_caps,"Outer and native finite caps agree");
same(spec.native_limits,scope.limits,"Literal native resource limits");
same(spec.runtime,scope.runtime,"Literal approved R95 runtime");
same(spec.foundation.context,scope.foundation_context,"One accepted Foundation source/object pair");
same(spec.foundation.authority_record,scope.foundation_authority.record,"Existing Foundation authority unchanged");
req(scope.counts.fresh_modules===3&&scope.counts.new_full_endpoints===6&&scope.counts.explicit_arguments===27&&scope.counts.native_stages===9,"Unchanged3/6/27/9 mathematical scope");
{
const p=spec.retained378;
req(p.source_commit==="01e4f5675d348f8bebfaace5f9beb3c1348305b2"&&p.base_commit==="a9ebddc965e633fd8a1cb03eb2e14853e5468c0a"&&p.run_id===52125243745&&p.job_id===161179168473&&p.attempt===1&&p.terminal_conclusion==="failure","Genuine failed378 producer");
same(p.artifact,{id:17982840804,bytes:1221232920,sha256:"73d5793430abad5f0c33aefce4548fd73d3fe76e07403bcef63ece7c06009202"},"Sole selected new378 primary");
req(p.artifact_name==="critical-ancestry3-runtime-52125243745-1"&&p.payload_files===106&&p.regular_files===107&&p.archive_prefix==="p196-critical-ancestry3-runtime-companion-evidence/","Exact old378 complete binding scope");
req(p.artifact.bytes<=spec.limits.parent_max_archive_bytes&&spec.limits.retained378_regular_files===107&&p.native_admission===false&&p.fresh_objects_accepted===0&&p.fresh_endpoints_accepted===0,"Failed378 provides custody only");
req(rp.artifact.id===17981385223&&rp.artifact.id!==p.artifact.id&&rp.artifact.bytes===622667940&&rp.regular_files===3,"Closed old companion remains a distinct retained role");
req(spec.current_parent_producer.whole_retained378_member==="original/current378-primary.zip"&&spec.retained378_producer.whole_companion_member==="original/current-runtime-companion.zip","Physical current primary and virtual retained companion paths");
const failureAuthority=authored(I.fixed.prior_failure_authority,"Exact Root failed378 recovery authority");
const failureRoot=authored(I.fixed.prior_failure_root,"Exact final Root failed378 review");
const failurePeer=authored(I.fixed.prior_failure_peer,"Exact independent failed378 review");
req(failureAuthority.schema==="p196-critical-ancestry3-recovery378-root-authority-v1"&&failureAuthority.state==="ROOT_REVIEWED_FAILED_378_CUSTODY_NO_NATIVE_ADMISSION","No source template as genuine failed378 authority");
const failedExecution={source_commit:p.source_commit,base_commit:p.base_commit,run_id:p.run_id,job_id:p.job_id,attempt:1,terminal_outcome:"FAILURE"};
same(failureAuthority.execution,failedExecution,"Root exact failed execution");
same(failureRoot.execution,failedExecution,"Final Root exact failed execution");
same(failurePeer.execution,failedExecution,"Independent exact failed execution");
req(failureRoot.status==="ROOT_AND_INDEPENDENT412_REVIEWED_EXACT_OOM_NO_NEW_ADMISSION"&&failureRoot.fresh_objects===0&&failureRoot.fresh_endpoints===0&&failureRoot.accepted_before===306&&failureRoot.accepted_after===306,"Final Root closes failure with zero credit");
req(failurePeer.status==="INDEPENDENT412_PASS_GENUINE_FIRST_COMPILE_OOM_NO_ADMISSION"&&failurePeer.mathematical_admission===false&&failurePeer.accepted_counter_before===306&&failurePeer.accepted_counter_after===306,"Independent412 closes failure with zero credit");
for(const [role,field]of [["prior_failure_authority","root_recovery_authority_record"],["prior_failure_root","root_failure_review_record"],["prior_failure_peer","independent_failure_review_record"]])U.assertIdentity(FIXED[role],norm(p[field]),"Fixed failure authority joins parent "+role);
U.assertIdentity(norm(failureAuthority.root_failure_review_record),FIXED.prior_failure_root,"Authority retains final Root original");
U.assertIdentity(norm(failureAuthority.independent_failure_review_record),FIXED.prior_failure_peer,"Authority retains independent original");
same(failureAuthority.artifact,{...p.artifact,name:p.artifact_name},"Authority exact future input artifact");
U.assertIdentity(norm(failureAuthority.primary_binding_record),norm(p.primary_binding_record),"Authority complete failed378 binding identity");
same(failureAuthority.producer,spec.retained378_producer.sources,"Exact failed378 producer source roles");
same(failureAuthority.native_original_records,spec.retained378_producer.native_original_records,"All13 native failure originals pinned");
same(failureAuthority.separate_original_records,spec.retained378_producer.separate_original_records,"Both original failed378 separate interfaces pinned");
req(Object.keys(failureAuthority.native_original_records).length===13&&Object.keys(failureAuthority.separate_original_records).length===2,"Exact13+2 failure inventory");
U.assertIdentity(norm(failureAuthority.retained_companion_record),norm(spec.retained378_producer.whole_companion_record),"Closed96dc whole retained companion");
req(failureAuthority.retained_companion_artifact_id===17981385223&&failureAuthority.retained_companion_endpoint_state==="CONSUMED_ONCE_CLOSED","Old companion endpoint remains closed");
req(failureAuthority.current_primary_requests===0&&failureAuthority.current_primary_body_held===false&&failureAuthority.primary_binding_body_held===false&&failureAuthority.host_result_body_held===false,"Historical authority accurately precedes future primary intake");
req(failureAuthority.new_proof_credit===0&&failureAuthority.new_project_object_credit===0&&failureAuthority.accepted_endpoint_count===306,"Custody authority grants no new proof or object credit");
same(failureAuthority.measured_cost_lexemes,{wall_seconds:"153.95206555099998",measured_child_cpu_seconds:"140.23218999999997"},"Exact original measured decimal tokens");
same(failureAuthority.charged_prior_native_costs,scope.prior_native_costs,"Same conservative charged prior");
same(failureAuthority.charged_cost_derivation,{method:"EXACT_POSITIVE_DECIMAL_CEILING",wall_interval:["153","153.95206555099998","154"],cpu_interval:["140","140.23218999999997","141"],charged_integers_are_measurements:false},"Positive ceiling qualification retained");
same(failureAuthority.native_group_caps,scope.native_group_caps,"Same group after failed run");
same(failureAuthority.remaining_native_budget,{wall_seconds:1046,cpu_seconds:1059},"Maximum remaining finite budget");
same(scope.retry_history.execution,failedExecution,"Native history retains exact failed execution");
U.assertIdentity(norm(scope.retry_history.authority_record),FIXED.prior_failure_authority,"Native history binds same failure authority");
U.assertIdentity(norm(scope.retry_history.root_review_record),FIXED.prior_failure_root,"Native history binds same Root");
U.assertIdentity(norm(scope.retry_history.peer_review_record),FIXED.prior_failure_peer,"Native history binds same peer");
same(scope.retry_history.charged_prior_native_costs,scope.prior_native_costs,"Native history exact debit");
req(scope.retry_history.selected_source_native_acceptance===null&&scope.retry_history.old_failed_object_installed===false,"No old failed object or selected repaired proof admission");
const expectedFailureOriginals=["terminal_jobs","artifacts","custody_marker","attempt","failed_process","failed_stage"];
same(Object.keys(failureAuthority.originals).sort(),expectedFailureOriginals.slice().sort(),"All six whole failure observations");
const failureOriginals={};
for(const name of expectedFailureOriginals){const row=failureAuthority.originals[name];req(norm(row.record).bytes<=spec.limits.small_json_bytes,"Bounded failure original "+name);failureOriginals[name]=text(row,"Genuine failure original "+name);}
const fj=failureOriginals.terminal_jobs;
req(fj.total_count===1&&fj.jobs.length===1,"One original failed378 job");
const failjob=fj.jobs[0];
req(failjob.id===p.job_id&&failjob.run_id===p.run_id&&failjob.run_attempt===1&&failjob.head_sha===p.source_commit&&failjob.status==="completed"&&failjob.conclusion==="failure","Actual failed378 terminal identity");
const fa=failureOriginals.artifacts;
req(fa.total_count===1&&fa.artifacts.length===1,"One original378 primary artifact");
const failart=fa.artifacts[0];
req(failart.id===p.artifact.id&&failart.name===p.artifact_name&&failart.size_in_bytes===p.artifact.bytes&&failart.digest==="sha256:"+p.artifact.sha256&&failart.workflow_run.id===p.run_id&&failart.workflow_run.head_sha===p.source_commit&&failart.expired===false,"Original primary byte and source join");
const fc=failureOriginals.custody_marker;
req(fc.status==="COMPLETE_OUTPUT_INVENTORY"&&fc.files===106&&fc.custody_errors===0&&fc.unverified_files===0&&empty(fc.fallback_upload_paths)&&fc.whole_current_companion_verified===true&&fc.exact_runtime_archive_verified===true&&fc.native_acceptance===false,"Genuine complete failure custody report");
U.assertIdentity(norm(fc.binding_record),norm(p.primary_binding_record),"Failure marker exact complete binding");
same(fc.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Failure original actual request counts");
for(const [label,member]of [["attempt","attempt-result.json"],["failed_process","stages/01-compile/process-result.json"],["failed_stage","stage-results/01-compile.json"]])U.assertIdentity(norm(failureAuthority.originals[label].record),norm(failureAuthority.native_original_records[member]),"Exact original failure body "+label);
const fat=failureOriginals.attempt,fpr=failureOriginals.failed_process,fst=failureOriginals.failed_stage;
req(fat.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"&&fat.last_started_stage==="01-compile"&&Object.keys(fat.accepted_fresh_modules).length===0&&Object.keys(fat.present_fresh_objects).length===0&&fat.completed_stage_records.length===1&&fat.completed_stage_records[0].status==="FAILED","Only first native stage failed, no accepted object");
req(fpr.returncode===1&&fpr.timed_out===false&&fst.status==="FAILED"&&fst.process===null&&fst.context_after===null,"Failure original process and stage NULLs preserved");
same(fat.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"Original failed attempt prior0 remains historical");
same(fat.native_group_caps,scope.native_group_caps,"Original1200 group unchanged");
for(const [key,token,low,high]of [["current_wall_seconds","153.95206555099998",153,154],["current_measured_child_cpu_seconds","140.23218999999997",140,141]]){
 const v=fat.native_costs[key];req(v&&v[U.NUMBER_TAG]==="decimal-or-exponent"&&v.source===token,"Lossless original native token "+key);
 const parts=token.split(".");req(parts.length===2&&Number(parts[0])===low&&/[1-9]/.test(parts[1])&&high===low+1,"Exact positive decimal ceiling "+key);
}
}


{
const p=spec.retained_companion;
const runtimeAuthority=authored(I.runtime_companion_authority,"Genuine Root runtime-companion authority");
U.assertIdentity(norm(I.runtime_companion_authority.record),norm(p.root_runtime_authority_record),"Root runtime authority bound before intake");
req(runtimeAuthority.schema==="p196-critical-ancestry3-runtime-companion-root-authority-v1"&&runtimeAuthority.state==="ROOT_ADMITTED_COMPLETE_RUNTIME_CUSTODY_ONLY","Actual Root authority, not the NULL source template");
const producerExecution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion"].map(k=>[k,p[k]]));
same(runtimeAuthority.producer_execution,producerExecution,"Root producer execution joins bound parent");
same(runtimeAuthority.producer_source,Object.fromEntries(["host","spec","workflow","selector"].map(k=>[k,spec.producer[k]])),"Root authority selected producer sources");
same(runtimeAuthority.companion_artifact,{...p.artifact,name:p.artifact_name},"Root exact companion artifact");
same(runtimeAuthority.primary_artifact,p.primary_artifact,"Root distinct original primary");
for(const k of ["manifest_record","primary_binding_record","primary_payload_files"])same(runtimeAuthority[k],p[k],"Root parent field "+k);
req(runtimeAuthority.companion_selected===true&&runtimeAuthority.primary_upload_success===true&&runtimeAuthority.companion_upload_success===true&&runtimeAuthority.project_objects_to_install===1&&runtimeAuthority.native_admission_claimed===false,"Root grants runtime custody and one existing Foundation copy only");
norm(runtimeAuthority.original_log_record);
same(Object.keys(runtimeAuthority.originals).sort(),["artifacts","primary_custody_marker","selector_marker","terminal_jobs"],"Four complete genuine parent observations");
const parentOriginals={};
for(const [name,row]of Object.entries(runtimeAuthority.originals)){
 req(norm(row.record).bytes<=spec.limits.small_json_bytes,"Bounded whole parent observation "+name);
 parentOriginals[name]=text(row,"Original parent observation "+name);
}
const pj=parentOriginals.terminal_jobs;
req(pj.total_count===1&&Array.isArray(pj.jobs)&&pj.jobs.length===1,"Sole original producer job");
const parentJob=pj.jobs[0],producer=spec.producer;
req(parentJob.id===p.job_id&&parentJob.run_id===p.run_id&&parentJob.run_attempt===1&&parentJob.head_sha===p.source_commit&&parentJob.head_branch===spec.branch&&parentJob.status==="completed"&&parentJob.conclusion===p.terminal_conclusion,"Original producer source/run/job/terminal outcome");
req(parentJob.workflow_name===producer.workflow_identity.name&&parentJob.name===producer.workflow_identity.job_name,"Exact producer workflow and displayed job");
for(const title of ["Upload whole primary with exact compact25 and current full93 custody","Select exact runtime companion after complete primary custody","Upload complete runtime-only companion"]){
 const rows=parentJob.steps.filter(r=>r.name===title);req(rows.length===1&&rows[0].status==="completed"&&rows[0].conclusion==="success","Genuine completed parent "+title);
}
const pa=parentOriginals.artifacts;
req(Array.isArray(pa.artifacts)&&pa.total_count===pa.artifacts.length&&pa.total_count>=2&&pa.total_count<=16&&new Set(pa.artifacts.map(a=>a.id)).size===pa.total_count,"Complete bounded original parent artifact metadata");
for(const [kind,prefix]of [["artifact","companion_artifact_name_prefix"],["primary_artifact","primary_artifact_name_prefix"]]){
 const expected=p[kind],rows=pa.artifacts.filter(a=>a.id===expected.id);
 req(rows.length===1,"Unique genuine parent "+kind);
 const a=rows[0];req(a.size_in_bytes===expected.bytes&&a.digest==="sha256:"+expected.sha256&&a.name===producer[prefix]+p.run_id+"-1"&&a.expired===false&&a.workflow_run.id===p.run_id&&a.workflow_run.head_sha===p.source_commit,"Parent byte/digest/source join "+kind);
}
const pc=parentOriginals.primary_custody_marker,ps=parentOriginals.selector_marker;
req(pc.status==="COMPLETE_OUTPUT_INVENTORY"&&pc.files===p.primary_payload_files&&pc.unverified_files===0&&pc.custody_errors===0&&empty(pc.fallback_upload_paths)&&pc.whole_current372_verified===true&&pc.retained_compact320_verified===true,"Complete parent custody marker");
U.assertIdentity(norm(pc.binding_record),norm(p.primary_binding_record),"Parent original complete binding pin");
same(pc.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Parent actual request counters");
req(ps.status==="SELECTED_COMPLETE_RUNTIME_COMPANION"&&ps.primary_artifact_id===p.primary_artifact.id&&ps.complete_artifact_regular_files===3&&ps.provider_requests===0&&ps.native_processes===0&&ps.native_acceptance===false&&ps.primary_retained===true,"Genuine selected three-file companion, no native credit");
U.assertIdentity(norm(ps.manifest_record),norm(p.manifest_record),"Original companion manifest pin");
U.assertIdentity(norm(ps.primary_binding_record),norm(p.primary_binding_record),"Original companion primary-binding pin");
U.assertIdentity(norm(ps.compact_record),norm(producer.compact_record),"Original companion exact compact320 pin");
req(ps.complete_uncompressed_bytes===producer.compact_record.bytes+p.primary_binding_record.bytes+p.manifest_record.bytes&&ps.complete_uncompressed_bytes<=spec.limits.parent_expanded_bytes,"Exact original three-file byte accounting");

}


/* RECOVERY382_CURRENT_AUTHORITY */
const currentAuthority=authored(I.fixed.current_recovery_authority,"Exact Root failed382 custody authority");
req(currentAuthority.schema==="p196-critical-ancestry3-recovery382-root-authority-v1"&&currentAuthority.state==="ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT","Exact separately reviewed failed382 authority");
const failed382Execution={source_commit:p.source_commit,base_commit:p.base_commit,run_id:p.run_id,job_id:p.job_id,attempt:1,terminal_outcome:"FAILURE"};
same(currentAuthority.execution,failed382Execution,"Current primary has exact failed382 producer execution");
req(p.source_commit==="be76349951d439fa5634f42cbaede6ced1f0ae8c"&&p.base_commit==="74b83e3e71bb571da9b9460922ce34e99cff9ccf"&&p.run_id===52132763856&&p.job_id===161203250398&&p.attempt===1&&p.terminal_conclusion==="failure","Literal failed382 producer");
same(p.artifact,{id:17985147567,bytes:1225176904,sha256:"c200f58bee53364567f26693a80199392397671993f1790c490cf248671d3819"},"Only new382 physical primary is authorized");
same(currentAuthority.artifact,{...p.artifact,name:p.artifact_name},"Authority exact new382 primary descriptor");
req(p.payload_files===84&&p.regular_files===85&&spec.limits.parent_regular_files===85&&p.archive_prefix==="p196-critical-ancestry3-recovery378-evidence/"&&p.artifact_name==="critical-ancestry3-recovery378-52132763856-1","Exact failed382 inventory and producer prefix");
req(currentAuthority.payload_files===84&&currentAuthority.regular_files===85&&currentAuthority.archive_prefix===p.archive_prefix,"Authority same complete84 plus binding scope");
U.assertIdentity(norm(currentAuthority.primary_binding_record),norm(p.primary_binding_record),"Current primary complete binding identity");
U.assertIdentity(norm(I.fixed.current_recovery_authority.record),norm(p.root_recovery_authority_record),"Fixed current authority is the exact parent authority");
same(currentAuthority.producer,spec.current_parent_producer.sources,"Exact host/spec/workflow/activation that produced failed382");
same(currentAuthority.retained378_artifact,spec.retained378.artifact,"Whole closed378 retained inside current382");
U.assertIdentity(norm(currentAuthority.retained378_binding_record),norm(spec.retained378.primary_binding_record),"Exact retained378 complete binding");
req(currentAuthority.retained378_member===spec.current_parent_producer.whole_retained378_member&&currentAuthority.retained378_member==="original/current378-primary.zip","Exact virtual whole378 member");
req(spec.paths.archive==="original/current382-primary.zip"&&spec.paths.current_primary_binding==="parent382/artifact-bindings.original.json"&&spec.paths.retained378_primary_binding==="parent378/artifact-bindings.original.json","Physical current and distinct virtual ancestor custody paths");
same(currentAuthority.prior_native_costs,scope.prior_native_costs,"Failed382 leaves genuine prior1/154/141 unchanged");
req(currentAuthority.new_native_attempts===0&&currentAuthority.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER","No new attempt is explicitly source-order deduction, never a measured counter");
req(currentAuthority.current_primary_requests===0&&currentAuthority.archive_body_held===false&&currentAuthority.binding_body_held===false&&currentAuthority.host_result_body_held===false&&currentAuthority.native_admission===false,"Custody-only authority honestly predates this new primary intake");
const currentOriginalNames=["terminal_jobs","artifacts","source_marker","failure_marker","custody_marker","root_failure_review","independent_failure_review"];
same(Object.keys(currentAuthority.originals).sort(),currentOriginalNames.slice().sort(),"Seven complete failed382 observations");
const historicalMarker=(pair,name)=>{
 const body=code(pair,norm(pair.record).computed_git_blob,"Whole original failed382 "+name);
 const rows=body.split(/\r?\n/).filter(x=>x.length>0);
 req(rows.length===1,"One complete original marker line "+name);
 const prefix=name+" ",line=rows[0].replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,"");
 req(line.startsWith(prefix),"Exact timestamped original marker prefix "+name);
 return U.parseLosslessJSON(line.slice(prefix.length)).value;
};
const co=currentAuthority.originals,cj=text(co.terminal_jobs,"Complete failed382 terminal jobs"),ca=text(co.artifacts,"Complete failed382 artifacts");
req(cj.total_count===1&&cj.jobs.length===1,"Sole failed382 original job");
const cjob=cj.jobs[0];
req(cjob.id===p.job_id&&cjob.run_id===p.run_id&&cjob.run_attempt===1&&cjob.head_sha===p.source_commit&&cjob.status==="completed"&&cjob.conclusion==="failure","Actual failed382 job identity");
req(ca.total_count===1&&ca.artifacts.length===1,"Sole failed382 original output");
const cart=ca.artifacts[0];
req(cart.id===p.artifact.id&&cart.size_in_bytes===p.artifact.bytes&&cart.digest==="sha256:"+p.artifact.sha256&&cart.name===p.artifact_name&&cart.workflow_run.id===p.run_id&&cart.workflow_run.head_sha===p.source_commit,"Failed382 original metadata joins current physical input");
const cs=historicalMarker(co.source_marker,"ANCESTRY3_RECOVERY378_SOURCE"),cf=historicalMarker(co.failure_marker,"ANCESTRY3_RECOVERY378_HOST_FAILURE"),cc=historicalMarker(co.custody_marker,"ANCESTRY3_RECOVERY378_CUSTODY");
req(cs.status==="EXACT_SOURCE_GATE_PASSED"&&cs.source_commit===p.source_commit&&cs.selected_files===26,"Failed382 passed its26-file source plan, not a native proof");
same(cf,{message:"'computed_git_blob'",type:"KeyError"},"Exact observed archive-record KeyError");
req(cc.status==="COMPLETE_OUTPUT_INVENTORY"&&cc.files===84&&cc.custody_errors===0&&cc.unverified_files===0&&empty(cc.fallback_upload_paths)&&cc.whole_current378_verified===true&&cc.exact_runtime_archive_verified===false&&cc.native_acceptance===false,"Genuine failed382 complete custody without runtime restoration");
U.assertIdentity(norm(cc.binding_record),norm(p.primary_binding_record),"Original failed382 marker exact binding");
same(cc.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Actual failed382 sole original parent intake");
const cr=authored(co.root_failure_review,"Complete failed382 Root failure review"),cp=authored(co.independent_failure_review,"Complete failed382 independent failure review");
U.assertIdentity(norm(co.root_failure_review.record),norm(currentAuthority.root_failure_review_record),"Complete Root original matches authority");
U.assertIdentity(norm(co.independent_failure_review.record),norm(currentAuthority.independent_failure_review_record),"Complete peer original matches authority");
U.assertIdentity(norm(currentAuthority.root_failure_review_record),norm(p.root_failure_review_record),"Parent binds exact Root failure review");
U.assertIdentity(norm(currentAuthority.independent_failure_review_record),norm(p.independent_failure_review_record),"Parent binds exact independent failure review");
same(cr.execution,failed382Execution,"Root failure review same execution");same(cp.execution,failed382Execution,"Independent failure review same execution");
req(cr.state==="ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT"&&cr.new_native_attempts===0&&cr.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"&&cr.native_admission===false,"Root failure scope and source-order qualification remain explicit");
req(cr.decoders.generic.calls===1&&cr.decoders.separate.attempts===3&&cr.decoders.separate.successful_scans===1&&cr.decoders.separate.files===0&&cr.original_log.calls===1&&cr.original_log.state==="CLOSED","Historical failed intake retains both Root errors and the one successful scan");
same(cr.prior_native_costs,scope.prior_native_costs,"Historical Root keeps the existing native cost, no invented measured0");
/* END_RECOVERY382_CURRENT_AUTHORITY */

const e=I.execution;
req(e&&hex40(e.source_commit)&&hex40(e.base_commit)&&safeInt(e.run_id,1)&&safeInt(e.job_id,1)&&e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Explicit genuine current execution");
req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id,"Current ancestry execution differs from runtime companion producer");
const actualPathsObserved=safeAbs(I.runner_temp)&&typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath);
req((I.runner_temp===null||safeAbs(I.runner_temp))&&(I.os_defpath===null||(typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath)))&&(actualPathsObserved||e.terminal_outcome==="FAILURE"),"Original runner paths, or explicit unavailable fields in a failed run");
const jobs=text(I.terminal_jobs,"Whole genuine current terminal jobs");
req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"Sole current terminal job");
const job=jobs.jobs[0];
req(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch&&job.status==="completed"&&["success","failure"].includes(job.conclusion),"Current actual source/run/job/attempt/terminal metadata");
req(e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE")&&job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Expected terminal outcome and exact workflow/display job");
req(Array.isArray(job.steps),"Original current job steps");
const titles={checkout:"Checkout exact isolated sources",source:"Verify exact ancestry retry and failed382 authority before any request",native:"Authenticate one failed382 primary and run the exact ancestry retry",collect:"Preserve whole current382 and complete or partial retry originals",upload:"Upload whole current382 primary and ancestry retry evidence"};
const steps={};
for(const [role,title]of Object.entries(titles)){
 const rows=job.steps.filter(r=>r.name===title);req(rows.length===1,"One current step "+role);steps[role]=rows[0];
}
req(Object.values(steps).every(s=>s.status==="completed"),"All terminal step records completed");
if(e.terminal_outcome==="SUCCESS")req(Object.values(steps).every(s=>s.conclusion==="success"),"All source/native/preservation/upload steps succeeded");
authored(I.root_source_review,"Whole actual Root source review");
authored(I.fresh_clearance,"Whole actual sole-companion clearance");
const activation=text(I.activation,"Whole actual activation original");
same(activation,{...inactive,state:"ROOT_BOUND_FAILED382_PRIMARY_FOR_ANCESTRY3_RETRY",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob},"Exact actual activation from inactive clean-base binding");
req(I.activation_delta&&I.activation_delta.source_commit===e.source_commit&&Array.isArray(I.activation_delta.parents),"Explicit Root-derived activation commit observation");
same(I.activation_delta.parents,[e.base_commit],"Exactly one clean-base parent");
const delta=I.activation_delta.changes;
req(Array.isArray(delta)&&delta.length===2&&new Set(delta.map(r=>r.path)).size===2,"Exactly two activation changes");
const activeRow=delta.find(r=>r.path===spec.workflow.active_path),activationRow=delta.find(r=>r.path===spec.workflow.activation_path);
req(activeRow&&activeRow.before===null&&activeRow.after&&activeRow.after.sha===activation.workflow_git_blob,"Add only the exact reviewed workflow");
req(activationRow&&activationRow.before&&activationRow.before.sha===norm(I.inactive_activation.record).computed_git_blob&&activationRow.after&&activationRow.after.sha===norm(I.activation.record).computed_git_blob,"Replace only the exact inactive activation");
req(I.original_log&&typeof I.original_log.body==="string","Whole genuine original current job LOG");
const logBytes=U.utf8Encode(I.original_log.body,33554432),logRecord=U.rawIdentity(logBytes);
U.assertIdentity(logRecord,norm(I.original_log.record),"Whole original current LOG");
req(safeInt(I.original_log_acquisition_requests,1),"Explicit initiated original LOG acquisition count, never invented uniqueness");
req(I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false,"Current output archive payload remains unrequested/unheld");
const lines=I.original_log.body.split("\n");
const clean=line=>line.replace(/\r$/,"").replace(/^[ \t]*(?:\uFEFF[ \t]*)?/,"").replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,"");
function marker(name,required=false){
 const prefix=name+" ",rows=lines.map(clean).filter(l=>l.startsWith(prefix));
 req(rows.length<2&&(!required||rows.length===1),"At most one exact current marker "+name);
 if(!rows.length)return null;
 const raw=rows[0].slice(prefix.length),bytes=U.utf8Encode(raw,4194304);
 return {raw,record:U.rawIdentity(bytes),value:U.parseLosslessJSON(raw).value,frame_bytes:U.utf8Encode(rows[0]+"\n",4194304).length};
}
const source=marker("ANCESTRY3_RECOVERY382_SOURCE"),custody=marker("ANCESTRY3_RECOVERY382_CUSTODY"),hostFailure=marker("ANCESTRY3_RECOVERY382_HOST_FAILURE"),attemptMarker=marker("CRITICAL_ANCESTRY3_ATTEMPT");
if(source){
 const s=source.value;
 req(s.status==="EXACT_SOURCE_GATE_PASSED"&&s.source_commit===e.source_commit&&s.selected_files===27&&s.provider_requests===0,"Exact24 supplied sources plus host/spec/workflow passed before intake");
 req(s.new_source_compiles===3&&s.same_object_replays===3&&s.full_audits===3&&s.full_endpoints===6&&s.explicit_arguments===27&&s.planned_foundation_objects===1,"Literal source-gate ancestry scope");
 for(const k of ["restored_project_objects","Foundation_restoration","old31_restoration"])req(s[k]===0,"Preflight has not yet restored project objects "+k);
 req(steps.source.conclusion==="success","Source marker matches successful source step");
}
if(hostFailure){
 const f=hostFailure.value;req(f&&typeof f.type==="string"&&typeof f.message==="string"&&Array.from(f.message).length<=1000,"Whole bounded original host failure marker");
}
const c=custody?custody.value:null;
let completeCustody=false;
if(c){
 req(["COMPLETE_OUTPUT_INVENTORY","PARTIAL_OUTPUT_INVENTORY"].includes(c.status)&&safeInt(c.files)&&c.files<=spec.limits.collection_file_limit&&safeInt(c.unverified_files)&&safeInt(c.custody_errors)&&Array.isArray(c.fallback_upload_paths)&&c.native_acceptance===false,"Bounded truthful current custody marker");
 req(norm(c.binding_record).bytes>0&&norm(c.binding_record).bytes<=8388608,"Reported complete or partial output binding identity");
 if(c.request_counts!==null){
  same(Object.keys(c.request_counts).sort(),["current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers"],"Exact current request counter fields");
  for(const v of Object.values(c.request_counts))req(safeInt(v)&&v<=1,"At most one current metadata/endpoint/storage operation");
  req(c.request_counts.parent_storage_transfers<=c.request_counts.parent_archive_endpoint_requests,"Storage cannot precede endpoint");
 }
 completeCustody=c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.unverified_files===0&&c.custody_errors===0&&empty(c.fallback_upload_paths);
 if(completeCustody)req(steps.collect.conclusion==="success","Complete collector marker joins successful preservation");
}
const artifacts=text(I.artifacts_metadata_original,"Whole genuine current artifact metadata");
req(Array.isArray(artifacts.artifacts)&&artifacts.total_count===artifacts.artifacts.length&&artifacts.total_count<=1,"Only current complete primary is possible; no optional output companion");
let primary=null;
if(artifacts.artifacts.length){
 primary=artifacts.artifacts[0];
 req(primary.name==="critical-ancestry3-recovery382-"+e.run_id+"-"+e.attempt&&safeInt(primary.id,1)&&safeInt(primary.size_in_bytes,1)&&primary.expired===false&&/^sha256:[0-9a-f]{64}$/.test(primary.digest),"Exact observed current primary artifact descriptor");
 req(primary.workflow_run.id===e.run_id&&primary.workflow_run.head_sha===e.source_commit&&primary.workflow_run.head_branch===spec.branch,"Current output artifact source/run/branch");
 req(primary.id!==p.artifact.id&&primary.id!==spec.retained378.artifact.id&&primary.id!==spec.retained_companion.artifact.id&&primary.id!==spec.retained_companion.primary_artifact.id,"Current output is neither parent companion nor its primary");
 req(steps.upload.conclusion==="success"&&I.original_log.body.includes("Artifact ID is "+primary.id)&&I.original_log.body.includes(primary.digest.slice(7)),"Original upload receipt joins current artifact metadata");
}else req(steps.upload.conclusion!=="success","No successful artifact upload is inferred from absent metadata");
const native=text(I.native_decoder,"Whole saved generic native decoder result"),bindings=text(I.binding_decoder,"Whole saved separate binding/copy decoder result");
U.assertIdentity(norm(native.original_log),logRecord,"Native extraction uses the same exact original LOG");
U.assertIdentity(norm(bindings.original_log),logRecord,"Binding/copy extraction uses the same exact original LOG");
req(native.schema==="p196-original18-native-raw-decoder-result-v1"&&Array.isArray(native.files)&&native.files.length<=67&&native.file_count===native.files.length,"Literal bounded native extraction index");
req(Array.isArray(native.errors)&&Array.isArray(native.missing_members)&&Array.isArray(native.incomplete_transfers)&&Array.isArray(native.summary_checks),"Complete native extraction diagnostics remain present");
req(native.native_acceptance===false&&native.provider_requests===0&&native.archive_requests===0&&native.native_actions===0,"Native decoder adds no proof/provider/native action");
const expectedNative=[...scope.output_contract.extra_native_members];
for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;expectedNative.push(n+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);}
for(let i=1;i<=9;i++){const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);for(const dir of ["stage-inputs","stage-results"])expectedNative.push(dir+"/"+n+".json");}
req(expectedNative.length===67&&new Set(expectedNative).size===67,"Exactly67 prospective native originals, both compiler bundles");
req(new Set(native.files.map(f=>f.member)).size===native.files.length,"Native extraction-index bijection");
const nativeFiles={},nativeValues={};
for(const file of native.files){
 req(expectedNative.includes(file.member)&&typeof file.base64==="string","Only literal native67 member names with canonical original bytes");
 const raw=U.decodeCanonicalBase64(file.base64);U.assertIdentity(U.rawIdentity(raw),norm(file.record),"Complete original native member "+file.member);
 req(raw.length<=8388608,"Existing generic decoder per-file bound");
 req(safeInt(file.begin_line,1)&&safeInt(file.complete_line,1)&&file.begin_line<file.complete_line&&file.complete_line<=lines.length,"Original native BEGIN/COMPLETE line indices "+file.member);
 const beginLine=clean(lines[file.begin_line-1]),completeLine=clean(lines[file.complete_line-1]);
 req(beginLine.startsWith("ORIGINAL18_NATIVE_RAW_BEGIN ")&&completeLine.startsWith("ORIGINAL18_NATIVE_RAW_COMPLETE "),"Indexed native frame types "+file.member);
 const begin=U.parseLosslessJSON(beginLine.slice("ORIGINAL18_NATIVE_RAW_BEGIN ".length)).value,complete=U.parseLosslessJSON(completeLine.slice("ORIGINAL18_NATIVE_RAW_COMPLETE ".length)).value;
 same(begin,complete,"Native original complete header equality "+file.member);
 req(begin.schema==="p196-original18-native-raw-export-file-v1"&&begin.raw_bytes_not_reserialized===true&&begin.transfer===file.transfer&&begin.member===file.member&&begin.chunk_bytes===32768&&begin.chunks===Math.ceil(raw.length/32768),"Exact indexed native header "+file.member);
 U.assertIdentity(norm(begin.record),norm(file.record),"Indexed native complete-file pin "+file.member);
 nativeFiles[file.member]={record:norm(file.record),base64:file.base64};
 if(file.member.endsWith(".json"))nativeValues[file.member]=U.parseLosslessJSON(U.utf8Decode(raw)).value;
}
req(native.raw_bytes===native.files.reduce((n,f)=>n+norm(f.record).bytes,0)&&native.raw_bytes<=25165824,"Exact complete native raw-byte total within original decoder bound");
const nativeTransportComplete=native.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"&&empty(native.errors)&&empty(native.missing_members)&&empty(native.incomplete_transfers)&&native.summary_checks.every(x=>x.valid===true&&empty(x.unrecovered_completed_members));
const completeNative67=nativeTransportComplete&&native.files.length===67&&expectedNative.every(n=>own(nativeFiles,n));


const exportCfg=spec.host_binding_export;
same(exportCfg.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Literal distinct binding/copy member roles");
req(bindings.schema==="p196-critical-ancestry3-host-binding-copy-originals-decoded-v1"&&bindings.source_commit===e.source_commit&&bindings.run_id===e.run_id&&bindings.attempt===1,"Separate binding/copy decoder current execution");
req(Array.isArray(bindings.files)&&bindings.files.length<=2&&new Set(bindings.files.map(f=>f.member)).size===bindings.files.length&&Array.isArray(bindings.incomplete)&&bindings.incomplete.length<=2&&Array.isArray(bindings.reports)&&bindings.reports.length<=1,"Complete bounded binding/copy extraction diagnostics");
req(bindings.native_raw_members_added===0&&bindings.native_acceptance===false&&bindings.missing_bytes_synthesized===0,"Separate decoder adds no native members, proof or missing bytes");
const bindingFrames=[];
for(const line of lines.map(clean)){
 const m=/^ANCESTRY3_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT) (\{.*\})$/.exec(line);
 if(m)bindingFrames.push({kind:m[1],line,value:U.parseLosslessJSON(m[2]).value});
}
req(bindings.frame_count===bindingFrames.length&&bindings.frame_bytes===bindingFrames.reduce((n,r)=>n+U.utf8Encode(r.line+"\n").length,0)&&bindings.frame_count<=180&&bindings.frame_bytes<=exportCfg.console_bytes,"Exact bounded original binding/copy console frame accounting");
const actualReports=bindingFrames.filter(f=>f.kind==="EXPORT").map(f=>f.value);
same(bindings.reports,actualReports,"Saved separate decoder report is the exact original EXPORT marker");
const originalBindings={};
for(const f of bindings.files){
 const slot=exportCfg.members.indexOf(f.member);
 req(slot>=0&&f.transfer_id===exportCfg.first_transfer_id+slot&&typeof f.body==="string","Exact binding/copy transfer slot");
 const bytes=U.utf8Encode(f.body,exportCfg.per_file_bytes),record=U.rawIdentity(bytes);
 U.assertIdentity(record,norm(f.record),"Complete original binding/copy bytes "+f.member);
 req(bytes.length>0,"Present binding/copy is a whole nonempty JSON original");
 const rows=bindingFrames.filter(r=>r.value.transfer_id===f.transfer_id);
 const begin=rows.filter(r=>r.kind==="BEGIN"),complete=rows.filter(r=>r.kind==="COMPLETE"),chunks=rows.filter(r=>r.kind==="CHUNK");
 req(begin.length===1&&complete.length===1&&rows[0]===begin[0]&&rows[rows.length-1]===complete[0],"Exact ordered present binding/copy BEGIN and COMPLETE");
 const b=begin[0].value,z={...complete[0].value};delete z.status;
 same(b,z,"Separate binding/copy complete header equals BEGIN");
 req(complete[0].value.status==="COMPLETE_ORIGINAL_BYTES"&&b.schema===exportCfg.schema&&b.member===f.member&&b.source_commit===e.source_commit&&b.run_id===String(e.run_id)&&b.attempt==="1"&&b.native_acceptance_claimed===false,"Original binding/copy header current source and string run");
 U.assertIdentity(norm(b.record),record,"Binding/copy original header byte identity");
 req(b.chunk_raw_bytes===exportCfg.chunk_raw_bytes&&b.chunks===Math.ceil(bytes.length/exportCfg.chunk_raw_bytes)&&chunks.length===b.chunks,"Complete exact binding/copy chunk count");
 const reconstructed=new Uint8Array(bytes.length);
 for(let j=0;j<chunks.length;j++){
  const v=chunks[j].value;
  req(v.member===f.member&&v.transfer_id===f.transfer_id&&v.index===j&&v.count===b.chunks&&typeof v.base64==="string"&&v.base64.length<=exportCfg.chunk_base64_bytes,"Canonical ordered separate binding/copy chunk");
  const chunk=U.decodeCanonicalBase64(v.base64);
  req(chunk.length===Math.min(exportCfg.chunk_raw_bytes,bytes.length-j*exportCfg.chunk_raw_bytes),"Exact separate chunk extent");
  reconstructed.set(chunk,j*exportCfg.chunk_raw_bytes);
 }
 req(U.equalBytes(reconstructed,bytes),"Complete binding/copy output joins original console chunks without reserialization");
 originalBindings[f.member]={record,body:f.body,value:U.parseLosslessJSON(f.body).value};
}
req(bindings.raw_bytes===bindings.files.reduce((n,f)=>n+norm(f.record).bytes,0)&&bindings.raw_bytes<=exportCfg.total_original_bytes,"Exact aggregate separate original bytes");
const haveBoth=exportCfg.members.every(n=>own(originalBindings,n));
req(bindings.status===(haveBoth&&bindings.incomplete.length===0?"BOTH_BINDING_AND_FOUNDATION_COPY_ORIGINALS_COMPLETE":"ONLY_GENUINELY_COMPLETE_BINDING_COPY_ORIGINALS_RETURNED"),"Honest complete versus partial binding/copy decoder status");
let exportReport=null,exportReportRecord=null,completeBindingExport=false;
if(bindings.reports.length){
 const frame=bindings.reports[0],r=frame.report;
 req(frame.schema===exportCfg.schema&&frame.receipt===exportCfg.receipt&&r&&r.schema===exportCfg.schema,"Literal whole binding/copy export report schema and receipt");
 norm(frame.record);exportReportRecord=norm(frame.record);exportReport=r;
 req(r.source_commit===e.source_commit&&r.run_id===String(e.run_id)&&r.attempt==="1","Original exporter current execution strings");
 same(r.caps,exportCfg,"Original exporter retains all literal finite caps");
 req(r.native_acceptance_claimed===false&&r.native_raw_members_added===0&&r.original_bytes_rewritten===0&&r.missing_originals_synthesized===0&&r.provider_requests===0&&r.native_processes===0,"Exporter reports no native members, synthesis, provider or native action");
 req(Array.isArray(r.missing_originals)&&Array.isArray(r.export_errors)&&safeInt(r.raw_original_bytes_read)&&r.raw_original_bytes_read>=bindings.raw_bytes&&r.raw_original_bytes_read<=exportCfg.total_original_bytes,"Original bounded full or partial export accounting");
 req(r.raw_frame_console_bytes===bindingFrames.filter(x=>x.kind!=="EXPORT").reduce((n,x)=>n+U.utf8Encode(x.line+"\n").length,0),"Original exporter reports its pre-EXPORT frame byte total");
 same(Object.keys(r.files).sort(),bindings.files.map(f=>f.member).sort(),"Exporter and decoder exact complete member bijection");
 for(const f of bindings.files)U.assertIdentity(norm(r.files[f.member]),norm(f.record),"Export report exact complete file "+f.member);
 req(r.missing_originals.every(n=>exportCfg.members.includes(n)&&!own(r.files,n))&&new Set(r.missing_originals).size===r.missing_originals.length,"Missing originals remain explicit and never supplied");
 completeBindingExport=haveBoth&&empty(bindings.incomplete)&&empty(r.missing_originals)&&empty(r.export_errors)&&r.status==="BOTH_CURRENT_BINDING_AND_FOUNDATION_COPY_ORIGINALS_EXPORTED";
 if(completeBindingExport)req(r.raw_original_bytes_read===bindings.raw_bytes,"Successful exporter exact raw total");
 else req(r.status==="PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE","Partial original exporter never claims both originals");
}
const currentBinding=originalBindings[exportCfg.members[0]]||null,copyOriginal=originalBindings[exportCfg.members[1]]||null;
const materialization=safeAbs(I.runner_temp)?{
 input_root:I.runner_temp+"/"+spec.paths.inputs_directory,
 runtime_root:I.runner_temp+"/"+spec.paths.runtime_directory,
 whole_current_carrier_custody:I.runner_temp+"/"+spec.paths.output_directory+"/"+spec.paths.archive
}:null;
let currentCarrier=null;
if(currentBinding){
 req(materialization!==null,"Present native binding has an observed original runner root");
 const b=currentBinding.value;
 currentCarrier=norm(b.current_carrier_record);
 req(currentCarrier.bytes===p.artifact.bytes&&currentCarrier.sha256===p.artifact.sha256,"Current protected companion is the exact selected parent artifact bytes");
 const expected={...nativeTemplate,schema:spec.component.binding_schema,state:spec.component.active_state,supplier_mode:spec.component.supplier_mode,
  source_commit:e.source_commit,base_commit:e.base_commit,run_id:e.run_id,job_id:e.job_id,attempt:1,
  workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,
  root_input_review:norm(I.root_source_review.record).computed_git_blob,current_host_source_review:norm(I.root_source_review.record).computed_git_blob,
  ...materialization,current_carrier_record:nativePin(currentCarrier),foundation_copy_receipt_record:b.foundation_copy_receipt_record,current_native_prior_attempts:1};
 same(b,expected,"Whole current component binding has only literal producer substitutions");
 req(norm(b.foundation_copy_receipt_record).bytes>0&&norm(b.foundation_copy_receipt_record).bytes<=scope.limits.foundation_copy_receipt_bytes,"Native binding requires bounded whole Foundation-copy original");
 if(copyOriginal)U.assertIdentity(norm(b.foundation_copy_receipt_record),copyOriginal.record,"Binding joins the exact separate copy original");
 req(source!==null&&steps.source.conclusion==="success","A current binding follows genuine completed source preflight");
}
if(copyOriginal){
 const r=copyOriginal.value;
 const keys=["schema","status","source_commit","base_commit","run_id","job_id","attempt","root_input_review","current_host_source_review","current_carrier_record","compact_record","foundation_authority","copied_files","runtime_manifest_sha256","runtime_manifest_record","runtime_archive_record","runtime_companion_authority_record","current_recovery_authority_record","current_primary_binding_record","retained378_record","retained378_primary_binding_record","retained378_recovery_authority_record","retained378_virtual","retained_companion_record","retained_companion_virtual","companion_manifest_record","original_producer_primary_binding_record","current_carrier_fully_authenticated","compact_fully_authenticated","project_objects_installed","project_files_installed","other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","current_native_prior_attempts","native_acceptance_claimed"];
 same(Object.keys(r).sort(),keys.sort(),"Exact whole producer Foundation-copy receipt field set");
 req(r.schema===spec.foundation.copy_receipt_schema&&r.status===spec.foundation.copy_receipt_status,"Literal genuine current copy schema and state");
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(r[k],e[k],"Copy current execution "+k);
 for(const k of ["root_input_review","current_host_source_review"])req(r[k]===norm(I.root_source_review.record).computed_git_blob,"Copy binds actual reviewed host source "+k);
 const carrier=norm(r.current_carrier_record);
 req(carrier.bytes===p.artifact.bytes&&carrier.sha256===p.artifact.sha256,"Copy uses whole selected current companion");
 if(currentCarrier)U.assertIdentity(carrier,currentCarrier,"Binding and copy whole carrier agree");else currentCarrier=carrier;
 U.assertIdentity(norm(r.compact_record),norm(producer.compact_record),"Copy uses the literal retained compact320 only");
 same(r.foundation_authority,scope.foundation_authority.record,"Copy preserves accepted Foundation authority");
 same(r.copied_files,scope.foundation_context,"One exact Foundation source/object pair and no other project files");
 U.assertIdentity(norm(r.runtime_companion_authority_record),norm(I.runtime_companion_authority.record),"Copy retains genuine producer runtime authority");
 U.assertIdentity(norm(r.companion_manifest_record),norm(spec.retained_companion.manifest_record),"Copy retains exact original376 selection identity");
 U.assertIdentity(norm(r.original_producer_primary_binding_record),norm(spec.retained_companion.primary_binding_record),"Copy retains exact original376 complete binding identity");
 req(r.runtime_manifest_sha256===scope.runtime.manifest_sha256&&norm(r.runtime_manifest_record).sha256===scope.runtime.manifest_sha256&&norm(r.runtime_manifest_record).bytes>0&&norm(r.runtime_manifest_record).bytes<=spec.limits.runtime_manifest_bytes,"Copy names the exact approved R95 manifest");
 const runtimeZip=norm(r.runtime_archive_record);
 req(runtimeZip.sha256===scope.runtime.zip_sha256&&runtimeZip.bytes>0&&runtimeZip.bytes<=scope.runtime.zip_max_bytes,"Copy retains the exact approved R95 archive identity");
 req(r.current_carrier_fully_authenticated===true&&r.compact_fully_authenticated===true&&r.project_objects_installed===1&&r.project_files_installed===2&&r.native_acceptance_claimed===false,"Copy supplies one previously accepted Foundation pair and no new proof acceptance");
 for(const k of ["other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests"])req(r[k]===0,"Exact copy-only zero "+k);
 req(r.current_native_prior_attempts===1&&r.retained_companion_virtual===true,"One genuine prior attempt and virtual retained companion");
 U.assertIdentity(norm(r.current_recovery_authority_record),norm(I.fixed.current_recovery_authority.record),"Copy joins exact Root failed382 recovery authority");
 U.assertIdentity(norm(r.current_primary_binding_record),norm(p.primary_binding_record),"Copy joins authenticated current382 complete binding");
 U.assertIdentity(norm(r.retained_companion_record),norm(spec.retained378_producer.whole_companion_record),"Copy preserves closed96dc virtually");
 const retained378Record=norm(r.retained378_record);
 req(retained378Record.bytes===spec.retained378.artifact.bytes&&retained378Record.sha256===spec.retained378.artifact.sha256&&r.retained378_virtual===true,"Copy retains exact closed whole378 virtually");
 U.assertIdentity(norm(r.retained378_primary_binding_record),norm(spec.retained378.primary_binding_record),"Copy retains old378 complete binding");
 U.assertIdentity(norm(r.retained378_recovery_authority_record),norm(I.fixed.prior_failure_authority.record),"Copy retains old378 native-cost authority");
}


const parentNative=nativeValues["critical-ancestry3-foundation-validation.json"]||null;
const attempt=nativeValues["attempt-result.json"]||null,acceptance=nativeValues["critical-ancestry3-acceptance.json"]||null;
const successState="ANCESTRY3_THREE_MODULES_SIX_FULL_ENDPOINTS27_ACCEPTED";
const targetNames=scope.targets.map(r=>r.module);
if(parentNative&&haveBoth){
 req(parentNative.schema==="p196-critical-ancestry3-foundation-validation-v1"&&parentNative.status==="EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY","Native validation records the literal one-copy restoration");
 U.assertIdentity(norm(parentNative.current_copy_receipt_record),copyOriginal.record,"Native validation joins the whole separate Foundation-copy original");
 U.assertIdentity(norm(parentNative.current_carrier_record),currentCarrier,"Native validation joins protected whole companion");
 same(parentNative.foundation,scope.foundation,"Native validation fixed Foundation module");
 same(parentNative.foundation_authority,scope.foundation_authority,"Native validation historical source/object authority");
 same(Object.keys(parentNative.parent_context_epoch).sort(),Object.keys(scope.foundation_context).sort(),"Native parent is exactly the two Foundation files");
 for(const [name,pin]of Object.entries(scope.foundation_context))U.assertIdentity(norm(parentNative.parent_context_epoch[name]),norm(pin),"Copied Foundation byte identity "+name);
 req(Object.keys(parentNative.parent_object_epoch).length===1&&Object.keys(parentNative.initial_context_records).length===8&&parentNative.retained_objects===1&&parentNative.retained_context_files===2&&parentNative.new_source_audit_files===6,"Native strict1/2 to initial1/8 restoration counts");
 for(const k of ["other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","provider_requests_by_component"])req(parentNative[k]===0,"Native copied-parent zero "+k);
 req(parentNative.canonical_ledger_written===false&&parentNative.trace_synthesized===false,"Native parent validation claims no new ledger or trace");
}
if(attempt){
 req(attempt.schema==="p196-critical-ancestry3-attempt-v1"&&[successState,"FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"].includes(attempt.status),"Whole current native attempt success or explicit failed-batch state");
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(attempt[k],e[k],"Native attempt current execution "+k);
 req(Array.isArray(attempt.completed_stage_records)&&attempt.completed_stage_records.length<=9&&attempt.accepted_fresh_modules&&typeof attempt.accepted_fresh_modules==="object"&&!Array.isArray(attempt.accepted_fresh_modules),"Original attempted prefix remains explicit");
 req(Object.keys(attempt.accepted_fresh_modules).every(n=>targetNames.includes(n))&&Object.keys(attempt.accepted_fresh_modules).length<=3,"Attempt contains only the fixed fresh target names");
 req(attempt.partial_object_presence_is_not_acceptance===true&&attempt.retained_prefix_native_runs===0&&attempt.provider_requests_by_component===0&&attempt.canonical_ledger_written===false,"Partial object presence grants no admission and no accepted rerun");
 same(attempt.native_group_caps,scope.native_group_caps,"Native attempt original1200 group caps");
 same(attempt.prior_native_costs,scope.prior_native_costs,"Native attempt exact charged prior154/141");
 same(attempt.prior_native_history,scope.retry_history,"Native attempt complete genuine prior failure history");
 if(attemptMarker)same(attemptMarker.value,{status:attempt.status,stages:attempt.completed_stage_records.length,accepted_fresh_modules:Object.keys(attempt.accepted_fresh_modules).sort(),failure:attempt.failure,retained_prefix_native_runs:0,provider_requests_by_component:0},"Original attempt summary joins whole retained attempt");
 if(attempt.status==="FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE")req(attempt.failure!==null&&attempt.completed_prefix_requires_separate_root_and_peer_admission===true,"Failed batch retains diagnostic prefix without full admission");
}


if(acceptance&&haveBoth){
 req(acceptance.schema==="p196-critical-ancestry3-scoped-acceptance-v1"&&acceptance.status===successState,"Original native candidate acceptance fixed schema");
 for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])same(acceptance[k],e[k],"Native candidate acceptance current execution "+k);
 U.assertIdentity(norm(acceptance.current_copy_receipt_record),copyOriginal.record,"Acceptance joins same exact copy original");
 U.assertIdentity(norm(acceptance.whole_current_carrier),currentCarrier,"Acceptance joins same protected whole companion");
 same(acceptance.foundation_authority,scope.foundation_authority,"Acceptance retains Foundation proof authority without rerun");
 same(Object.keys(acceptance.fresh_modules).sort(),targetNames.slice().sort(),"Native candidate acceptance only the fixed three modules");
 req(acceptance.fresh_module_count===3&&acceptance.fresh_full_endpoint_count===6&&acceptance.fresh_explicit_arguments===27&&acceptance.fresh_primary_explicit_arguments===27&&acceptance.fresh_supplemental_explicit_arguments===0&&acceptance.fresh_full_audit_examples===6,"Literal candidate3/6/27 full interface scope");
 req(acceptance.fresh_source_compilations===3&&acceptance.fresh_same_object_replays===3&&acceptance.fresh_full_imported_audits===3&&Array.isArray(acceptance.current_stage_records)&&acceptance.current_stage_records.length===9,"Exactly nine candidate native stages");
 req(acceptance.retained_parent_objects===1&&acceptance.retained_parent_context_files===2&&acceptance.final_context_objects===4&&acceptance.final_context_files===11&&Object.keys(acceptance.final_context_records).length===11,"Candidate final4 objects/11 files preserves one Foundation pair");
 for(const k of ["retained_prefix_recompilations","retained_prefix_replays","retained_prefix_audit_reruns","other_parent_project_objects_installed","canonical_ledger_entries_added","provider_requests_by_component"])req(acceptance[k]===0,"Candidate acceptance no unrelated work "+k);
 req(acceptance.canonical_replay_key===null&&acceptance.canonical_ledger_written===false&&acceptance.trace_synthesized===false,"No synthesized canonical proof data");
 same(acceptance.native_group_caps,scope.native_group_caps,"Acceptance retains one original1200 group");
 same(acceptance.prior_native_costs,scope.prior_native_costs,"Acceptance retains charged prior154/141");
 same(acceptance.prior_native_history,scope.retry_history,"Acceptance complete genuine prior failure history");
}
const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved;
if(nativeReady){
 const compilerStart=nativeValues["stages/compiler-before-native/started.json"];
 if(compilerStart){
  req(compilerStart.source_commit===e.source_commit&&compilerStart.environment&&compilerStart.environment.TMPDIR===I.runner_temp&&compilerStart.environment.PATH===materialization.runtime_root+"/runtime/toolchain/bin:"+I.os_defpath,"External runner_temp and os_defpath join the actual original compiler start");
 }
}
const fullHostCandidate=e.terminal_outcome==="SUCCESS";
if(fullHostCandidate){
 req(source!==null&&hostFailure===null&&completeCustody&&primary!==null,"Successful current host requires genuine source, complete custody, upload and no host-failure marker");
 req(c.whole_current382_verified===true&&c.exact_runtime_archive_verified===true,"Successful custody retained exact current382 primary and R95 archive");
 same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one current-companion acquisition and one metadata request");
 req(nativeReady&&completeNative67&&parentNative!==null&&acceptance!==null&&attempt!==null&&attemptMarker!==null,"Successful outer result requires all67 native originals and both complete distinct originals");
 req(attempt.status===successState&&attempt.failure===null&&attempt.completed_prefix_requires_separate_root_and_peer_admission===false&&Object.keys(attempt.accepted_fresh_modules).length===3,"Successful host has a whole three-module native candidate");
 req(empty(attempt.raw_export_errors),"Successful attempt has no raw export error");
 same(attempt.accepted_fresh_modules,acceptance.fresh_modules,"Whole acceptance and attempt retain the same three module records");
 same(attempt.completed_stage_records,acceptance.current_stage_records,"Whole acceptance and attempt retain the same nine stage records");
}


const bridge=nativeReady?{
 host_controller_record:norm(I.host_source.record),host_run_binding_record:norm(I.activation.record),
 original_job_log_record:logRecord,decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),
 host_source_review:norm(I.root_source_review.record).computed_git_blob,host_actual_output_review:null,
 source_commit:e.source_commit,base_commit:e.base_commit,run_id:e.run_id,job_id:e.job_id,attempt:e.attempt,terminal_outcome:e.terminal_outcome,
 workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,os_defpath:I.os_defpath,runner_temp:I.runner_temp,
 component_binding_original:{record:currentBinding.record,body:currentBinding.body},
 foundation_copy_original:{record:copyOriginal.record,body:copyOriginal.body},
 current_carrier_expected:currentCarrier,materialization_paths:materialization,
 raw_file_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record]))
}:null;
const result = {
 schema:"p196-critical-ancestry3-recovery382-actual-host-boundary-review-v1",
 status:fullHostCandidate?"MATCHED_CURRENT_ANCESTRY3_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ANCESTRY_ADMISSION",
 checks,check_count:checks.length,execution:e,
 selected_host_record:norm(I.host_source.record),selected_spec_record:norm(I.host_spec.record),selected_workflow_record:norm(I.host_workflow.record),
 activation_record:norm(I.activation.record),root_source_review_record:norm(I.root_source_review.record),fresh_clearance_record:norm(I.fresh_clearance.record),
 runtime_companion_authority_record:norm(I.runtime_companion_authority.record),recovery_authority_record:norm(I.fixed.current_recovery_authority.record),retained378_recovery_authority_record:norm(I.fixed.prior_failure_authority.record),parent_current382_artifact:p.artifact,retained378_artifact:spec.retained378.artifact,parent_companion_artifact:spec.retained_companion.artifact,parent_producer_primary_artifact:spec.retained_companion.primary_artifact,charged_prior_native_costs:scope.prior_native_costs,
 original_job_log_record:logRecord,original_log_acquisition_requests:I.original_log_acquisition_requests,
 terminal_jobs_record:norm(I.terminal_jobs.record),artifact_metadata_record:norm(I.artifacts_metadata_original.record),
 decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),
 source_marker:source,custody_marker:custody,host_failure_marker:hostFailure,native_attempt_marker:attemptMarker,
 native_raw_count:native.files.length,expected_success_native_raw_count:67,complete_native67:completeNative67,
 native_raw_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record])),
 native_export_diagnostics:{status:native.status,errors:native.errors,missing_members:native.missing_members,incomplete_transfers:native.incomplete_transfers,summary_checks:native.summary_checks},
 separate_binding_copy_count:bindings.files.length,expected_separate_binding_copy_count:2,complete_binding_copy_export:completeBindingExport,
 separate_original_records:Object.fromEntries(Object.entries(originalBindings).map(([n,r])=>[n,r.record])),
 separate_export_report:exportReport,separate_export_report_record:exportReportRecord,
 parent_foundation_validation_record:nativeFiles["critical-ancestry3-foundation-validation.json"]?.record||null,
 native_candidate_acceptance_record:nativeFiles["critical-ancestry3-acceptance.json"]?.record||null,
 native_attempt_record:nativeFiles["attempt-result.json"]?.record||null,
 current_primary_artifact:primary?{id:primary.id,name:primary.name,bytes:primary.size_in_bytes,sha256:primary.digest.slice(7)}:null,
 current_complete_binding_record:c?norm(c.binding_record):null,
 complete_custody:completeCustody,whole_current382_verified:c?c.whole_current382_verified:false,retained378_virtual:true,retained_companion_virtual:true,actual_paths_observed:actualPathsObserved,
 exact_runtime_archive_verified:c?c.exact_runtime_archive_verified:false,
 current_output_archive_body_requests:0,current_output_archive_bodies_held:false,
 artifact_only_records:["artifact-bindings.json","receipts/host-result.json","complete archive and binary object payloads"],
 native_verifier_ready:nativeReady,native_input_bridge:bridge,
 bridge_missing_authority:nativeReady?["host_actual_output_review must be the exact saved result identity after independent Root review"]:["Both binding/copy originals, complete separate export and source authority are required"],
 mathematical_admission:false,current_project_object_admission:false,
 native_full_originals_require_separate_verifier:"92400fc6039ab48719b88249a80676694a5c2c09",
 canonical_replay_key:null,canonical_ledger_entries_added:0,trace_synthesized:false,
 actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0,
 qualification:"This reader authenticates genuine current382 recovery provenance and interfaces only. A failed or incomplete batch receives no full admission. The new physical primary retains closed378 and its closed376 companion virtually. Failed382 added no native attempt by source-order deduction, not a measured zero counter. Only one accepted Foundation pair is copied. Prior154/141 are charged positive ceilings, not new measurements. Complete67 native verification and independent admission remain separate. No missing original body is synthesized."
};
result.check_count=checks.length;
return result;
}
