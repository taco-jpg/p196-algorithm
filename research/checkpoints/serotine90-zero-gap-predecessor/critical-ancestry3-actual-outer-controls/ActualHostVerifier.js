function verifyCriticalAncestry3ActualHostBoundary(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error("Critical ancestry3 host: "+m);checks.push(m);};
req(I&&I.schema==="p196-critical-ancestry3-actual-host-input-v1","Exact ancestry3 actual host input schema");
const FIXED={"host_source":{"bytes":75331,"computed_git_blob":"1d5cb8349ad8187de7fb8cef55fdcbb43fb2361b","sha256":"4aef4b4f8d3eabc9296fbc46ce60a5c913aeaf25246d424eb4b8b3b3875bd86b"},"host_spec":{"bytes":38078,"computed_git_blob":"5b8826bf0e73eb23177db0ad2d0125c624c9f23f","sha256":"5f24bbc044e9f6901cbddda5c7f6c200a8f5b80b7148f621735c3f37df84f5e6"},"host_workflow":{"bytes":3247,"computed_git_blob":"20d2f3f434f1f12d520885ff941d4381d1fbcec9","sha256":"e4f2f50b11bde7e4c7580a3e1c296a1c8bb65b06d1767e3503be79a6cc185daf"},"inactive_activation":{"bytes":809,"computed_git_blob":"2a0b20e69c261bbe18b16027a4c818cc9c34a06c","sha256":"f879b9878a3c99166eaa10fcde0630380e6ac5d77bfe836e7a6725184148162e"},"component_source":{"bytes":31712,"computed_git_blob":"b9b2bc84d84000076dd5ae0182e6e7ce0e767464","sha256":"ef9b2d2aa17ae34453dc0e8270fea0517b8cbaeadcc391aff16e4638fb1816bc"},"component_scope":{"bytes":41703,"computed_git_blob":"e0a1225ace0de40d1951a16058f9a1fc9fba61eb","sha256":"c266626d0e426d63751b72437c4c2642cbf7bc2ea875284013513fdf158fb613"},"component_binding_template":{"bytes":1255,"computed_git_blob":"d21657b1df0faacb9db44839eab82a5d9d1cbaa3","sha256":"34c0ba4ba022d074bfb12982dffc6eee8bcb0e8716f7976124c4f203da2c3a29"},"foundation_authority":{"bytes":5695,"computed_git_blob":"13e2d761d4eebec5942198e0fe67983e635ff06e","sha256":"f2653762a2bab5d732ec563d890332bce9e9b42e0eb9ffca5942e5a33e8b7da3"},"root_runtime_authority_template":{"bytes":2181,"computed_git_blob":"0ba38c8c2d5109ed52373435ddf12917d0139061","sha256":"5ccea89c5730938c80b5186e0f5b11743103aa20042847b607cae40881a9b3e5"},"independent_host_source_review":{"bytes":7868,"computed_git_blob":"68d17ee20ddafdeb0d1a817e8b3e815d8d862379","sha256":"fc6b899dca725214c4cfb77dcd123b5e27b797fd4b39e3608e0f4ff00fdfd6f0"}};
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


const SELECTED_BOUND={"host_source":{"bytes":75331,"computed_git_blob":"6c1a5e4e3e27b37e6afd9c981267adbc866980be","sha256":"0dc5c2006e46c2836f3de69d9584af3bd5eed589986b1af4c169bbbece646380"},"host_spec":{"bytes":38890,"computed_git_blob":"acfd6a9f62dc65e6a29bded72f945ec82d1992a3","sha256":"97939d539348aa51577eb714aad2a35aaab000deff0966170ee167ce4309759a"},"host_workflow":{"bytes":3247,"computed_git_blob":"5958f4028e35c1040731592155cba341d24f36dc","sha256":"9c36835ea1efa3e81792913950d5877594dd38182045317cafc4a9485792ff13"},"inactive_activation":{"bytes":816,"computed_git_blob":"67f247804f464ea96c08122f2c529f927df1c5d5","sha256":"b419bb8e203baa9e5de3e96e5a5580a8056bca359cfdc52b6c7a5c387d5c8e8c"},"runtime_companion_authority":{"bytes":10477,"computed_git_blob":"88233106440bb30bff9fa38678509b641c10c665","sha256":"2ab1b34d54f1e4a2a0d879b67bec8eebbdb016dc94e15e4e91886a9ec91bcfbe"}};
for(const [role,pin]of Object.entries(SELECTED_BOUND)){
 code(I[role],pin.computed_git_blob,"Exact selected parent-bound runtime role "+role);
 U.assertIdentity(norm(I[role].record),pin,"Whole selected parent-bound role "+role);
}


const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k);
const safeInt=(x,min=0)=>Number.isSafeInteger(x)&&x>=min;
const hex40=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
const safeAbs=x=>typeof x==="string"&&/^\/[^\\\0\r\n]+$/.test(x)&&!x.endsWith("/")&&!x.split("/").some(p=>p==="."||p==="..");
const nativePin=r=>{const p=norm(r);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob};};
const empty=x=>Array.isArray(x)&&x.length===0;
req(I.fixed&&Object.keys(I.fixed).sort().join("\n")===Object.keys(FIXED).sort().join("\n"),"Exact complete fixed source input roles");
for(const [name,pin]of Object.entries(FIXED))code(I.fixed[name],pin.computed_git_blob,"Fixed source "+name);
const baselineSpec=text(I.fixed.host_spec,"Frozen unbound ancestry3 host specification");
const baselineInactive=text(I.fixed.inactive_activation,"Frozen unbound ancestry3 activation");
const scope=text(I.fixed.component_scope,"Literal ancestry3 native scope");
const nativeTemplate=text(I.fixed.component_binding_template,"Literal inactive native binding");
const foundationAuthority=authored(I.fixed.foundation_authority,"Historical Foundation source/object authority");
const sourcePeer=authored(I.fixed.independent_host_source_review,"Independent ancestry3 outer source review");
req(sourcePeer.status==="PASS_COMPLETE_FINAL_OUTER_SOURCE_NO_RUNTIME_EXECUTION"&&sourcePeer.independent_check_count===613&&sourcePeer.failures===0,"Selected independent613 source gate");
const fixedSource=I.fixed.host_source.body,fixedWorkflow=I.fixed.host_workflow.body;
const spec=text(I.host_spec,"Actual Root-bound host specification");
req(spec.schema===baselineSpec.schema&&spec.state==="ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_ANCESTRY3","Root has actually bound one selected runtime companion");
req(Object.keys(spec).sort().join("\n")===Object.keys(baselineSpec).sort().join("\n"),"No additional host specification fields");
for(const k of Object.keys(baselineSpec))if(!["state","parent"].includes(k))same(spec[k],baselineSpec[k],"Frozen host field "+k);
const p=spec.parent,originalParent=baselineSpec.parent;
same(Object.keys(p).sort(),Object.keys(originalParent).sort(),"Exact future-parent descriptor fields");
for(const k of Object.keys(originalParent))if(originalParent[k]!==null&&!["artifact","primary_artifact"].includes(k))same(p[k],originalParent[k],"Fixed parent role "+k);
for(const k of ["source_commit","base_commit"])req(hex40(p[k]),"Genuine future producer "+k);
req(safeInt(p.run_id,1)&&safeInt(p.job_id,1)&&p.attempt===1&&["success","failure"].includes(p.terminal_conclusion),"Genuine producer run/job/attempt/outcome");
for(const role of ["artifact","primary_artifact"]){
 const a=p[role];req(a&&Object.keys(a).sort().join("\n")==="bytes\nid\nsha256"&&safeInt(a.id,1)&&safeInt(a.bytes,1)&&typeof a.sha256==="string"&&/^[0-9a-f]{64}$/.test(a.sha256),"Complete bound "+role);
}
req(p.artifact.bytes<=spec.limits.parent_max_archive_bytes&&p.artifact.id!==p.primary_artifact.id,"One bounded new companion, separate from its primary");
req(![17786433755,17951617177,17951910982,17949691791,17969286790,17971991313,17972463584,17975892589,17977269883].includes(p.artifact.id),"No historical or failed primary endpoint substitute");
req(p.observed_selection===true&&p.selection_required===true&&p.regular_files===3&&p.archive_prefix===""&&p.project_objects_to_install===1&&p.native_admission_required===false,"Exactly one observed three-file runtime companion and one copy-only Foundation");
req(p.artifact_name===spec.producer.companion_artifact_name_prefix+p.run_id+"-1","Exact observed companion name");
for(const k of ["manifest_record","primary_binding_record","root_runtime_authority_record"])norm(p[k]);
req(p.manifest_record.bytes>0&&p.manifest_record.bytes<=spec.limits.manifest_bytes&&p.primary_binding_record.bytes>0&&p.primary_binding_record.bytes<=spec.limits.primary_binding_bytes&&p.root_runtime_authority_record.bytes>0&&p.root_runtime_authority_record.bytes<=spec.limits.root_authority_bytes&&safeInt(p.primary_payload_files,1)&&p.primary_payload_files<=8192,"Finite actual parent source records");
req(Object.values(spec.future).every(v=>v===null),"Current execution is external to the frozen host specification");
const expectedHost=replaceOnce(fixedSource,'SPEC_GIT = "'+FIXED.host_spec.computed_git_blob+'"','SPEC_GIT = "'+norm(I.host_spec.record).computed_git_blob+'"',"Only the bound spec identity changes in host source");
code(I.host_source,norm(I.host_source.record).computed_git_blob,"Current bound host source");
req(I.host_source.body===expectedHost,"Literal reviewed host logic with exactly one SPEC_GIT binding substitution");
let expectedWorkflow=replaceOnce(fixedWorkflow,FIXED.host_source.computed_git_blob,norm(I.host_source.record).computed_git_blob,"Workflow controller identity");
expectedWorkflow=replaceOnce(expectedWorkflow,FIXED.host_spec.computed_git_blob,norm(I.host_spec.record).computed_git_blob,"Workflow spec identity");
code(I.host_workflow,norm(I.host_workflow.record).computed_git_blob,"Current bound workflow");
req(I.host_workflow.body===expectedWorkflow,"Only two exact workflow source-pin substitutions");
const inactive=text(I.inactive_activation,"Actual clean-base inactive activation");
same(inactive,{...baselineInactive,workflow_git_blob:norm(I.host_workflow.record).computed_git_blob,spec_git_blob:norm(I.host_spec.record).computed_git_blob,controller_git_blob:norm(I.host_source.record).computed_git_blob,parent_artifact_id:p.artifact.id},"Exact bound-parent inactive activation, current fields still NULL");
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


const e=I.execution;
req(e&&hex40(e.source_commit)&&hex40(e.base_commit)&&safeInt(e.run_id,1)&&safeInt(e.job_id,1)&&e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Explicit genuine current execution");
req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id,"Current ancestry execution differs from runtime companion producer");
req(safeAbs(I.runner_temp)&&typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath),"Actual owned runner path and explicit native default PATH");
const jobs=text(I.terminal_jobs,"Whole genuine current terminal jobs");
req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"Sole current terminal job");
const job=jobs.jobs[0];
req(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch&&job.status==="completed"&&["success","failure"].includes(job.conclusion),"Current actual source/run/job/attempt/terminal metadata");
req(e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE")&&job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Expected terminal outcome and exact workflow/display job");
req(Array.isArray(job.steps),"Original current job steps");
const titles={checkout:"Checkout exact isolated sources",source:"Verify literal ancestry3 and genuine copy authority before any request",native:"Authenticate one runtime companion copy exact Foundation and run ancestry3",collect:"Preserve whole companion and complete or partial current originals",upload:"Upload whole runtime companion and current ancestry3 evidence"};
const steps={};
for(const [role,title]of Object.entries(titles)){
 const rows=job.steps.filter(r=>r.name===title);req(rows.length===1,"One current step "+role);steps[role]=rows[0];
}
req(Object.values(steps).every(s=>s.status==="completed"),"All terminal step records completed");
if(e.terminal_outcome==="SUCCESS")req(Object.values(steps).every(s=>s.conclusion==="success"),"All source/native/preservation/upload steps succeeded");
authored(I.root_source_review,"Whole actual Root source review");
authored(I.fresh_clearance,"Whole actual sole-companion clearance");
const activation=text(I.activation,"Whole actual activation original");
same(activation,{...inactive,state:"ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_ANCESTRY3",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob},"Exact actual activation from inactive clean-base binding");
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
const source=marker("ANCESTRY3_RUNTIME_COMPANION_SOURCE"),custody=marker("ANCESTRY3_RUNTIME_COMPANION_CUSTODY"),hostFailure=marker("ANCESTRY3_RUNTIME_COMPANION_HOST_FAILURE"),attemptMarker=marker("CRITICAL_ANCESTRY3_ATTEMPT");
if(source){
 const s=source.value;
 req(s.status==="EXACT_SOURCE_GATE_PASSED"&&s.source_commit===e.source_commit&&s.selected_files===22&&s.provider_requests===0,"Exact18 supplied sources plus host/spec/workflow/current Root authority passed before intake");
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
 req(primary.name==="critical-ancestry3-runtime-"+e.run_id+"-"+e.attempt&&safeInt(primary.id,1)&&safeInt(primary.size_in_bytes,1)&&primary.expired===false&&/^sha256:[0-9a-f]{64}$/.test(primary.digest),"Exact observed current primary artifact descriptor");
 req(primary.workflow_run.id===e.run_id&&primary.workflow_run.head_sha===e.source_commit&&primary.workflow_run.head_branch===spec.branch,"Current output artifact source/run/branch");
 req(primary.id!==p.artifact.id&&primary.id!==p.primary_artifact.id,"Current output is neither parent companion nor its primary");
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
const materialization={
 input_root:I.runner_temp+"/"+spec.paths.inputs_directory,
 runtime_root:I.runner_temp+"/"+spec.paths.runtime_directory,
 whole_current_carrier_custody:I.runner_temp+"/"+spec.paths.output_directory+"/"+spec.paths.archive
};
let currentCarrier=null;
if(currentBinding){
 const b=currentBinding.value;
 currentCarrier=norm(b.current_carrier_record);
 req(currentCarrier.bytes===p.artifact.bytes&&currentCarrier.sha256===p.artifact.sha256,"Current protected companion is the exact selected parent artifact bytes");
 const expected={...nativeTemplate,schema:spec.component.binding_schema,state:spec.component.active_state,supplier_mode:spec.component.supplier_mode,
  source_commit:e.source_commit,base_commit:e.base_commit,run_id:e.run_id,job_id:e.job_id,attempt:1,
  workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,
  root_input_review:norm(I.root_source_review.record).computed_git_blob,current_host_source_review:norm(I.root_source_review.record).computed_git_blob,
  ...materialization,current_carrier_record:nativePin(currentCarrier),foundation_copy_receipt_record:b.foundation_copy_receipt_record};
 same(b,expected,"Whole current component binding has only literal producer substitutions");
 req(norm(b.foundation_copy_receipt_record).bytes>0&&norm(b.foundation_copy_receipt_record).bytes<=scope.limits.foundation_copy_receipt_bytes,"Native binding requires bounded whole Foundation-copy original");
 if(copyOriginal)U.assertIdentity(norm(b.foundation_copy_receipt_record),copyOriginal.record,"Binding joins the exact separate copy original");
 req(source!==null&&steps.source.conclusion==="success","A current binding follows genuine completed source preflight");
}
if(copyOriginal){
 const r=copyOriginal.value;
 const keys=["schema","status","source_commit","base_commit","run_id","job_id","attempt","root_input_review","current_host_source_review","current_carrier_record","compact_record","foundation_authority","copied_files","runtime_manifest_sha256","runtime_manifest_record","runtime_archive_record","runtime_companion_authority_record","companion_manifest_record","original_producer_primary_binding_record","current_carrier_fully_authenticated","compact_fully_authenticated","project_objects_installed","project_files_installed","other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","current_native_prior_attempts","native_acceptance_claimed"];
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
 U.assertIdentity(norm(r.companion_manifest_record),norm(p.manifest_record),"Copy retains exact parent selection identity");
 U.assertIdentity(norm(r.original_producer_primary_binding_record),norm(p.primary_binding_record),"Copy retains exact parent complete binding identity");
 req(r.runtime_manifest_sha256===scope.runtime.manifest_sha256&&norm(r.runtime_manifest_record).sha256===scope.runtime.manifest_sha256&&norm(r.runtime_manifest_record).bytes>0&&norm(r.runtime_manifest_record).bytes<=spec.limits.runtime_manifest_bytes,"Copy names the exact approved R95 manifest");
 const runtimeZip=norm(r.runtime_archive_record);
 req(runtimeZip.sha256===scope.runtime.zip_sha256&&runtimeZip.bytes>0&&runtimeZip.bytes<=scope.runtime.zip_max_bytes,"Copy retains the exact approved R95 archive identity");
 req(r.current_carrier_fully_authenticated===true&&r.compact_fully_authenticated===true&&r.project_objects_installed===1&&r.project_files_installed===2&&r.native_acceptance_claimed===false,"Copy supplies one previously accepted Foundation pair and no new proof acceptance");
 for(const k of ["other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","current_native_prior_attempts"])req(r[k]===0,"Exact copy-only zero "+k);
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
 same(attempt.prior_native_costs,scope.prior_native_costs,"Native attempt original zero prior debit");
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
 same(acceptance.prior_native_costs,scope.prior_native_costs,"Acceptance retains prior0");
}
const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null;
if(nativeReady){
 const compilerStart=nativeValues["stages/compiler-before-native/started.json"];
 if(compilerStart){
  req(compilerStart.source_commit===e.source_commit&&compilerStart.environment&&compilerStart.environment.TMPDIR===I.runner_temp&&compilerStart.environment.PATH===materialization.runtime_root+"/runtime/toolchain/bin:"+I.os_defpath,"External runner_temp and os_defpath join the actual original compiler start");
 }
}
const fullHostCandidate=e.terminal_outcome==="SUCCESS";
if(fullHostCandidate){
 req(source!==null&&hostFailure===null&&completeCustody&&primary!==null,"Successful current host requires genuine source, complete custody, upload and no host-failure marker");
 req(c.whole_current_companion_verified===true&&c.exact_runtime_archive_verified===true,"Successful custody retained exact whole companion and R95 archive");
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
return {
 schema:"p196-critical-ancestry3-actual-host-boundary-review-v1",
 status:fullHostCandidate?"MATCHED_CURRENT_ANCESTRY3_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ANCESTRY_ADMISSION",
 checks,check_count:checks.length,execution:e,
 selected_host_record:norm(I.host_source.record),selected_spec_record:norm(I.host_spec.record),selected_workflow_record:norm(I.host_workflow.record),
 activation_record:norm(I.activation.record),root_source_review_record:norm(I.root_source_review.record),fresh_clearance_record:norm(I.fresh_clearance.record),
 runtime_companion_authority_record:norm(I.runtime_companion_authority.record),parent_companion_artifact:p.artifact,parent_producer_primary_artifact:p.primary_artifact,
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
 complete_custody:completeCustody,whole_current_companion_verified:c?c.whole_current_companion_verified:false,
 exact_runtime_archive_verified:c?c.exact_runtime_archive_verified:false,
 current_output_archive_body_requests:0,current_output_archive_bodies_held:false,
 artifact_only_records:["artifact-bindings.json","receipts/host-result.json","complete archive and binary object payloads"],
 native_verifier_ready:nativeReady,native_input_bridge:bridge,
 bridge_missing_authority:nativeReady?["host_actual_output_review must be the exact saved result identity after independent Root review"]:["Both binding/copy originals, complete separate export and source authority are required"],
 mathematical_admission:false,current_project_object_admission:false,
 native_full_originals_require_separate_verifier:"66bcbd42ae96d944edc79f02e3f726e00729099d",
 canonical_replay_key:null,canonical_ledger_entries_added:0,trace_synthesized:false,
 actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0,
 qualification:"This reader authenticates genuine outer provenance and interfaces only. A failed or incomplete batch receives no full admission. Runtime-companion custody grants one existing Foundation copy, not new mathematical credit. Complete67 native verification and independent admission remain separate. No missing original body is synthesized."
};
}
