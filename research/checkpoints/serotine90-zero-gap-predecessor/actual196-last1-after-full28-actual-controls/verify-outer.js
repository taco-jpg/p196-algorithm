function verifyActual196Last1AfterFull28Outer(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error('Actual196 last1 outer: '+m);checks.push(m);};
const FIXED={"host_source":{"bytes":128940,"computed_git_blob":"4f245468d8a9133b48d14684b5a69be88ba8685f","sha256":"cbdfe2572dc02c02eae26442d823007b50aa5b14c9f5ece3d3e5f6278986da4b"},"host_spec":{"bytes":59570,"computed_git_blob":"96bb08b38b059c9d605946ce5e5dfeffbe0d7645","sha256":"6fc2120f52ddd5a681eca6fdd5f71e164955d2ef2914ad63ad26dbd43ba17c79"},"host_workflow":{"bytes":3184,"computed_git_blob":"a795ae8eb3c1a55176079ef5f4c513bc1a239e10","sha256":"3640c5597f6f2c89ad551d4ccad995833083035852fa9504380020989fcd68f2"},"inactive_activation":{"bytes":816,"computed_git_blob":"9ec4d031641f5280c42b08f097e26efecb742f0f","sha256":"6037c13949ed68aa6e7687e625d8d5e0b47d606b9ef9c259cff954da7f7f7347"},"native_controller":{"bytes":32506,"computed_git_blob":"1abc9365ef175eaecf4037e65558a28f0d5900c7","sha256":"9ebd17d4428e83424a0fe9ea8420ff8a2a2284f824b6a08efc0eda3bc6b25165"},"native_scope":{"bytes":49376,"computed_git_blob":"63e313bab947d0d8f40047ca36205fc5c691e192","sha256":"51817e573b1776dde2ef67752ff66b17af363d24ed28471c49140488b8dc5dfd"},"native_inactive":{"bytes":1492,"computed_git_blob":"a491117bd2acd4dbc62238e81d1560a3e3038174","sha256":"838f858f4e6582e6a184fc286f959ad563c9ff57803637806963830c733acf52"},"parent_authority":{"bytes":19514,"computed_git_blob":"013d2e9b0ca67af8319e961f829375a7b59cd75c","sha256":"2e14221c5fbad8de6f5ba0abab1819ae902196ec8375150c8a3c3137799d7ae8"},"accepted395_authority":{"bytes":12242,"computed_git_blob":"b6ef1562475604b15296a2a87ff3b8bedb1c5e94","sha256":"5d010869fecb5b9a5e670e6e4640f40852badf3267baf598da92c9a3f02245eb"}};
const PARENT_REPORTED={"artifact":{"id":17995883372,"bytes":3680759268,"sha256":"e3ae4dc844acf3591ba5db420e0de51b7f6d0d5c45778ae3fd41a840cf615a37"},"artifact_name":"foundation-high-ray28-current395-52159488051-1","source_commit":"d9929153c8755b7ebf2da85e91a6c3e264a50a89","base_commit":"6a4e5c3ad57001520ed104e6cddb06096da78a6a","run_id":52159488051,"job_id":161288815959,"attempt":1,"terminal_conclusion":"success","archive_prefix":"p196-foundation-high-ray28-current395-evidence/","payload_files":398,"regular_files":399,"primary_binding_record":{"bytes":113500,"computed_git_blob":"2bbfc6ebb0450e65b7424417ec725ed479c9b0e2","sha256":"248fff0deeb7a75de54decde101000cad79e0aeb8a4fbbe7a8289c6ce281fe89"},"activation_record":{"bytes":946,"computed_git_blob":"112e23baee09db95b0d3b3a530ae43935b3ec98e","sha256":"4eec5122c163a4af5f49416d8ec27820e47404cb346b076d38dcc0433c3a2e41"},"runtime_authority_file":"research/checkpoints/serotine90-zero-gap-predecessor/actual196-last1-after-full28-host/authority/current399-root-adoption.original.json","runtime_authority_record":{"bytes":19514,"computed_git_blob":"013d2e9b0ca67af8319e961f829375a7b59cd75c","sha256":"2e14221c5fbad8de6f5ba0abab1819ae902196ec8375150c8a3c3137799d7ae8"},"archive_body_held":false,"binding_body_held":false,"native_acceptance_required":false,"authority_schema":"p196-root179-actual399-final-adoption-v1","authority_status":"ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28"};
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

/* Exact original-byte helpers retained from the accepted current391 outer reader. */
const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k);
const safeInt=(x,min=0)=>Number.isSafeInteger(x)&&x>=min;
const hex40=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
const safeAbs=x=>typeof x==="string"&&/^\/[^\\\0\r\n]+$/.test(x)&&!x.endsWith("/")&&!x.split("/").some(p=>p==="."||p==="..");
const nativePin=r=>{const p=norm(r);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob};};
const empty=x=>Array.isArray(x)&&x.length===0;


req(I&&I.schema==="p196-actual196-last1-after-full28-actual-host-input-v1","Exact last1 outer input");
same(Object.keys(I.fixed).sort(),Object.keys(FIXED).sort(),"Exact nine fixed source roles");
for(const [role,pin]of Object.entries(FIXED)){code(I.fixed[role],pin.computed_git_blob,"Fixed "+role);U.assertIdentity(norm(I.fixed[role].record),pin,"Fixed whole source "+role);}
const SELECTED=FIXED,spec=text(I.fixed.host_spec,"Fixed last1 outer spec"),scope=text(I.fixed.native_scope,"Fixed last1 native scope"),nativeTemplate=text(I.fixed.native_inactive,"Fixed inactive native binding"),inactive=text(I.fixed.inactive_activation,"Fixed inactive outer activation");
const authority=authored(I.fixed.parent_authority,"Whole genuine final current399 adoption"),accepted395Authority=authored(I.fixed.accepted395_authority,"Whole fixed historical accepted395 adoption");
const p=spec.parent,historical=spec.accepted395,custody399=spec.current399_context_custody;
req(spec.schema==="p196-actual196-last1-after-full28-host-spec-v1"&&spec.state==="ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1"&&spec.root_authority_source_pending===false&&spec.component_source_files_pending===false,"Exact applicable current399 and last1 source selection");
same(p,PARENT_REPORTED,"Exact historical physical-parent metadata, roles and artifact name");
req(authority.schema===p.authority_schema&&authority.status===p.authority_status,"Final current399 Root applicability");
const physicalParent=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion"].map(k=>[k,p[k]]));
const accepted399Execution={...Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,p[k]])),terminal_outcome:"SUCCESS"};
same(authority.execution,accepted399Execution,"Genuine completed parent399 execution");
same(authority.current_output_artifact,{...p.artifact,name:p.artifact_name},"Exact parent399 complete primary identity and name");
U.assertIdentity(norm(authority.current_complete_binding_record),norm(p.primary_binding_record),"Exact original parent binding identity");
U.assertIdentity(norm(authority.independent_review),norm(custody399.peer_record),"Exact parent independent admission");
U.assertIdentity(norm(authority.outer_review),norm(custody399.host_boundary_record),"Genuine parent host boundary identity");
U.assertIdentity(norm(p.runtime_authority_record),FIXED.parent_authority,"Operative physical-parent authority");
U.assertIdentity(norm(custody399.root_record),FIXED.parent_authority,"Separate admitted399 context authority");
req(p.payload_files===398&&p.regular_files===399&&p.archive_body_held===false&&p.binding_body_held===false&&p.native_acceptance_required===false,"398 payloads and binding, no archive-only body or high/ray dependency invented");
same(Object.fromEntries(Object.entries(authority.accepted_context).map(([n,r])=>[n,norm(r)])),custody399.context,"Exact admitted399 eight-file separate custody");
req(authority.accepted_context_files===8&&authority.accepted_context_objects===3&&custody399.context_files===8&&custody399.context_objects===3&&custody399.context_bytes===15231996,"Exact accepted399 custody dimensions");
req(custody399.native_objects_installed_into_last1===0&&custody399.full28_costs_charged_to_ancestry===false&&custody399.archive_or_object_bodies_previously_downloaded===false,"Parent399 objects and costs remain external custody");
for(const [k,key]of [["original_final_stage_record","original_final_stage_record"],["original_acceptance_record","original_acceptance_record"]])U.assertIdentity(norm(authority[k]),norm(custody399[key]),"Pinned accepted399 original "+k);
req(accepted395Authority.schema==="p196-root179-actual395-final-root-adoption-v1"&&accepted395Authority.status==="ROOT_AND_PEER_ADMITTED_GENERIC_TRIPLE_ONLY","Historical accepted395 has its original scoped admission");
same(accepted395Authority.execution,scope.parent395.execution,"Mathematical parent395 execution differs from current physical399");
U.assertIdentity(norm(historical.adoption_record),FIXED.accepted395_authority,"Fixed accepted395 authority");
U.assertIdentity(norm(scope.parent395.root_adoption_record),FIXED.accepted395_authority,"Native and host same accepted395 adoption");
U.assertIdentity(norm(accepted395Authority.independent_review),norm(historical.peer_record),"Historical395 independent review");
U.assertIdentity(norm(accepted395Authority.root_partial_admission),norm(historical.root_prefix_record),"Historical395 complete generic prefix authority");
U.assertIdentity(norm(accepted395Authority.original_stage03_record),norm(historical.stage03_record),"Historical395 complete original audit epoch identity");
same(accepted395Authority.cumulative_conservative_debit,{attempts:4,wall_seconds:231,cpu_seconds:157},"Exact ancestry debit separate from high/ray costs");
same(Object.fromEntries(Object.entries(accepted395Authority.accepted_context).map(([n,r])=>[n,norm(r)])),historical.context,"Exact accepted395 three-object eight-file byte projection");
same(Object.fromEntries(Object.entries(scope.parent395.accepted_context).map(([n,r])=>[n,norm(r)])),historical.context,"Native and host fixed accepted395 byte map");
req(accepted395Authority.accepted_context_files===8&&accepted395Authority.accepted_context_objects===3&&historical.accepted_files===8&&historical.accepted_objects===3&&scope.parent395.future_physical_carrier_equality_to_historical395===false,"Historical context does not force physical old395 archive equality");
req(I.historical&&Object.keys(I.historical).length===1,"Only the complete fixed original395 stage03 is added to source originals");
const oldStage=text(I.historical.stage03,"Exact original395 stage03 bytes");
U.assertIdentity(norm(I.historical.stage03.record),norm(historical.stage03_record),"Whole preserved original395 stage03");
req(oldStage.status==="PASS"&&oldStage.kind==="audit"&&Object.keys(oldStage.context_after).length===10,"Original full ten-file epoch remains unchanged");
same(oldStage.context_before,oldStage.context_after,"Original395 audit preserves its complete original epoch");
for(const [name,r]of Object.entries(historical.context))U.assertIdentity(norm(oldStage.context_after[name]),norm(r),"Accepted395 exact epoch byte "+name);
same(Object.keys(oldStage.context_after).filter(n=>!own(historical.context,n)).sort(),historical.excluded_uncompiled_paths.slice().sort(),"Only two old uncompiled wrapper texts excluded from the projection");
same(historical.excluded_uncompiled_paths,scope.parent395.excluded_uncompiled_context_paths,"Exact historical exclusions");
for(const [k,role]of [["controller","native_controller"],["scope","native_scope"],["inactive_binding","native_inactive"]])U.assertIdentity(norm(spec.component[k]),FIXED[role],"Frozen host/native selection "+k);
req(spec.component.class_name==="Actual196LastOne"&&spec.component.module_file==="actual196_last1.py"&&scope.targets.length===1&&scope.targets[0].full_statements.length===1&&scope.targets[0].full_statements[0].explicit_arguments===5,"Only the one repaired actual196 full5 endpoint");
same(spec.component.native_counts,scope.counts,"Exact whole native count contract");
req(spec.counts.new_modules===1&&spec.counts.full_endpoints===1&&spec.counts.explicit_arguments===5&&spec.counts.native_stages===3&&spec.counts.success_native_originals===31&&spec.counts.direct_input_files===13,"One full5, three stages,31 originals and13 direct inputs");
req(scope.counts.retained_parent_objects===3&&scope.counts.retained_parent_context_files===8&&scope.counts.initial_context_objects===3&&scope.counts.initial_context_files===10&&scope.counts.final_context_objects===4&&scope.counts.final_context_files===11,"Strict accepted3/8 then3/10 then4/11");
same(scope.prior_native_costs,{attempts:4,wall_seconds:231,cpu_seconds:157},"No reset of original ancestry costs");
same(spec.native_prior_debits,scope.prior_native_costs,"Host and native same prior debit");
same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged cumulative group caps");
same(spec.native_group_caps,scope.native_group_caps,"Host/native exact caps");same(spec.native_limits,scope.limits,"Host/native exact process limits");same(spec.runtime,scope.runtime,"Literal same R95 runtime");
U.assertIdentity(norm(spec.runtime_archive_record),norm(scope.parent395.exact_runtime_zip_record),"Exact retained R95 ZIP");
for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"])req(scope.counts[k]===0,"No duplicate accepted work "+k);
same(Object.keys(nativeTemplate).sort(),spec.component.binding_keys.slice().sort(),"Exact24 native binding keys");
same(scope.host_input_validation_contract.required_fields,spec.host_input_validation_contract.required_fields,"Literal37 host validation fields");
req(spec.component.binding_keys.length===24&&spec.host_input_validation_contract.required_fields.length===37&&spec.source_file_count===33&&spec.source_preflight_count===36&&spec.source_runtime_file_count===37,"Exact source/preflight/runtime and current-input dimensions");
req(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.parent_artifact_id===p.artifact.id&&inactive.controller_git_blob===FIXED.host_source.computed_git_blob&&inactive.spec_git_blob===FIXED.host_spec.computed_git_blob&&inactive.workflow_git_blob===FIXED.host_workflow.computed_git_blob,"Frozen inactive current binding selects exact source and physical parent");
for(const k of ["base_commit","root_host_review","fresh_carrier_clearance"])req(inactive[k]===null,"Frozen future current activation remains NULL "+k);
req(Object.values(spec.future).every(v=>v===null),"Future current execution and output remain NULL in the source");

const e=I.execution;
req(e&&hex40(e.source_commit)&&hex40(e.base_commit)&&safeInt(e.run_id,1)&&safeInt(e.job_id,1)&&e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Explicit genuine current execution");
req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id,"Current last1 execution differs from physical parent399");
const actualPathsObserved=safeAbs(I.runner_temp)&&typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath);
req((I.runner_temp===null||safeAbs(I.runner_temp))&&(I.os_defpath===null||(typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath)))&&(actualPathsObserved||e.terminal_outcome==="FAILURE"),"Original runner paths, or explicit unavailable fields in a failed run");
const jobs=text(I.terminal_jobs,"Whole genuine current terminal jobs");
req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"Sole current terminal job");
const job=jobs.jobs[0];
req(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch&&job.status==="completed"&&["success","failure"].includes(job.conclusion),"Current actual source/run/job/attempt/terminal metadata");
req(e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE")&&job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Expected terminal outcome and exact workflow/display job");
req(Array.isArray(job.steps),"Original current job steps");
const titles={checkout:"Checkout exact isolated sources",source:"Verify exact last1 scope and genuine399 custody authority before any request",native:"Authenticate one current full28 primary and run repaired actual196 full5 only",collect:"Preserve whole399, accepted395 and accepted399 context plus bounded ray binary",upload:"Upload whole full28 primary and repaired actual196 evidence"};
const steps={};
for(const [role,title]of Object.entries(titles)){
 const rows=job.steps.filter(r=>r.name===title);req(rows.length===1,"One current step "+role);steps[role]=rows[0];
}
req(Object.values(steps).every(s=>s.status==="completed"),"All terminal step records completed");
if(e.terminal_outcome==="SUCCESS")req(Object.values(steps).every(s=>s.conclusion==="success"),"All source/native/preservation/upload steps succeeded");
const rootSourceReview=authored(I.root_source_review,"Whole actual Root source review");
req(rootSourceReview.schema==="p196-root179-actual196-last1-complete-source-approval-v1"&&rootSourceReview.status==="ROOT_SOURCE_APPROVED_FOR_SINGLE_ACTIVATION","Literal Root source approval");
same(rootSourceReview.selected,SELECTED,"Root source approval selects this complete frozen source set");
req(rootSourceReview.native_runs===0&&rootSourceReview.original_archive_requests===0,"Source approval precedes native and original intake");
const clearance=authored(I.fresh_clearance,"Whole actual sole-current399 clearance");
req(clearance.schema==="p196-root179-actual196-last1-current399-first-intake-clearance-v1"&&clearance.status==="FRESH_METADATA_CONFIRMED_ORIGINAL399_UNREQUESTED","Literal first-intake clearance");
req(clearance.base_commit===e.base_commit&&clearance.parent_artifact.id===p.artifact.id&&clearance.parent_artifact.bytes===p.artifact.bytes&&clearance.parent_artifact.sha256===p.artifact.sha256,"Clearance exact current399 subject and clean base");
U.assertIdentity(norm(clearance.parent_authority_record),SELECTED.parent_authority,"Clearance final395 runtime authority");
req(clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false,"No prior current399 original request in this continuation");

const activation=text(I.activation,"Whole actual activation original");
same(activation,{...inactive,state:"ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob},"Exact actual activation from inactive clean-base binding");
req(I.activation_delta&&I.activation_delta.source_commit===e.source_commit&&Array.isArray(I.activation_delta.parents),"Explicit Root-derived activation commit observation");
same(I.activation_delta.parents,[e.base_commit],"Exactly one clean-base parent");
const delta=I.activation_delta.changes;
req(Array.isArray(delta)&&delta.length===2&&new Set(delta.map(r=>r.path)).size===2,"Exactly two activation changes");
const activeRow=delta.find(r=>r.path===spec.workflow.active_path),activationRow=delta.find(r=>r.path===spec.workflow.activation_path);
req(activeRow&&activeRow.before===null&&activeRow.after&&activeRow.after.sha===activation.workflow_git_blob,"Add only the exact reviewed workflow");
req(activationRow&&activationRow.before&&activationRow.before.sha===norm(I.fixed.inactive_activation.record).computed_git_blob&&activationRow.after&&activationRow.after.sha===norm(I.activation.record).computed_git_blob,"Replace only the exact inactive activation");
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



const source=marker("ACTUAL196_LAST1_SOURCE"),custody=marker("ACTUAL196_LAST1_CUSTODY"),hostFailure=marker("ACTUAL196_LAST1_HOST_FAILURE"),attemptMarker=marker("ACTUAL196_LAST1_ATTEMPT");
if(source){
 const s=source.value;
 req(s.status==="EXACT_SOURCE_GATE_PASSED"&&s.source_commit===e.source_commit&&s.selected_files===36&&s.selected_files===spec.source_preflight_count&&s.provider_requests===0,"Exact full last1 source closure before intake");
 req(s.new_source_compiles===1&&s.same_object_replays===1&&s.full_audits===1&&s.full_endpoints===1&&s.explicit_arguments===5&&s.planned_accepted_context_objects===3,"One last1 full5 source scope");
 for(const k of ["restored_project_objects","full28_target_objects_installed","accepted_dependency_native_runs","historical_archive_extractions"])req(s[k]===0,"Source preflight before native/copy "+k);
 req(steps.source.conclusion==="success","Original source marker joins the source step");
}
if(hostFailure)req(typeof hostFailure.value.type==="string"&&typeof hostFailure.value.message==="string","Whole genuine host failure diagnostic");
const c=custody?custody.value:null;let completeCustody=false;
if(c){
 req(c.new_native_acceptance===false&&safeInt(c.accepted395_original_context_files)&&c.accepted395_original_context_files<=10&&safeInt(c.accepted399_custody_context_files)&&c.accepted399_custody_context_files<=8,"Reported separate historical and current parent custody dimensions");
 req(typeof c.whole_current_full28_verified==="boolean"&&typeof c.exact_runtime_archive_verified==="boolean","Original custody authentication booleans");
 req(["COMPLETE_OUTPUT_INVENTORY","PARTIAL_OUTPUT_INVENTORY"].includes(c.status)&&safeInt(c.files)&&c.files<=spec.limits.collection_file_limit&&safeInt(c.unverified_files)&&safeInt(c.custody_errors)&&Array.isArray(c.fallback_upload_paths),"Bounded original current custody marker");
 req(norm(c.binding_record).bytes>0&&norm(c.binding_record).bytes<=spec.limits.primary_binding_bytes,"Reported whole output-binding bounded identity");
 if(c.request_counts!==null){same(Object.keys(c.request_counts).sort(),["current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers"],"Exact request counter fields");for(const v of Object.values(c.request_counts))req(safeInt(v)&&v<=1,"At most one current metadata/endpoint/storage request");req(c.request_counts.parent_storage_transfers<=c.request_counts.parent_archive_endpoint_requests,"Storage follows original endpoint");}
 completeCustody=c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.unverified_files===0&&c.custody_errors===0&&empty(c.fallback_upload_paths);
 if(completeCustody)req(steps.collect.conclusion==="success","Complete reported custody joins successful collection");
}

const artifacts=text(I.artifacts_metadata_original,"Whole genuine current artifact metadata");
req(Array.isArray(artifacts.artifacts)&&artifacts.total_count===artifacts.artifacts.length&&artifacts.total_count<=1,"Only current complete primary is possible; no optional output companion");
let primary=null;
if(artifacts.artifacts.length){
 primary=artifacts.artifacts[0];
 req(primary.name==="actual196-last1-after-full28-"+e.run_id+"-"+e.attempt&&safeInt(primary.id,1)&&safeInt(primary.size_in_bytes,1)&&primary.expired===false&&/^sha256:[0-9a-f]{64}$/.test(primary.digest),"Exact observed current primary artifact descriptor");
 req(primary.workflow_run.id===e.run_id&&primary.workflow_run.head_sha===e.source_commit&&primary.workflow_run.head_branch===spec.branch,"Current output artifact source/run/branch");
 req(primary.id!==p.artifact.id,"Current output differs from consumed399 parent");
 req(steps.upload.conclusion==="success"&&I.original_log.body.includes("Artifact ID is "+primary.id)&&I.original_log.body.includes(primary.digest.slice(7)),"Original upload receipt joins current artifact metadata");
}else req(steps.upload.conclusion!=="success","No successful artifact upload is inferred from absent metadata");
const native=text(I.native_decoder,"Whole saved generic native decoder result"),bindings=text(I.binding_decoder,"Whole saved separate binding/input-validation decoder result");
U.assertIdentity(norm(native.original_log),logRecord,"Native extraction uses the same exact original LOG");
U.assertIdentity(norm(bindings.original_log),logRecord,"Binding/copy extraction uses the same exact original LOG");
req(native.schema==="p196-original18-native-raw-decoder-result-v1"&&Array.isArray(native.files)&&native.files.length<=31&&native.file_count===native.files.length,"Literal bounded native extraction index");
req(Array.isArray(native.errors)&&Array.isArray(native.missing_members)&&Array.isArray(native.incomplete_transfers)&&Array.isArray(native.summary_checks),"Complete native extraction diagnostics remain present");
req(native.native_acceptance===false&&native.provider_requests===0&&native.archive_requests===0&&native.native_actions===0,"Native decoder adds no proof/provider/native action");
const expectedNative=[...scope.output_contract.extra_native_members];
for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;expectedNative.push(n+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);}
for(let i=1;i<=3;i++){const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);for(const dir of ["stage-inputs","stage-results"])expectedNative.push(dir+"/"+n+".json");}
req(expectedNative.length===31&&new Set(expectedNative).size===31,"Exactly31 prospective native originals, both compiler bundles");
req(new Set(native.files.map(f=>f.member)).size===native.files.length,"Native extraction-index bijection");
const nativeFiles={},nativeValues={};
for(const file of native.files){
 req(expectedNative.includes(file.member)&&typeof file.base64==="string","Only literal native31 member names with canonical original bytes");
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
const completeNative31=nativeTransportComplete&&native.files.length===31&&expectedNative.every(n=>own(nativeFiles,n));


const exportCfg=spec.host_binding_export;
same(exportCfg.members,["receipts/current-component-binding.json","receipts/host-accepted395-input-validation.json"],"Literal distinct binding/input-validation member roles");
req(bindings.schema==="p196-actual196-last1-host-binding-validation-originals-decoded-v1"&&bindings.source_commit===e.source_commit&&bindings.run_id===e.run_id&&bindings.attempt===1,"Separate binding/input-validation decoder current execution");
req(Array.isArray(bindings.files)&&bindings.files.length<=2&&new Set(bindings.files.map(f=>f.member)).size===bindings.files.length&&Array.isArray(bindings.incomplete)&&bindings.incomplete.length<=2&&Array.isArray(bindings.reports)&&bindings.reports.length<=1,"Complete bounded binding/input-validation extraction diagnostics");
req(bindings.native_raw_members_added===0&&bindings.native_acceptance===false&&bindings.missing_bytes_synthesized===0,"Separate decoder adds no native members, proof or missing bytes");
const bindingFrames=[];
for(const line of lines.map(clean)){
 const m=/^ACTUAL196_LAST1_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT) (\{.*\})$/.exec(line);
 if(m)bindingFrames.push({kind:m[1],line,value:U.parseLosslessJSON(m[2]).value});
}
req(bindings.frame_count===bindingFrames.length&&bindings.frame_bytes===bindingFrames.reduce((n,r)=>n+U.utf8Encode(r.line+"\n").length,0)&&bindings.frame_count<=180&&bindings.frame_bytes<=exportCfg.console_bytes,"Exact bounded original binding/input-validation console frame accounting");
const actualReports=bindingFrames.filter(f=>f.kind==="EXPORT").map(f=>f.value);
same(bindings.reports,actualReports,"Saved separate decoder report is the exact original EXPORT marker");
const originalBindings={};
for(const f of bindings.files){
 const slot=exportCfg.members.indexOf(f.member);
 req(slot>=0&&f.transfer_id===exportCfg.first_transfer_id+slot&&typeof f.body==="string","Exact binding/input-validation transfer slot");
 const bytes=U.utf8Encode(f.body,exportCfg.per_file_bytes),record=U.rawIdentity(bytes);
 U.assertIdentity(record,norm(f.record),"Complete original binding/input-validation bytes "+f.member);
 req(bytes.length>0,"Present binding/input-validation is a whole nonempty JSON original");
 const rows=bindingFrames.filter(r=>r.value.transfer_id===f.transfer_id);
 const begin=rows.filter(r=>r.kind==="BEGIN"),complete=rows.filter(r=>r.kind==="COMPLETE"),chunks=rows.filter(r=>r.kind==="CHUNK");
 req(begin.length===1&&complete.length===1&&rows[0]===begin[0]&&rows[rows.length-1]===complete[0],"Exact ordered present binding/input-validation BEGIN and COMPLETE");
 const b=begin[0].value,z={...complete[0].value};delete z.status;
 same(b,z,"Separate binding/input-validation complete header equals BEGIN");
 req(complete[0].value.status==="COMPLETE_ORIGINAL_BYTES"&&b.schema===exportCfg.schema&&b.member===f.member&&b.source_commit===e.source_commit&&b.run_id===String(e.run_id)&&b.attempt==="1"&&b.native_acceptance_claimed===false,"Original binding/input-validation header current source and string run");
 U.assertIdentity(norm(b.record),record,"Binding/copy original header byte identity");
 req(b.chunk_raw_bytes===exportCfg.chunk_raw_bytes&&b.chunks===Math.ceil(bytes.length/exportCfg.chunk_raw_bytes)&&chunks.length===b.chunks,"Complete exact binding/input-validation chunk count");
 const reconstructed=new Uint8Array(bytes.length);
 for(let j=0;j<chunks.length;j++){
  const v=chunks[j].value;
  req(v.member===f.member&&v.transfer_id===f.transfer_id&&v.index===j&&v.count===b.chunks&&typeof v.base64==="string"&&v.base64.length<=exportCfg.chunk_base64_bytes,"Canonical ordered separate binding/input-validation chunk");
  const chunk=U.decodeCanonicalBase64(v.base64);
  req(chunk.length===Math.min(exportCfg.chunk_raw_bytes,bytes.length-j*exportCfg.chunk_raw_bytes),"Exact separate chunk extent");
  reconstructed.set(chunk,j*exportCfg.chunk_raw_bytes);
 }
 req(U.equalBytes(reconstructed,bytes),"Complete binding/input-validation output joins original console chunks without reserialization");
 originalBindings[f.member]={record,body:f.body,value:U.parseLosslessJSON(f.body).value};
}
req(bindings.raw_bytes===bindings.files.reduce((n,f)=>n+norm(f.record).bytes,0)&&bindings.raw_bytes<=exportCfg.total_original_bytes,"Exact aggregate separate original bytes");
const haveBoth=exportCfg.members.every(n=>own(originalBindings,n));
req(bindings.status===(haveBoth&&bindings.incomplete.length===0?"BOTH_BINDING_AND_INPUT_VALIDATION_ORIGINALS_COMPLETE":"ONLY_GENUINELY_COMPLETE_BINDING_VALIDATION_ORIGINALS_RETURNED"),"Honest complete versus partial binding/input-validation decoder status");
let exportReport=null,exportReportRecord=null,completeBindingExport=false;
if(bindings.reports.length){
 const frame=bindings.reports[0],r=frame.report;
 req(frame.schema===exportCfg.schema&&frame.receipt===exportCfg.receipt&&r&&r.schema===exportCfg.schema,"Literal whole binding/input-validation export report schema and receipt");
 norm(frame.record);exportReportRecord=norm(frame.record);exportReport=r;
 req(r.source_commit===e.source_commit&&r.run_id===String(e.run_id)&&r.attempt==="1","Original exporter current execution strings");
 same(r.caps,exportCfg,"Original exporter retains all literal finite caps");
 req(r.native_acceptance_claimed===false&&r.native_raw_members_added===0&&r.original_bytes_rewritten===0&&r.missing_originals_synthesized===0&&r.provider_requests===0&&r.native_processes===0,"Exporter reports no native members, synthesis, provider or native action");
 req(Array.isArray(r.missing_originals)&&Array.isArray(r.export_errors)&&safeInt(r.raw_original_bytes_read)&&r.raw_original_bytes_read>=bindings.raw_bytes&&r.raw_original_bytes_read<=exportCfg.total_original_bytes,"Original bounded full or partial export accounting");
 req(r.raw_frame_console_bytes===bindingFrames.filter(x=>x.kind!=="EXPORT").reduce((n,x)=>n+U.utf8Encode(x.line+"\n").length,0),"Original exporter reports its pre-EXPORT frame byte total");
 same(Object.keys(r.files).sort(),bindings.files.map(f=>f.member).sort(),"Exporter and decoder exact complete member bijection");
 for(const f of bindings.files)U.assertIdentity(norm(r.files[f.member]),norm(f.record),"Export report exact complete file "+f.member);
 req(r.missing_originals.every(n=>exportCfg.members.includes(n)&&!own(r.files,n))&&new Set(r.missing_originals).size===r.missing_originals.length,"Missing originals remain explicit and never supplied");
 completeBindingExport=haveBoth&&empty(bindings.incomplete)&&empty(r.missing_originals)&&empty(r.export_errors)&&r.status==="BOTH_CURRENT_BINDING_AND_INPUT_VALIDATION_ORIGINALS_EXPORTED";
 if(completeBindingExport)req(r.raw_original_bytes_read===bindings.raw_bytes,"Successful exporter exact raw total");
 else req(r.status==="PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE","Partial original exporter never claims both originals");
}
const currentBinding=originalBindings[exportCfg.members[0]]||null,validationOriginal=originalBindings[exportCfg.members[1]]||null;
const materialization=safeAbs(I.runner_temp)?{
 input_root:I.runner_temp+"/"+spec.paths.inputs_directory,
 runtime_root:I.runner_temp+"/"+spec.paths.runtime_directory,
 whole_current_carrier_custody:I.runner_temp+"/"+spec.paths.output_directory+"/"+spec.paths.archive
}:null;

let currentCarrier=null;
if(currentBinding){
 req(materialization!==null,"Current native binding requires observed runner paths");
 const b=currentBinding.value;currentCarrier=norm(b.current_carrier_record);
 req(currentCarrier.bytes===p.artifact.bytes&&currentCarrier.sha256===p.artifact.sha256,"Current carrier is the physical399 primary, separate from historical395");
 const expected={...nativeTemplate,schema:spec.component.binding_schema,state:spec.component.active_state,supplier_mode:spec.component.supplier_mode,
 controller_record:nativePin(FIXED.native_controller),scope_record:nativePin(FIXED.native_scope),
 source_commit:e.source_commit,base_commit:e.base_commit,run_id:e.run_id,job_id:e.job_id,attempt:1,workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,
 root_input_review:norm(I.root_source_review.record).computed_git_blob,current_host_source_review:norm(I.root_source_review.record).computed_git_blob,
 ...materialization,current_carrier_record:nativePin(currentCarrier),host_input_validation_record:b.host_input_validation_record,
 root_parent_admission_record:nativePin(historical.adoption_record),independent_parent_review_record:nativePin(historical.peer_record),
 provider_requests_by_component:0,accepted_dependency_native_runs:0,current_native_prior_attempts:4};
 same(b,expected,"Exact24-field binding with authorized current execution and physical materialization");
 req(Object.keys(b).length===24,"Exact native binding field count");
 req(norm(b.host_input_validation_record).bytes>0&&norm(b.host_input_validation_record).bytes<=spec.host_binding_export.per_file_bytes,"Current validation is a complete bounded original");
 if(validationOriginal)U.assertIdentity(norm(b.host_input_validation_record),validationOriginal.record,"Current binding selects the complete original validation");
 req(source!==null&&steps.source.conclusion==="success","Native binding follows completed source preflight");
}
if(validationOriginal){
 const r=validationOriginal.value;
 same(Object.keys(r).sort(),spec.host_input_validation_contract.required_fields.slice().sort(),"Exact37 current input-validation fields");
 req(r.schema===spec.host_input_validation_contract.schema&&r.status===spec.host_input_validation_contract.status,"Literal input-validation schema/status");
 same(r.current_execution,Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]])),"Current validation execution");
 same(r.parent_execution,physicalParent,"Physical399 lowercase terminal conclusion stays separate");
 same(r.accepted395_execution,scope.parent395.execution,"Historical mathematical395 execution remains unchanged");
 const carrier=norm(r.current_carrier_record);req(carrier.bytes===p.artifact.bytes&&carrier.sha256===p.artifact.sha256,"Validation current physical399 carrier");
 if(currentCarrier)U.assertIdentity(carrier,currentCarrier,"Binding and input-validation same complete physical carrier");else currentCarrier=carrier;
 for(const [key,pin]of [["primary_binding_record",p.primary_binding_record],["root_parent_admission_record",historical.adoption_record],["root_prefix_review_record",historical.root_prefix_record],["independent_parent_review_record",historical.peer_record],["original_stage03_record",historical.stage03_record],["exact_runtime_zip_record",spec.runtime_archive_record]])U.assertIdentity(norm(r[key]),norm(pin),"Exact input-validation provenance "+key);
 for(const key of ["parent_custody_validation_record","runtime_materialization_record"])req(norm(r[key]).bytes>0&&norm(r[key]).bytes<=spec.limits.small_json_bytes,"Bounded genuine current custody receipt "+key);
 same(r.original_stage03_context,oldStage.context_after,"Complete original395 ten-file epoch preserved losslessly");
 same(Object.fromEntries(Object.entries(r.accepted_context).map(([n,pin])=>[n,norm(pin)])),historical.context,"Exact admitted395 three-object eight-file projection");
 same(r.excluded_uncompiled_context_paths,historical.excluded_uncompiled_paths,"No failed old wrapper object or altered projection");
 req(r.accepted_context_objects===3&&r.accepted_context_files===8&&r.input_file_count===13,"Exact current direct input dimensions");
 req(r.runtime_manifest_sha256===scope.runtime.manifest_sha256&&r.runtime_regular_file_count===scope.runtime.regular_file_count&&r.runtime_regular_file_count===4672,"Exact R95 materialization observations");
 for(const k of ["all_current_carrier_members_authenticated","all_accepted_context_members_authenticated","original_stage03_context_preserved"])req(r[k]===true,"Complete current selection "+k);
 for(const k of ["failed_wrapper_object_installed","full28_native_costs_included","native_acceptance_claimed"])req(r[k]===false,"No extra object, cost or acceptance "+k);
 for(const k of ["full28_target_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","historical_archive_endpoint_requests","provider_requests_by_native_component","native_processes_by_reader"])req(r[k]===0,"Zero historical/rerun operation "+k);
 same(r.ancestry_prior_native_costs,scope.prior_native_costs,"Exact ancestry4/231/157");
}


const RAY_DECODER_SOURCE={"bytes":13002,"computed_git_blob":"a0dca232d3b56002d9dd00fef835efd0cd8cacf4","sha256":"6e70d1c1c45dda93bd118317c3ca8d148b2e19354159e59bb11a3637baa5f63b"},BINDING_DECODER_SOURCE={"bytes":6273,"computed_git_blob":"a13a1027d628436e2c24ef7b6be74045f9343b6c","sha256":"c0dcb637388a7f7ec3096c33c6c851eb6d982c21bf9a33467672bee2f03a7922"};
req(I.decoder_sources&&Object.keys(I.decoder_sources).sort().join(",")==="binding,ray","Exact two separately selected decoder sources");
code(I.decoder_sources.binding,BINDING_DECODER_SOURCE.computed_git_blob,"Frozen Root binding/input-validation decoder");
U.assertIdentity(norm(I.decoder_sources.binding.record),BINDING_DECODER_SOURCE,"Full exact separate binding decoder");
code(I.decoder_sources.ray,RAY_DECODER_SOURCE.computed_git_blob,"Frozen bounded binary ray decoder");
U.assertIdentity(norm(I.decoder_sources.ray.record),RAY_DECODER_SOURCE,"Full exact ray decoder");
const ray=text(I.ray_decoder,"Whole saved separate ray binary decoder result"),rayCfg=spec.ray_binary_export;
req(ray.schema==="p196-accepted399-ray-olean-original-decoder-v1","Exact bounded binary decoder result");
U.assertIdentity(norm(ray.original_log),logRecord,"Ray decoder uses the same whole original LOG");
same(ray.current_execution,Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]])),"Separate ray current execution");
same(ray.parent399_execution,accepted399Execution,"Separate ray original admitted399 execution");
same(ray.parent399_artifact,p.artifact,"Ray parent artifact, distinct from current output");
U.assertIdentity(norm(ray.parent399_root_adoption_record),norm(custody399.root_record),"Ray original parent Root adoption");
U.assertIdentity(norm(ray.parent399_independent_review_record),norm(custody399.peer_record),"Ray original parent independent admission");
req(ray.binary_utf8_decoding_performed===false&&ray.native_raw_members_added===0&&ray.host_binding_members_added===0&&ray.provider_requests===0&&ray.archive_requests===0&&ray.native_actions===0&&ray.mathematical_admission===false&&ray.new_native_acceptance===false&&ray.missing_bytes_synthesized===0&&ray.receipt_body_held===false,"Binary delivery never becomes native proof or a synthesized artifact receipt");
req(Array.isArray(ray.files)&&ray.files.length<=1&&Array.isArray(ray.incomplete)&&ray.incomplete.length<=1&&Array.isArray(ray.reports)&&ray.reports.length<=1&&typeof ray.delivery_complete==="boolean","Bounded complete or genuine partial ray result");
const rayFrames=[];
for(let n=0;n<lines.length;n++){const line=clean(lines[n]);if(!line.startsWith(rayCfg.prefix+"_"))continue;const m=/^ACCEPTED399_RAY_OLEAN_(BEGIN|CHUNK|COMPLETE|EXPORT) (\{.*\})$/.exec(line);req(m!==null,"Strict known ray frame");rayFrames.push({kind:m[1],line_number:n+1,line,value:U.parseLosslessJSON(m[2]).value,frame_bytes:U.utf8Encode(line+"\n").length});}
req(ray.frame_count===rayFrames.length&&ray.frame_count<=53&&ray.frame_bytes===rayFrames.reduce((n,r)=>n+r.frame_bytes,0)&&ray.frame_bytes<=rayCfg.console_byte_cap,"Whole original binary frame count and byte bound");
same(ray.frames,rayFrames.map(({kind,line_number,frame_bytes})=>({kind,line_number,frame_bytes})),"Binary decoder original line/size map");
same(ray.reports,rayFrames.filter(f=>f.kind==="EXPORT").map(f=>f.value),"Ray report is the exact original LOG marker");
let rayOriginal=null;
if(ray.files.length){
 const f=ray.files[0];req(f.transfer_id===9700000000&&f.member===rayCfg.member&&typeof f.base64==="string","Only the fixed ray binary original");
 const raw=U.decodeCanonicalBase64(f.base64);req(raw.length===602216&&raw.length<=rayCfg.raw_byte_cap,"Exact complete admitted ray bytes");
 U.assertIdentity(U.rawIdentity(raw),norm(f.record),"Canonical complete ray binary transport");U.assertIdentity(norm(f.record),norm(rayCfg.record),"Fixed already-admitted ray Git/SHA/size");
 same(f.current_execution,ray.current_execution,"File current provenance");same(f.parent399_execution,accepted399Execution,"File original parent execution");same(f.parent399_artifact,p.artifact,"File original parent artifact");
 U.assertIdentity(norm(f.parent399_root_adoption_record),norm(custody399.root_record),"File parent adoption");U.assertIdentity(norm(f.parent399_independent_review_record),norm(custody399.peer_record),"File parent independent admission");
 const begins=rayFrames.filter(f=>f.kind==="BEGIN"),ends=rayFrames.filter(f=>f.kind==="COMPLETE"),chunks=rayFrames.filter(f=>f.kind==="CHUNK");
 req(begins.length===1&&ends.length===1&&chunks.length===50&&rayFrames[0]===begins[0]&&ends[0].line_number>chunks[49].line_number,"Exact original ordered binary transfer");
 const b=begins[0].value,z={...ends[0].value};delete z.status;same(b,z,"Ray complete header equals original BEGIN");
 req(ends[0].value.status==="COMPLETE_AUTHENTICATED_ACCEPTED_RAY_OLEAN_BYTES"&&b.schema===rayCfg.schema&&b.transfer_id===rayCfg.transfer_id&&b.member===rayCfg.member&&b.chunks===50&&b.chunk_raw_bytes===12288&&b.native_raw_members_added===0&&b.new_native_acceptance===false,"Exact original ray header");
 req(b.source_commit===e.source_commit&&b.run_id===String(e.run_id)&&b.attempt==="1","Ray environment-string current header");
 same(b.current_execution,ray.current_execution,"Ray header complete current execution");same(b.parent399_execution,accepted399Execution,"Ray header parent execution");same(b.parent399_artifact,p.artifact,"Ray header parent artifact");
 U.assertIdentity(norm(b.record),norm(f.record),"Ray header file identity");U.assertIdentity(norm(b.parent399_root_adoption_record),norm(custody399.root_record),"Ray header Root adoption");U.assertIdentity(norm(b.parent399_independent_review_record),norm(custody399.peer_record),"Ray header peer");U.assertIdentity(norm(b.custody_receipt_record),norm(f.custody_receipt_record),"Ray header reported genuine custody receipt");
 let offset=0;
 for(let j=0;j<50;j++){const v=chunks[j].value;req(v.transfer_id===rayCfg.transfer_id&&v.member===rayCfg.member&&v.index===j&&v.count===50&&typeof v.base64==="string"&&v.base64.length<=16384,"Exact ordered ray chunk "+j);const part=U.decodeCanonicalBase64(v.base64);req(part.length===Math.min(12288,raw.length-offset)&&U.equalBytes(part,raw.slice(offset,offset+part.length)),"Exact ray chunk bytes "+j);offset+=part.length;}
 req(offset===raw.length&&ray.raw_bytes===602216&&ray.received_chunk_bytes===602216&&ray.received_chunks===50,"Complete binary original byte and chunk totals");
 rayOriginal=f;
}else req(ray.raw_bytes===0,"No missing binary bytes are returned");
let rayComplete=false;
if(ray.reports.length){
 const frame=ray.reports[0],r=frame.report;
 req(frame.schema===rayCfg.schema&&frame.receipt===rayCfg.receipt&&r&&r.schema===rayCfg.schema,"Exact binary export report schema/member");
 U.assertIdentity(norm(frame.record),norm(ray.export_report_record),"Saved binary exporter reported receipt identity");
 req(r.source_commit===e.source_commit&&r.run_id===String(e.run_id)&&r.attempt==="1","Binary report current environment strings");
 same(r.caps,rayCfg,"Whole literal binary export limits");
 same(r.parent399_execution,accepted399Execution,"Binary report parent execution");same(r.parent399_artifact,p.artifact,"Binary report parent artifact");
 U.assertIdentity(norm(r.parent399_root_adoption_record),norm(custody399.root_record),"Binary report exact Root adoption");
 for(const k of ["native_raw_members_added","host_binding_members_added","accepted_dependency_native_runs","provider_requests","native_processes","original_bytes_rewritten","missing_originals_synthesized"])req(r[k]===0,"Binary report zero operation "+k);
 req(r.new_native_acceptance===false&&Array.isArray(r.missing_originals)&&Array.isArray(r.export_errors),"Binary export is custody only with whole diagnostics");
 req(r.raw_frame_console_bytes===rayFrames.filter(x=>x.kind!=="EXPORT").reduce((n,x)=>n+x.frame_bytes,0),"Original binary report pre-EXPORT byte count");
 same(Object.keys(r.files).sort(),ray.files.map(f=>f.member).sort(),"Binary decoder/report exact member bijection");
 if(rayOriginal){U.assertIdentity(norm(r.files[rayCfg.member]),norm(rayOriginal.record),"Binary report original file");U.assertIdentity(norm(r.custody_receipt_record),norm(rayOriginal.custody_receipt_record),"Binary report same custody provenance");}
 rayComplete=rayOriginal!==null&&empty(ray.incomplete)&&empty(r.missing_originals)&&empty(r.export_errors)&&r.status==="COMPLETE_AUTHENTICATED_ACCEPTED_RAY_OLEAN_BYTES";
 if(rayComplete){same(r.current_execution,ray.current_execution,"Complete binary report actual execution");req(r.raw_original_bytes_read===602216&&r.chunks_sent===50,"Complete binary read/chunk counts");}
}
req(ray.delivery_complete===rayComplete&&ray.status===(rayComplete?"COMPLETE_AUTHENTICATED_ACCEPTED_RAY_OLEAN_BYTES":"ONLY_GENUINE_PRESENT_BINARY_FRAMES_NO_COMPLETE_DELIVERY_CLAIM"),"Honest whole or partial binary delivery status");


const parentNative=nativeValues["accepted395-parent-validation.json"]||null;
const attempt=nativeValues["attempt-result.json"]||null,acceptance=nativeValues["actual196-last1-acceptance.json"]||null;
const successState="ACTUAL196_LAST1_ONE_COMPLETE_FULL5_ENDPOINT_ACCEPTED";
const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved;
if(attempt){
 same(Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,attempt[k]])),Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]])),"Current native attempt genuine execution");
 req(attempt.schema==="p196-actual196-last1-attempt-v1"&&attempt.retained_prefix_native_runs===0&&attempt.provider_requests_by_component===0&&attempt.canonical_ledger_written===false&&attempt.full28_native_costs_included===false,"Whole last1 attempt preserves task and no-rerun boundaries");
 same(attempt.prior_native_costs,scope.prior_native_costs,"Native attempt exact ancestry debit");same(attempt.native_group_caps,scope.native_group_caps,"Native attempt unchanged caps");
 for(const [key,scopeKey]of [["prior_native_history","retry_history"],["current_retry_native_history","retry_history385"],["continuation391_native_history","retry_history391"],["continuation395_native_history","retry_history395"]])same(attempt[key],scope[scopeKey],"Original ancestry history "+key);
 req(attemptMarker!==null,"Present native attempt has an original marker");const am=attemptMarker.value;
 req(am.status===attempt.status&&am.stages===Object.keys(attempt.completed_stage_records).length&&am.retained_prefix_native_runs===0&&am.provider_requests_by_component===0,"Original attempt marker matches the genuine receipt");
 same(am.accepted_fresh_modules,Object.keys(attempt.accepted_fresh_modules).sort(),"Original attempt candidate module set");same(am.failure,attempt.failure,"Original attempt exact failure");
}
if(parentNative){
 req(parentNative.schema==="p196-actual196-last1-accepted395-parent-validation-v1"&&parentNative.status==="ADMITTED395_EIGHT_FILES_THREE_OBJECTS_RESTORED_NO_ACCEPTED_NATIVE_RERUN","Literal native accepted395 restoration original");
 same(parentNative.parent_execution,scope.parent395.execution,"Native mathematical parent395");same(parentNative.current_physical_parent_execution,physicalParent,"Native separate physical399 provenance");
 same(parentNative.original_stage03_context,oldStage.context_after,"Native original ten-file epoch lossless");
 req(parentNative.new_source_audit_files===2&&Object.keys(parentNative.initial_context_records).length===10&&parentNative.failed_wrapper_object_installed===false&&parentNative.full28_native_costs_included===false,"Native accepted395 restoration and two new texts only");
 if(validationOriginal)U.assertIdentity(norm(parentNative.current_input_validation_record),validationOriginal.record,"Native restoration joins complete current host validation");
 if(currentCarrier)U.assertIdentity(norm(parentNative.current_carrier_record),currentCarrier,"Native restoration joins current physical carrier");
}
if(acceptance){
 req(acceptance.schema==="p196-actual196-last1-scoped-acceptance-v1"&&acceptance.status===successState,"Literal only-actual196 candidate original");
 same(Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,acceptance[k]])),Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]])),"Native candidate exact current execution");
 req(acceptance.fresh_module_count===1&&acceptance.fresh_full_endpoint_count===1&&acceptance.fresh_explicit_arguments===5&&acceptance.retained_parent_objects===3&&acceptance.retained_parent_context_files===8&&acceptance.final_context_objects===4&&acceptance.final_context_files===11&&acceptance.full28_native_costs_included===false,"Only repaired actual196 full5 candidate and literal strict context");
 same(acceptance.prior_native_costs,scope.prior_native_costs,"Candidate original ancestry debit");same(acceptance.native_group_caps,scope.native_group_caps,"Candidate exact1200 group caps");
 if(validationOriginal)U.assertIdentity(norm(acceptance.current_input_validation_record),validationOriginal.record,"Candidate exact host-validation original");
 if(currentCarrier)U.assertIdentity(norm(acceptance.whole_current_carrier),currentCarrier,"Candidate same physical parent399");
}
const fullHostCandidate=e.terminal_outcome==="SUCCESS";
if(fullHostCandidate){
 req(source!==null&&hostFailure===null&&completeCustody&&c.whole_current_full28_verified===true&&c.exact_runtime_archive_verified===true,"Successful complete physical399 custody");
 same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"One sole current399 acquisition");
 req(c.accepted395_original_context_files===10&&c.accepted399_custody_context_files===8,"Both complete historical and admitted399 external custody snapshots");
 req(primary!==null&&nativeReady&&completeNative31&&parentNative!==null&&acceptance!==null&&attempt!==null,"Successful last1 requires whole31+2 originals and current primary");
 req(attempt.status===successState&&attempt.failure===null&&attempt.completed_prefix_requires_separate_root_and_peer_admission===false&&Object.keys(attempt.accepted_fresh_modules).length===1&&Object.keys(attempt.completed_stage_records).length===3&&empty(attempt.raw_export_errors),"Successful one-module three-stage candidate has no raw-export error");
 req(rayComplete,"Successful whole custody includes requested exact admitted ray binary delivery");
}
const bridge=nativeReady?{
 host_controller_record:SELECTED.host_source,host_run_binding_record:norm(I.activation.record),original_job_log_record:logRecord,
 decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),
 host_source_review:norm(I.root_source_review.record).computed_git_blob,host_actual_output_review:null,
 source_commit:e.source_commit,base_commit:e.base_commit,run_id:e.run_id,job_id:e.job_id,attempt:e.attempt,terminal_outcome:e.terminal_outcome,
 workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,os_defpath:I.os_defpath,runner_temp:I.runner_temp,
 component_binding_original:{record:currentBinding.record,body:currentBinding.body},
 host_input_validation_original:{record:validationOriginal.record,body:validationOriginal.body},
 current_carrier_expected:currentCarrier,materialization_paths:materialization,
 raw_file_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record]))
}:null;
return{
 schema:"p196-actual196-last1-after-full28-actual-host-review-v1",
 status:fullHostCandidate?"MATCHED_CURRENT_ACTUAL196_LAST1_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
 checks,execution:e,selected:SELECTED,
 root_source_review_record:norm(I.root_source_review.record),fresh_clearance_record:norm(I.fresh_clearance.record),
 original_job_log_record:logRecord,original_log_acquisition_requests:I.original_log_acquisition_requests,
 terminal_jobs_record:norm(I.terminal_jobs.record),artifact_metadata_record:norm(I.artifacts_metadata_original.record),
 decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),ray_decoder_record:norm(I.ray_decoder.record),
 decoder_source_records:{binding:BINDING_DECODER_SOURCE,ray:RAY_DECODER_SOURCE},
 source_marker:source,custody_marker:custody,host_failure_marker:hostFailure,native_attempt_marker:attemptMarker,
 native_raw_count:native.files.length,expected_success_native_raw_count:31,complete_native31:completeNative31,
 native_raw_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record])),
 separate_original_count:bindings.files.length,separate_original_records:Object.fromEntries(Object.entries(originalBindings).map(([n,r])=>[n,r.record])),
 complete_binding_validation_export:completeBindingExport,separate_export_report:exportReport,separate_export_report_record:exportReportRecord,
 native_attempt_record:nativeFiles["attempt-result.json"]?.record||null,native_candidate_acceptance_record:nativeFiles["actual196-last1-acceptance.json"]?.record||null,
 current_primary_artifact:primary?{id:primary.id,name:primary.name,bytes:primary.size_in_bytes,sha256:primary.digest.slice(7)}:null,
 current_complete_binding_record:c?norm(c.binding_record):null,complete_custody:completeCustody,
 whole_current_full28_verified:c?c.whole_current_full28_verified:false,exact_runtime_archive_verified:c?c.exact_runtime_archive_verified:false,
 mathematical_parent395:{execution:scope.parent395.execution,root_adoption_record:FIXED.accepted395_authority,independent_review_record:norm(historical.peer_record),original_stage03_record:norm(historical.stage03_record),accepted_context:historical.context,original_context_files:10,accepted_objects:3,accepted_files:8},
 physical_parent399:{execution:physicalParent,artifact:p.artifact,primary_binding_record:p.primary_binding_record,root_adoption_record:FIXED.parent_authority,independent_review_record:custody399.peer_record},
 current399_context_custody:{reported_complete_files:c?c.accepted399_custody_context_files:0,root_adoption_record:custody399.root_record,independent_review_record:custody399.peer_record,context:custody399.context,native_objects_installed_into_last1:0,payload_bodies_read_by_this_verifier:false},
 charged_prior_native_costs:scope.prior_native_costs,full28_native_costs_included:false,
 ray_binary_delivery:{complete:rayComplete,decoder_record:norm(I.ray_decoder.record),object:rayOriginal,export_report_record:ray.export_report_record,additional_native_members:0,additional_binding_members:0,new_mathematical_credit:0},
 native_verifier_ready:nativeReady,native_input_bridge:bridge,
 current_output_archive_body_requests:0,current_output_archive_bodies_held:false,
 artifact_only_records:["artifact-bindings.json","receipts/host-result.json","receipts/current-full28-parent-validation.json","receipts/runtime-materialization.json","receipts/accepted399-context-custody.json","receipts/accepted399-ray-olean-export.json","complete current output archive and fresh actual196 object payload"],
 mathematical_admission:false,current_project_object_admission:false,canonical_replay_key:null,canonical_ledger_entries_added:0,
 actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0,
 qualification:"Whole current LOG and saved original frames authenticate current last1 host provenance. Native31 and separate binding/input-validation2 remain distinct from the binary ray stream. Accepted395 is the only native mathematical input; current399 high/ray context is separate custody. The separate native reader and independent Root admission remain required. No archive-only body, missing byte, current result, measured counter or new mathematical credit is reconstructed.",
 check_count:checks.length
};
}
