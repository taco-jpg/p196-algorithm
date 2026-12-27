function verifyFoundationHighRay28Current395Outer(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error('High14/ray14 actual outer: '+m);checks.push(m);};
const FIXED={"host_source":{"bytes":93449,"computed_git_blob":"370b1217e3700efbd092e22e9d20400907122165","sha256":"12349a218ae4e31bb3fae37957d9474095950aff6d06f8f01fd5013983838832"},"host_spec":{"bytes":40338,"computed_git_blob":"8c8e9c1559b234d56fe4bebdcef3ac72221f2968","sha256":"132db1ea138058abb1f8911b6f2d347340a984dbe69127d628d8db1e19931fbb"},"host_workflow":{"bytes":3222,"computed_git_blob":"f5350f5f923f00c4ad9d61b28b7c0aeb9a3f4cb7","sha256":"7130b40768fa160e387db8666cfbda6900465ad9b515ccaf83f6945da2f176cc"},"inactive_activation":{"bytes":808,"computed_git_blob":"dc41e1ade06fa2ba96cc1b8c63737431e4622d93","sha256":"b14c4774422506bd342f3f8d90c595bc2d00cee459ceaa0a8d68d8f615275042"},"native_controller":{"bytes":37901,"computed_git_blob":"97d26360f6dff4a2b0aa0c25a5feabac55300c01","sha256":"edfd379136cdab89687b399dfaafb8265ec95595ce4f75034deb4b28500e89d3"},"native_scope":{"bytes":31942,"computed_git_blob":"29da16565a641849f1e1d11c101d4722abe45d04","sha256":"aa24b72cd67b3f134a9e37978b376d3e684f1998078cc2c609100fff85e73b14"},"native_inactive":{"bytes":1259,"computed_git_blob":"8426941efc7459f40fd5f9c1f4159f53be9ec0d2","sha256":"64f07e35ab22fbd7cdcbceaad6156048001333dcd1a6595fee02f257b4b4da1c"},"parent_authority":{"bytes":28876,"computed_git_blob":"8413018e368d9c2ec3210c096802906d55b34f51","sha256":"ea90b3dab7612c4db2045d7b100d9b1ebe93a7e3db283de12b2966f4b4ee576e"},"foundation_authority":{"bytes":5695,"computed_git_blob":"13e2d761d4eebec5942198e0fe67983e635ff06e","sha256":"f2653762a2bab5d732ec563d890332bce9e9b42e0eb9ffca5942e5a33e8b7da3"}};
const PARENT_REPORTED={"execution":{"source_commit":"272c83055083a19e0302ecfdd218ac70cd1200e1","base_commit":"be86617ba671ac9cda272478a66f5ad9c30fbb6a","run_id":52152918145,"job_id":161267797124,"attempt":1,"terminal_conclusion":"failure"},"artifact":{"id":17993477506,"bytes":3057620359,"sha256":"4ff88529316eb53d8c3073a6fcde9a21dba6c52abd4ff72b2776ded1a62239b8"},"artifact_name":"critical-ancestry-remaining2-current391-52152918145-1","payload_files":389,"regular_files":390,"primary_binding_record":{"bytes":104884,"computed_git_blob":"3235b87707e40654b12a420790de572801a1b363","sha256":"31a218b2e4d79f36b1d14c96ade7e042759f9e1f57a1f8b45ac1e1ee226773b9"},"activation_record":{"bytes":1006,"computed_git_blob":"3ccd27e94f117c4cac4b3962ea78573c36a527a7","sha256":"1a4eaafc05ce6282f3a87e4f07c4169f50624322390940a54ec8b9eb2ccf03d1"},"terminal_jobs_record":{"bytes":2579,"computed_git_blob":"b7034ba94aaf5e053367012b2d254eb3c4a9b05d","sha256":"138ed85daa5b0a41f0dce24c1753b7deb621500ded807efe6d7893f0686523a3"},"artifact_metadata_record":{"bytes":808,"computed_git_blob":"83f3c535d6c82c636cf6c1734efd85fc0eafed6b","sha256":"3371d428f202a3911e3b0588b439e8a471c8005d8817c185141a8c9f4bd65309"},"source_observation_input_record":{"bytes":912456,"computed_git_blob":"0a613d74f29eec9a25aebbe89a0acb531f4bd61b","sha256":"bf53a582bafb88e23f1c6c58928d679429a80134b1daf2264637734b308b9b5f"},"archive_body_held":false,"current_input_validation_record":{"bytes":25579,"computed_git_blob":"9e462551f24292792523e9c5b2a919e12fe6095b","sha256":"9d1ca000a0d926c59609bad51f2153d9febb300838c4b360ca4856188dfb1afa"}};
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


req(I&&I.schema==="p196-foundation-high-ray28-current395-actual-host-input-v1","Exact high14/ray14 actual host input");
same(Object.keys(I.fixed).sort(),Object.keys(FIXED).sort(),"Exact frozen source role set");
for(const [role,pin] of Object.entries(FIXED)){
 code(I.fixed[role],pin.computed_git_blob,"Fixed "+role);
 U.assertIdentity(norm(I.fixed[role].record),pin,"Selected whole source "+role);
}
const SELECTED=FIXED;
const spec=text(I.fixed.host_spec,"Exact parent-bound current395 full28 host specification");
const scope=text(I.fixed.native_scope,"Frozen Foundation-only full28 native scope");
const nativeTemplate=text(I.fixed.native_inactive,"Frozen full28 inactive native binding");
const inactive=text(I.fixed.inactive_activation,"Parent-bound but current-inactive host activation");
const authority=authored(I.fixed.parent_authority,"Whole genuine current395 runtime and external-prefix authority");
const foundationAuthority=authored(I.fixed.foundation_authority,"Historical accepted Foundation pair authority");
const p=spec.parent;
req(spec.schema==="p196-foundation-high-ray28-current395-host-spec-v1"&&spec.state==="ROOT_BOUND_CURRENT395_RUNTIME_FOR_HIGH_RAY28"&&spec.root_authority_source_pending===false&&spec.component_source_files_pending===false,"Exact operative parent and component source gates are bound");
req(authority.schema==="p196-foundation-high-ray28-current395-runtime-authority-v1"&&authority.state==="ROOT_BOUND_GENUINE_CURRENT395_RUNTIME_CUSTODY","Exact final runtime authority applicability");
req(authority.source_preflight_record===null&&authority.host_result_record===null,"Archive-only parent source/result originals have no invented pre-intake identity");
same(authority.current_execution,PARENT_REPORTED.execution,"Exact previously observed failed395 execution");
same(Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion"].map(k=>[k,p[k]])),authority.current_execution,"Current parent execution matches the whole authority");
same(p.artifact,PARENT_REPORTED.artifact,"Exact current395 transport descriptor has only id/bytes/SHA");
same(authority.primary_artifact,{...p.artifact,name:p.artifact_name},"Authority retains the original primary name separately from the transport descriptor");
req(p.artifact_name===PARENT_REPORTED.artifact_name&&authority.primary_artifact_name===p.artifact_name&&p.payload_files===389&&p.regular_files===390&&authority.payload_files===389&&authority.regular_files===390,"Exact reported current395 archive and389+binding inventory");
for(const [key,pin] of [["primary_binding_record",PARENT_REPORTED.primary_binding_record],["original_parent_activation_record",PARENT_REPORTED.activation_record],["terminal_jobs_record",PARENT_REPORTED.terminal_jobs_record],["artifact_metadata_record",PARENT_REPORTED.artifact_metadata_record],["current_input_validation_record",PARENT_REPORTED.current_input_validation_record]])U.assertIdentity(norm(authority[key]),norm(pin),"Whole saved parent observation "+key);
for(const key of ["root_host_custody_review_record","terminal_run_record"])req(norm(authority[key]).bytes>0,"Complete genuine parent review/metadata identity "+key);
U.assertIdentity(norm(p.runtime_authority_record),FIXED.parent_authority,"Operative runtime authority role, distinct from historical donor admission roles");
U.assertIdentity(norm(p.primary_binding_record),norm(authority.primary_binding_record),"Exact unheld parent binding identity");
U.assertIdentity(norm(p.activation_record),norm(authority.original_parent_activation_record),"Exact original parent activation");
req(p.archive_body_held===false&&p.binding_body_held===false&&p.native_acceptance_required===false,"No pre-intake parent payload or target acceptance is claimed");
req(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.parent_artifact_id===p.artifact.id&&inactive.controller_git_blob===FIXED.host_source.computed_git_blob&&inactive.spec_git_blob===FIXED.host_spec.computed_git_blob&&inactive.workflow_git_blob===FIXED.host_workflow.computed_git_blob,"Exact source-pinned current inactive activation");
for(const key of ["base_commit","root_host_review","fresh_carrier_clearance"])req(inactive[key]===null,"Current activation field remains unbound in the frozen source "+key);
req(Object.values(spec.future).every(v=>v===null),"All future current execution and output identities remain NULL");
const parentPrefix=authority.completed_prefix,pc=spec.parent_context_custody.completed_prefix_contract;
req(parentPrefix&&parentPrefix.status===pc.status,"Parent completed prefix remains separate historical custody");
same(Object.keys(parentPrefix).sort(),pc.required_fields.slice().sort(),"Exact declared completed-prefix authority fields");
req(parentPrefix.accepted_objects===3&&parentPrefix.accepted_files===8&&Object.keys(parentPrefix.accepted_context).length===8&&Object.keys(parentPrefix.accepted_context).filter(n=>n.endsWith(".olean")).length===3,"Historical parent prefix has the exact three-object/eight-file projection");
const parentStage03=text({body:parentPrefix.original_stage03_body,record:parentPrefix.original_stage03_record},"Complete original parent395 stage03 custody record");
req(parentStage03.status==="PASS"&&parentStage03.kind==="audit"&&Object.keys(parentStage03.context_after).length===10,"Original parent ten-file audit epoch remains intact");
for(const [name,pin]of Object.entries(parentPrefix.accepted_context))U.assertIdentity(norm(parentStage03.context_after[name]),norm(pin),"Historical accepted prefix byte projection "+name);
same(Object.keys(parentStage03.context_after).filter(n=>!own(parentPrefix.accepted_context,n)).sort(),parentPrefix.excluded_uncompiled_context_paths.slice().sort(),"Only two uncompiled wrapper texts are excluded from historical accepted projection");
same(parentPrefix.excluded_uncompiled_context_paths.slice().sort(),pc.excluded_uncompiled_context_paths.slice().sort(),"Exact preserved excluded-wrapper path set");
same(parentPrefix.cumulative_native_prior_costs,{attempts:4,wall_seconds:231,cpu_seconds:157},"Past ancestry cumulative cost stays historical and is not charged to new full28");
for(const [key,pin]of [["root_prefix_review_record",pc.root_prefix_review_git],["independent_review_record",pc.independent_review_git],["original_stage03_record",pc.original_stage03_git]])req(norm(parentPrefix[key]).computed_git_blob===pin,"Exact separate historical custody authority "+key);
req(spec.parent_context_custody.installed_into_new_native_context===false&&spec.parent_context_custody.native_admission_claimed===false&&pc.parent_target_objects_installed_into_high_ray28===0,"Parent target custody never widens Foundation-only native input");
same(authority.producer,Object.fromEntries(["host","spec","workflow","source_records"].map(k=>[k,spec.producer[k]])),"Whole past producer source metadata remains literal");
req(spec.producer.source_records[spec.producer.workflow.inactive_path].computed_git_blob==="597eb1ee3ef6c2f24a57fad2b57a96a64bbd84ab","Past workflow identity comes from its source row, distinct from metadata");
req(authority.archive_prefix===p.archive_prefix&&p.archive_prefix===spec.producer.archive_prefix,"Exact current395 logical archive root");
req(authority.native_acceptance_required===false&&authority.parent_target_objects_authorized===0&&authority.historical_archive_extractions===0&&authority.archive_body_previously_held===false&&authority.primary_binding_body_previously_held===false,"Parent runtime authority gives no target admission or prior archive access");
same(authority.exact_runtime_zip_record,spec.runtime_archive_record,"Exact already-retained R95 archive identity");
same(Object.fromEntries(Object.entries(authority.foundation_context).map(([k,v])=>[k,norm(v)])),Object.fromEntries(Object.entries(scope.foundation_context).map(([k,v])=>[k,norm(v)])),"Runtime authority authorizes only the accepted Foundation pair");
for(const [key,role] of [["controller","native_controller"],["scope","native_scope"],["inactive_binding","native_inactive"]])U.assertIdentity(norm(spec.component[key]),FIXED[role],"Host/native source join "+key);
for(const pin of [scope.foundation_authority.record,spec.foundation.authority_record,authority.foundation_authority])U.assertIdentity(norm(pin),FIXED.foundation_authority,"Literal historical Foundation authority");
req(foundationAuthority.schema==="p196-root179-critical-ancestry3-foundation-authority-v1"&&foundationAuthority.status==="EXISTING_ACCEPTED_R95_FOUNDATION_SOURCE_OBJECT_BINDING_NO_CURRENT_COPY","Historical authority schema remains literal without claiming a current copy");
U.assertIdentity(norm(foundationAuthority.source),norm(spec.foundation.source_record),"Exact accepted Foundation source");
U.assertIdentity(norm(foundationAuthority.object),norm(spec.foundation.object_record),"Exact accepted R95 Foundation object");
U.assertIdentity(norm(foundationAuthority.compact_record),norm(spec.foundation.historical_compact_record),"Compact320 is historical identity only");
same(spec.foundation.context,scope.foundation_context,"Host/native strict one-object two-file input");
req(Object.keys(scope.foundation_context).length===2&&Object.keys(scope.foundation_context).filter(n=>n.endsWith(".olean")).length===1,"Only Foundation source/object enters native context");
same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"New full28 group has no prior native debit");
same(spec.native_prior_debits,scope.prior_native_costs,"Host and native prior0");
same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Unchanged finite native group caps");
same(spec.native_group_caps,scope.native_group_caps,"Host and native group caps");
same(spec.native_limits,scope.limits,"Host and native process limits");
same(spec.runtime,scope.runtime,"Host and native exact runtime");
same(foundationAuthority.runtime,scope.runtime,"Historical accepted Foundation has the same exact R95");
U.assertIdentity(norm(spec.runtime_archive_record),norm(scope.exact_runtime_zip_record),"Current direct runtime ZIP matches frozen native requirement");
req(spec.counts.new_modules===2&&spec.counts.full_endpoints===2&&spec.counts.explicit_arguments===28&&spec.counts.native_stages===6&&spec.counts.success_native_originals===49&&spec.counts.direct_input_files===3,"Exact high14/ray14 two full callers and six stages");
same(spec.component.native_counts,scope.counts,"Whole exact native count table");
req(scope.targets.length===2&&scope.infrastructure.length===0&&scope.targets.every(t=>t.full_statements.length===1&&t.full_statements[0].explicit_arguments===14),"Exactly two unchanged full14 endpoints");
req(scope.targets.every(t=>t.imports.length===1&&t.imports[0]==="P196.Foundations.LychrelDigitSums"),"Both target imports are Foundation only");
req(scope.output_contract.success_raw_members===49&&scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===6&&scope.counts.final_context_objects===3&&scope.counts.final_context_files===8,"Exact49 and strict1/2 to1/6 to3/8");
for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"])req(scope.counts[k]===0,"No duplicated accepted work "+k);
same(Object.fromEntries(["schema","status","required_fields","qualification"].map(k=>[k,spec.foundation_copy_contract[k]])),scope.foundation_copy_contract,"Literal thirty-field Foundation-copy contract");
same(Object.keys(nativeTemplate).sort(),spec.component.binding_keys.slice().sort(),"Exact23-field native binding contract");
req(spec.component.binding_keys.length===23&&spec.foundation_copy_contract.required_fields.length===30&&spec.source_files.length===24&&spec.source_preflight_count===27,"Exact binding/copy and source closure dimensions");

const e=I.execution;
req(e&&hex40(e.source_commit)&&hex40(e.base_commit)&&safeInt(e.run_id,1)&&safeInt(e.job_id,1)&&e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Explicit genuine current execution");
req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id,"Current high14/ray14 execution differs from current395 runtime-custody producer");
const actualPathsObserved=safeAbs(I.runner_temp)&&typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath);
req((I.runner_temp===null||safeAbs(I.runner_temp))&&(I.os_defpath===null||(typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath)))&&(actualPathsObserved||e.terminal_outcome==="FAILURE"),"Original runner paths, or explicit unavailable fields in a failed run");
const jobs=text(I.terminal_jobs,"Whole genuine current terminal jobs");
req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"Sole current terminal job");
const job=jobs.jobs[0];
req(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch&&job.status==="completed"&&["success","failure"].includes(job.conclusion),"Current actual source/run/job/attempt/terminal metadata");
req(e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE")&&job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Expected terminal outcome and exact workflow/display job");
req(Array.isArray(job.steps),"Original current job steps");
const titles={checkout:"Checkout exact isolated sources",source:"Verify exact high14 ray14 scope and current395 runtime authority before any request",native:"Authenticate one current395 primary and run high14 and ray14 only",collect:"Preserve whole current395 and complete or partial current originals",upload:"Upload whole current395 primary and high14 ray14 evidence"};
const steps={};
for(const [role,title]of Object.entries(titles)){
 const rows=job.steps.filter(r=>r.name===title);req(rows.length===1,"One current step "+role);steps[role]=rows[0];
}
req(Object.values(steps).every(s=>s.status==="completed"),"All terminal step records completed");
if(e.terminal_outcome==="SUCCESS")req(Object.values(steps).every(s=>s.conclusion==="success"),"All source/native/preservation/upload steps succeeded");
const rootSourceReview=authored(I.root_source_review,"Whole actual Root source review");
req(rootSourceReview.schema==="p196-root179-high-ray28-complete-source-approval-v1"&&rootSourceReview.status==="ROOT_SOURCE_APPROVED_FOR_SINGLE_ACTIVATION","Literal Root source approval");
same(rootSourceReview.selected,SELECTED,"Root source approval selects this complete frozen source set");
req(rootSourceReview.native_runs===0&&rootSourceReview.original_archive_requests===0,"Source approval precedes native and original intake");
const clearance=authored(I.fresh_clearance,"Whole actual sole-current395 clearance");
req(clearance.schema==="p196-root179-high-ray28-current395-first-intake-clearance-v1"&&clearance.status==="FRESH_METADATA_CONFIRMED_ORIGINAL395_UNREQUESTED","Literal first-intake clearance");
req(clearance.base_commit===e.base_commit&&clearance.parent_artifact.id===p.artifact.id&&clearance.parent_artifact.bytes===p.artifact.bytes&&clearance.parent_artifact.sha256===p.artifact.sha256,"Clearance exact current395 subject and clean base");
U.assertIdentity(norm(clearance.parent_authority_record),SELECTED.parent_authority,"Clearance final395 runtime authority");
req(clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false,"No prior current395 original request in this continuation");

const activation=text(I.activation,"Whole actual activation original");
same(activation,{...inactive,state:"ROOT_BOUND_CURRENT395_RUNTIME_FOR_HIGH_RAY28",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob},"Exact actual activation from inactive clean-base binding");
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


const source=marker("HIGH_RAY28_SOURCE"),custody=marker("HIGH_RAY28_CUSTODY"),hostFailure=marker("HIGH_RAY28_HOST_FAILURE"),attemptMarker=marker("FOUNDATION_HIGH_RAY28_ATTEMPT");
if(source){
 const s=source.value;
 req(s.status==="EXACT_SOURCE_GATE_PASSED"&&s.source_commit===e.source_commit&&s.selected_files===spec.source_preflight_count&&s.provider_requests===0,"Exact whole frozen source closure before intake");
 req(s.new_source_compiles===2&&s.same_object_replays===2&&s.full_audits===2&&s.full_endpoints===2&&s.explicit_arguments===28&&s.planned_accepted_context_objects===1,"Literal high14/ray14 source scope");
 for(const k of ["restored_project_objects","other_parent_project_objects_installed","accepted_dependency_native_runs","historical_archive_extractions"])req(s[k]===0,"Preflight before materialization "+k);
 req(steps.source.conclusion==="success","Source marker joins successful source step");
}
if(hostFailure)req(typeof hostFailure.value.type==="string"&&typeof hostFailure.value.message==="string","Whole original host failure diagnostic");
const c=custody?custody.value:null;
let completeCustody=false;
if(c){
 req(c.parent_target_native_admission===false&&safeInt(c.parent_context_custody_files)&&c.parent_context_custody_files<=spec.parent_context_custody.maximum_files,"Preserved parent context remains bounded custody only");
 req(typeof c.whole_current395_verified==="boolean"&&typeof c.exact_runtime_archive_verified==="boolean","Original custody authentication flags are explicit booleans");
 req(["COMPLETE_OUTPUT_INVENTORY","PARTIAL_OUTPUT_INVENTORY"].includes(c.status)&&safeInt(c.files)&&c.files<=spec.limits.collection_file_limit&&safeInt(c.unverified_files)&&safeInt(c.custody_errors)&&Array.isArray(c.fallback_upload_paths)&&c.native_acceptance===false,"Bounded original custody marker");
 req(norm(c.binding_record).bytes>0&&norm(c.binding_record).bytes<=spec.limits.primary_binding_bytes,"Output binding identity is bounded");
 if(c.request_counts!==null){
  same(Object.keys(c.request_counts).sort(),["current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers"],"Exact request counter fields");
  for(const v of Object.values(c.request_counts))req(safeInt(v)&&v<=1,"At most one current metadata/endpoint/storage request");
  req(c.request_counts.parent_storage_transfers<=c.request_counts.parent_archive_endpoint_requests,"Storage follows endpoint request");
 }
 completeCustody=c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.unverified_files===0&&c.custody_errors===0&&empty(c.fallback_upload_paths);
 if(completeCustody)req(steps.collect.conclusion==="success","Complete custody joins successful collection");
}

const artifacts=text(I.artifacts_metadata_original,"Whole genuine current artifact metadata");
req(Array.isArray(artifacts.artifacts)&&artifacts.total_count===artifacts.artifacts.length&&artifacts.total_count<=1,"Only current complete primary is possible; no optional output companion");
let primary=null;
if(artifacts.artifacts.length){
 primary=artifacts.artifacts[0];
 req(primary.name==="foundation-high-ray28-current395-"+e.run_id+"-"+e.attempt&&safeInt(primary.id,1)&&safeInt(primary.size_in_bytes,1)&&primary.expired===false&&/^sha256:[0-9a-f]{64}$/.test(primary.digest),"Exact observed current primary artifact descriptor");
 req(primary.workflow_run.id===e.run_id&&primary.workflow_run.head_sha===e.source_commit&&primary.workflow_run.head_branch===spec.branch,"Current output artifact source/run/branch");
 req(primary.id!==p.artifact.id,"Current output differs from consumed395 parent");
 req(steps.upload.conclusion==="success"&&I.original_log.body.includes("Artifact ID is "+primary.id)&&I.original_log.body.includes(primary.digest.slice(7)),"Original upload receipt joins current artifact metadata");
}else req(steps.upload.conclusion!=="success","No successful artifact upload is inferred from absent metadata");
const native=text(I.native_decoder,"Whole saved generic native decoder result"),bindings=text(I.binding_decoder,"Whole saved separate binding/copy decoder result");
U.assertIdentity(norm(native.original_log),logRecord,"Native extraction uses the same exact original LOG");
U.assertIdentity(norm(bindings.original_log),logRecord,"Binding/copy extraction uses the same exact original LOG");
req(native.schema==="p196-original18-native-raw-decoder-result-v1"&&Array.isArray(native.files)&&native.files.length<=49&&native.file_count===native.files.length,"Literal bounded native extraction index");
req(Array.isArray(native.errors)&&Array.isArray(native.missing_members)&&Array.isArray(native.incomplete_transfers)&&Array.isArray(native.summary_checks),"Complete native extraction diagnostics remain present");
req(native.native_acceptance===false&&native.provider_requests===0&&native.archive_requests===0&&native.native_actions===0,"Native decoder adds no proof/provider/native action");
const expectedNative=[...scope.output_contract.extra_native_members];
for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;expectedNative.push(n+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);}
for(let i=1;i<=6;i++){const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);for(const dir of ["stage-inputs","stage-results"])expectedNative.push(dir+"/"+n+".json");}
req(expectedNative.length===49&&new Set(expectedNative).size===49,"Exactly49 prospective native originals, both compiler bundles");
req(new Set(native.files.map(f=>f.member)).size===native.files.length,"Native extraction-index bijection");
const nativeFiles={},nativeValues={};
for(const file of native.files){
 req(expectedNative.includes(file.member)&&typeof file.base64==="string","Only literal native49 member names with canonical original bytes");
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
const completeNative49=nativeTransportComplete&&native.files.length===49&&expectedNative.every(n=>own(nativeFiles,n));


const exportCfg=spec.host_binding_export;
same(exportCfg.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Literal distinct binding/copy member roles");
req(bindings.schema==="p196-foundation-high-ray28-host-binding-copy-originals-decoded-v1"&&bindings.source_commit===e.source_commit&&bindings.run_id===e.run_id&&bindings.attempt===1,"Separate binding/copy decoder current execution");
req(Array.isArray(bindings.files)&&bindings.files.length<=2&&new Set(bindings.files.map(f=>f.member)).size===bindings.files.length&&Array.isArray(bindings.incomplete)&&bindings.incomplete.length<=2&&Array.isArray(bindings.reports)&&bindings.reports.length<=1,"Complete bounded binding/copy extraction diagnostics");
req(bindings.native_raw_members_added===0&&bindings.native_acceptance===false&&bindings.missing_bytes_synthesized===0,"Separate decoder adds no native members, proof or missing bytes");
const bindingFrames=[];
for(const line of lines.map(clean)){
 const m=/^HIGH_RAY28_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT) (\{.*\})$/.exec(line);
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
 req(materialization!==null,"Current binding requires observed original runner paths");
 const b=currentBinding.value;currentCarrier=norm(b.current_carrier_record);
 req(currentCarrier.bytes===p.artifact.bytes&&currentCarrier.sha256===p.artifact.sha256,"Whole current395 matches the selected primary");
 const expected={...nativeTemplate,schema:spec.component.binding_schema,state:spec.component.active_state,supplier_mode:spec.component.supplier_mode,
  source_commit:e.source_commit,base_commit:e.base_commit,run_id:e.run_id,job_id:e.job_id,attempt:1,
  workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,
  root_input_review:norm(I.root_source_review.record).computed_git_blob,current_host_source_review:norm(I.root_source_review.record).computed_git_blob,
  ...materialization,current_carrier_record:nativePin(currentCarrier),
  foundation_copy_receipt_record:b.foundation_copy_receipt_record,
  provider_requests_by_component:0,accepted_dependency_native_runs:0,current_native_prior_attempts:0};
 same(b,expected,"Exact23-field native binding with only authorized current substitutions");
 req(Object.keys(b).length===23,"Exact current native binding field count");
 req(norm(b.foundation_copy_receipt_record).bytes>0&&norm(b.foundation_copy_receipt_record).bytes<=spec.host_binding_export.per_file_bytes,"Whole Foundation-copy original fits its frozen bound");
 if(copyOriginal)U.assertIdentity(norm(b.foundation_copy_receipt_record),copyOriginal.record,"Native binding joins the exact separate Foundation-copy original");
 req(source!==null&&steps.source.conclusion==="success","Current binding follows exact source preflight");
}
if(copyOriginal){
 const r=copyOriginal.value;
 same(Object.keys(r).sort(),spec.foundation_copy_contract.required_fields.slice().sort(),"Exact30 current Foundation-copy fields");
 req(r.schema===spec.foundation_copy_contract.schema&&r.status===spec.foundation_copy_contract.status,"Exact whole current Foundation-copy schema/status");
 const execution5=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]]));
 same(Object.fromEntries(Object.keys(execution5).map(k=>[k,r[k]])),execution5,"Foundation-copy receipt exact current execution");
 req(r.root_input_review===norm(I.root_source_review.record).computed_git_blob&&r.current_host_source_review===r.root_input_review,"Foundation-copy exact Root source approval");
 const pin=norm(r.current_carrier_record);
 req(pin.bytes===p.artifact.bytes&&pin.sha256===p.artifact.sha256,"Foundation-copy selected whole395 physical identity");
 if(currentCarrier)U.assertIdentity(pin,currentCarrier,"Current binding and copy join the same whole carrier");else currentCarrier=pin;
 U.assertIdentity(norm(r.historical_compact_record),norm(spec.foundation.historical_compact_record),"Historical compact320 identity is preserved without a live authentication claim");
 U.assertIdentity(norm(r.foundation_authority),FIXED.foundation_authority,"Copy retains the existing Foundation authority");
 same(r.copied_files,scope.foundation_context,"Exactly the accepted Foundation source and object copied");
 U.assertIdentity(norm(r.current_runtime_archive_record),norm(scope.exact_runtime_zip_record),"Direct current R95 ZIP exact identity");
 req(r.runtime_manifest_sha256===scope.runtime.manifest_sha256&&r.runtime_regular_file_count===scope.runtime.regular_file_count&&r.runtime_regular_file_count===4672,"Exact current R95 manifest and4672 files");
 for(const key of ["current_carrier_fully_authenticated","current_context_fully_authenticated","current_runtime_fully_authenticated"])req(r[key]===true,"Original current copy authentication "+key);
 req(r.project_objects_installed===1&&r.project_files_installed===2&&r.native_acceptance_claimed===false,"Only one old Foundation pair is copied, with no native acceptance claim");
 for(const key of ["other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","historical_archive_extractions","current_native_prior_attempts"])req(r[key]===0,"No parent target installation, duplicate native work or historical acquisition "+key);
}
const parentNative=nativeValues["foundation-high-ray28-foundation-validation.json"]||null;
const attempt=nativeValues["attempt-result.json"]||null,acceptance=nativeValues["foundation-high-ray28-acceptance.json"]||null;
const successState="HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED";
const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved;
if(attempt){
 const execution5=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]]));
 same(Object.fromEntries(Object.keys(execution5).map(k=>[k,attempt[k]])),execution5,"Current native attempt execution");
 req(attempt.schema==="p196-foundation-high-ray28-attempt-v1"&&attempt.retained_prefix_native_runs===0&&attempt.provider_requests_by_component===0&&attempt.canonical_ledger_written===false,"Whole native attempt exact full28 boundaries");
 same(attempt.prior_native_costs,scope.prior_native_costs,"Whole native attempt exact prior debit");
 same(attempt.native_group_caps,scope.native_group_caps,"Whole native attempt unchanged caps");
 req(attemptMarker!==null,"Present native attempt has original marker");
 const am=attemptMarker.value;
 req(am.status===attempt.status&&am.stages===Object.keys(attempt.completed_stage_records).length&&am.retained_prefix_native_runs===0&&am.provider_requests_by_component===0,"Attempt marker matches original attempt");
 same(am.accepted_fresh_modules,Object.keys(attempt.accepted_fresh_modules).sort(),"Attempt marker complete accepted candidates");
 same(am.failure,attempt.failure,"Attempt marker exact failure");
}
if(parentNative){
 req(parentNative.schema==="p196-foundation-high-ray28-foundation-validation-v1"&&parentNative.status==="EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY","Literal native Foundation-validation original");
 req(parentNative.retained_objects===1&&parentNative.retained_context_files===2&&parentNative.new_source_audit_files===4&&parentNative.other_parent_project_objects_installed===0,"Native validation keeps one Foundation pair and four new texts");
 if(copyOriginal)U.assertIdentity(norm(parentNative.current_copy_receipt_record),copyOriginal.record,"Native validation joins complete current copy original");
 if(currentCarrier)U.assertIdentity(norm(parentNative.current_carrier_record),currentCarrier,"Native validation joins current physical carrier");
}
if(acceptance){
 req(acceptance.schema==="p196-foundation-high-ray28-scoped-acceptance-v1"&&acceptance.status===successState,"Literal current full28 candidate acceptance original");
 same(Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,acceptance[k]])),Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]])),"Native candidate uses current execution");
 req(acceptance.fresh_module_count===2&&acceptance.fresh_full_endpoint_count===2&&acceptance.fresh_explicit_arguments===28,"Candidate exact two full14 endpoints");
 same(acceptance.prior_native_costs,scope.prior_native_costs,"Candidate prior0 is distinct from any parent history");
 same(acceptance.native_group_caps,scope.native_group_caps,"Candidate unchanged1200 group caps");
 if(copyOriginal)U.assertIdentity(norm(acceptance.current_copy_receipt_record),copyOriginal.record,"Candidate joins current whole copy receipt");
 if(currentCarrier)U.assertIdentity(norm(acceptance.whole_current_carrier),currentCarrier,"Candidate joins same physical395 carrier");
}
const fullHostCandidate=e.terminal_outcome==="SUCCESS";
if(fullHostCandidate){
 req(source!==null&&hostFailure===null&&completeCustody&&c.whole_current395_verified===true&&c.exact_runtime_archive_verified===true,"Successful complete current395 custody");
 same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one current395 acquisition");
 req(c.parent_context_custody_files===10,"Successful source requires complete original parent ten-file custody outside native input");
 req(nativeReady&&completeNative49&&parentNative!==null&&acceptance!==null&&attempt!==null,"Successful host requires complete49+2 original evidence");
 req(attempt.status===successState&&attempt.failure===null&&attempt.completed_prefix_requires_separate_root_and_peer_admission===false&&Object.keys(attempt.accepted_fresh_modules).length===2,"Successful whole high14/ray14 candidate");
 req(Object.keys(attempt.completed_stage_records).length===6&&empty(attempt.raw_export_errors),"Complete six stages and no native raw export error");
}


const bridge=nativeReady?{
 host_controller_record:SELECTED.host_source,host_run_binding_record:norm(I.activation.record),original_job_log_record:logRecord,
 decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),
 host_source_review:norm(I.root_source_review.record).computed_git_blob,host_actual_output_review:null,
 source_commit:e.source_commit,base_commit:e.base_commit,run_id:e.run_id,job_id:e.job_id,attempt:e.attempt,terminal_outcome:e.terminal_outcome,
 workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,os_defpath:I.os_defpath,runner_temp:I.runner_temp,
 component_binding_original:{record:currentBinding.record,body:currentBinding.body},
 foundation_copy_original:{record:copyOriginal.record,body:copyOriginal.body},
 current_carrier_expected:currentCarrier,materialization_paths:materialization,
 raw_file_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record]))
}:null;
return {
 schema:"p196-foundation-high-ray28-current395-actual-host-review-v1",
 status:fullHostCandidate?"MATCHED_CURRENT_HIGH_RAY28_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
 checks,execution:e,selected:SELECTED,
 root_source_review_record:norm(I.root_source_review.record),fresh_clearance_record:norm(I.fresh_clearance.record),
 original_job_log_record:logRecord,original_log_acquisition_requests:I.original_log_acquisition_requests,
 terminal_jobs_record:norm(I.terminal_jobs.record),artifact_metadata_record:norm(I.artifacts_metadata_original.record),
 decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),
 source_marker:source,custody_marker:custody,host_failure_marker:hostFailure,native_attempt_marker:attemptMarker,
 native_raw_count:native.files.length,expected_success_native_raw_count:49,complete_native49:completeNative49,
 native_raw_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record])),
 separate_original_count:bindings.files.length,separate_original_records:Object.fromEntries(Object.entries(originalBindings).map(([n,r])=>[n,r.record])),
 complete_binding_copy_export:completeBindingExport,separate_export_report:exportReport,separate_export_report_record:exportReportRecord,
 native_attempt_record:nativeFiles["attempt-result.json"]?.record||null,
 native_candidate_acceptance_record:nativeFiles["foundation-high-ray28-acceptance.json"]?.record||null,
 current_primary_artifact:primary?{id:primary.id,name:primary.name,bytes:primary.size_in_bytes,sha256:primary.digest.slice(7)}:null,
 current_complete_binding_record:c?norm(c.binding_record):null,complete_custody:completeCustody,
 whole_current395_verified:c?c.whole_current395_verified:false,exact_runtime_archive_verified:c?c.exact_runtime_archive_verified:false,
 foundation_context:scope.foundation_context,charged_prior_native_costs:scope.prior_native_costs,
 parent_runtime_authority_record:FIXED.parent_authority,
 parent_completed_prefix_authority:{root_review:parentPrefix.root_prefix_review_record,independent_review:parentPrefix.independent_review_record,original_stage03_record:parentPrefix.original_stage03_record,accepted_context:parentPrefix.accepted_context,accepted_objects:3,accepted_files:8,historical_cumulative_costs:parentPrefix.cumulative_native_prior_costs},
 parent_completed_prefix_objects_installed_into_native:0,parent_completed_prefix_payload_read_by_this_verifier:false,
 native_verifier_ready:nativeReady,native_input_bridge:bridge,
 current_output_archive_body_requests:0,current_output_archive_bodies_held:false,
 artifact_only_records:["artifact-bindings.json","receipts/host-result.json","complete archive and binary object payloads"],
 mathematical_admission:false,current_project_object_admission:false,canonical_replay_key:null,canonical_ledger_entries_added:0,
 actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0,
 qualification:"Only current host provenance and original transport are joined here. The separate full28 native reader and independent admission remain required. Only the accepted Foundation pair enters native input; any parent completed-prefix context is external custody only. Historical compact320 is provenance only. No absent archive-only body, original byte, current execution or measured counter is synthesized.",
 check_count:checks.length
};

}
