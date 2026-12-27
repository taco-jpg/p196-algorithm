function verifyFoundation222Reusable177Outer(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error('Foundation222 actual outer: '+m);checks.push(m);};
const FIXED={"host_source":{"bytes":106999,"computed_git_blob":"8ee1d5ef6734c2a55361901e23b7341f200e04e4","sha256":"1034d0cd2265edd478210b48f57dec3e29cf8789df83b7c8e675bfe020e76480"},"host_spec":{"bytes":54207,"computed_git_blob":"2733d40e46ee17dc91978b5387a24b4ba37a463d","sha256":"1b2afb048e8380250d9e3011e386a765fd6c71c91837117b5df71d8ee779c290"},"host_workflow":{"bytes":3134,"computed_git_blob":"6498958eb88b2d1b1896f75fe943ba27720c7633","sha256":"f0c6e76a5c77dd5d92417d6e021c08b10d43792f4dd2672c149322d3aa2a219f"},"inactive_activation":{"bytes":801,"computed_git_blob":"316549f2fa71d80416fdc6e184a7824f0b1429f8","sha256":"e5fa2c7622c65905f2de3a7f0411b1dd5da9ba2a19e5641c412836a4c18e104e"},"native_controller":{"bytes":43793,"computed_git_blob":"50067bd6c35de6beadc3ed04a071ecc75c6b1fe6","sha256":"512a1e59e1bd9b9342d4df83bb8ab0e4fc3b8036c76e1aabe91ef0569e94c714"},"native_scope":{"bytes":117245,"computed_git_blob":"bf0975316d0cfc0959c9e832cc52e64a631d9669","sha256":"3e5510118093c1decd0ae4b69585dbd611f64c3a7632a3ac4e8b54352bd078e2"},"native_inactive":{"bytes":1245,"computed_git_blob":"c71a4696ffdc502f3244fb5736539d478ae2ab1b","sha256":"3dd43d02a15d17392ed1c7121b1497d282e43e4b2142ca62c4f17bb2b14b7e60"},"parent_authority":{"bytes":5046,"computed_git_blob":"cce2bdcd217dba5c281d00b2c4fb9a8f91b6ba5f","sha256":"d18beaa7b1b2e861a6d9811c972041530be3e5f42ec0ef1100d3c03e34bab46f"},"foundation_authority":{"bytes":5695,"computed_git_blob":"13e2d761d4eebec5942198e0fe67983e635ff06e","sha256":"f2653762a2bab5d732ec563d890332bce9e9b42e0eb9ffca5942e5a33e8b7da3"},"parent_peer":{"bytes":10443,"computed_git_blob":"a9c8860a2accb6bf70fc57c98133b8f1268af609","sha256":"621ebfc49dfd359229a95d43b7bb451fbe82625fbca8fc06008313f5eb4072cc"},"parent_original_authority":{"bytes":5356,"computed_git_blob":"d5859cc839e912ab66d96e0088408d56180ffa9d","sha256":"8c2f384b7f18b182e4d78ac4e71b462adfc65ce4576f5e8094a9321f2f8b3c2b"}};
const PARENT_REPORTED={"source_commit":"5c08bf8f919dd12bba65891002bbec311220dff7","base_commit":"73f785b116691bb17902476c4450cae83824829c","run_id":52176035254,"job_id":161342168130,"attempt":1,"terminal_conclusion":"failure","artifact":{"id":18004760272,"bytes":634719345,"sha256":"fd4dbcb1814da695263cb95f59b4f74372d76a8896c28eb246d10902e124ec89"},"artifact_name":"foundation177-relaxed-witness-reusable-52176035254-1","primary_artifact":{"id":18004635540,"name":"foundation177-relaxed-witness-current403-52176035254-1","bytes":4979243298,"sha256":"4053864e27346da3f43291272d7b0ca06b27c391067809aae7b44d8ff4f6982e"},"creation_record":{"bytes":2440,"computed_git_blob":"f483b6b4cdd7360e4b317149051e479b8a02eba1","sha256":"ed0010686d84895d74ca3e53585ccd406781e3c72c42f3851467537d8cd1d373"},"inner_archive_record":{"bytes":634716605,"computed_git_blob":"1eaefc598b8a28752fc1a66ca1a35651b5b0b5ad","sha256":"7f9a64391ba091981ebf23e20b25132c3e1d1c5aec0a0333538d28a5b7b51ed5"},"compact_binding_record":{"bytes":201602,"computed_git_blob":"c691c80ee1075c1bc0cc152820820dfd61c50d47","sha256":"77fb37d0f06613cc3a663aa3149ba4d48369477bedb5d901d54104c52aab83c3"},"primary_binding_record":{"bytes":203899,"computed_git_blob":"81c9928aa15a35b990342c082b1ed8604be82c5e","sha256":"69b0152780e50dfb4c402eb01345fbc40e77ca87b0ed66c1092a2dd9048a5cbf"},"runtime_retirement_record":{"bytes":1842,"computed_git_blob":"bb04cea059dfaff154392ba47a81c363f3b7515b","sha256":"3541be091d8ce28cce746eb1793fcc90ab7976ddadacfe96ab3bb9c714054514"},"runtime_authority_record":{"bytes":5046,"computed_git_blob":"cce2bdcd217dba5c281d00b2c4fb9a8f91b6ba5f","sha256":"d18beaa7b1b2e861a6d9811c972041530be3e5f42ec0ef1100d3c03e34bab46f"},"runtime_authority_file":"research/checkpoints/serotine90-zero-gap-predecessor/foundation222-reusable177-host/authority/parent-runtime-authority.json","runtime_authority_template_record":{"bytes":1067,"computed_git_blob":"294e21369add866e2a378951fca08d171a7463d0","sha256":"466e8f3c5852938f66f1faefce3bffba1682d0cf1f7f36822b734930645ab735"},"root_custody_review_record":{"bytes":146380,"computed_git_blob":"94e7343af9ac7b869c0a0d4998d61a0752f1e42c","sha256":"05fee3c115fc177a50b09b417baf882ef6b045e7655950de8821a21a42e9a2c8"},"parent_native_adoption_record":null,"archive_body_held":false,"compact_binding_body_held":false,"creation_body_held":false,"native_acceptance_required":false};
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


req(I&&I.schema==="p196-foundation222-reusable177-actual-host-input-v1","Exact Foundation222 actual host input");
same(Object.keys(I.fixed).sort(),Object.keys(FIXED).sort(),"Exact frozen source role set");
for(const [role,pin] of Object.entries(FIXED)){
 code(I.fixed[role],pin.computed_git_blob,"Fixed "+role);
 U.assertIdentity(norm(I.fixed[role].record),pin,"Selected whole source "+role);
}
const SELECTED=FIXED;
const spec=text(I.fixed.host_spec,"Exact bound reusable177 Foundation222 host specification");
const scope=text(I.fixed.native_scope,"Frozen Foundation-only Foundation222 native scope");
const nativeTemplate=text(I.fixed.native_inactive,"Frozen Foundation222 inactive native binding");
const inactive=text(I.fixed.inactive_activation,"Parent-bound but current-inactive host activation");
const authority=authored(I.fixed.parent_authority,"Whole operative reusable177 runtime authority");
const originalAuthority=authored(I.fixed.parent_original_authority,"Whole original reported reusable177 runtime authority");
const parentPeer=authored(I.fixed.parent_peer,"Whole independent reported reusable177 custody review");
const foundationAuthority=authored(I.fixed.foundation_authority,"Historical accepted Foundation pair authority");
const p=spec.parent,byteMap=m=>Object.fromEntries(Object.entries(m).map(([n,r])=>[n,norm(r)]));
req(spec.schema==="p196-foundation222-reusable177-host-spec-v1"&&spec.state==="ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222"&&spec.root_authority_source_pending===false&&spec.component_source_files_pending===false,"Exact operative parent and component source gates are bound");
same(p,PARENT_REPORTED,"Exact reported reusable177 wrapper, virtual inner archive and authority");
req(authority.schema==="p196-root179-foundation177-reusable-compact-runtime-authority-v1"&&authority.status==="ROOT_OBSERVED_USABLE_FOUNDATION177_COMPACT_RUNTIME_ONLY","Exact runtime-only authority, independent of parent native success");
const pastExecution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion"].map(k=>[k,p[k]]));
same(authority.execution,pastExecution,"Exact previously observed parent execution including failure");
req(p.terminal_conclusion==="failure"&&p.native_acceptance_required===false&&p.parent_native_adoption_record===null,"Parent native failure grants only authenticated runtime and existing Foundation reuse");
same(authority.compact_artifact,{...p.artifact,name:p.artifact_name},"Authority selects the uploaded reusable wrapper");
same(authority.primary_artifact,p.primary_artifact,"Historical parent primary remains a distinct unrequested identity");
req(p.artifact.id!==p.primary_artifact.id&&p.artifact.bytes!==p.inner_archive_record.bytes,"Uploaded wrapper, historical primary and inner ZIP retain distinct identities");
U.assertIdentity(norm(p.runtime_authority_record),FIXED.parent_authority,"Exact operative runtime authority");
for(const key of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record","root_custody_review_record"])U.assertIdentity(norm(authority[key]),norm(p[key]),"Exact reported parent custody "+key);
for(const key of ["original_job_log_record","terminal_jobs_record","artifact_metadata_record"])norm(authority[key]);
req(authority.parent_native_adoption_record===null&&p.archive_body_held===false&&p.compact_binding_body_held===false&&p.creation_body_held===false,"No artifact-only body or parent mathematical adoption is invented");
same(authority.qualification,{only_runtime_and_existing_foundation_authorized:true,parent_native_admission_required:false,compact_completed_prefix_is_new_admission:false,archive_body_held:false,compact_binding_body_held:false,creation_body_held:false,current_intake_requests:0,current_native_calls:0},"Operative runtime authority qualifications remain exact");
const omitQualification=x=>Object.fromEntries(Object.entries(x).filter(([k])=>k!=="qualification"));
same(omitQualification(originalAuthority),omitQualification(authority),"Original and operative authority share every genuine non-qualification field");
for(const key of ["only_runtime_and_existing_foundation_authorized","reported_usable_compact_observation_only","physical_wrapper_and_inner_payloads_require_first_intake_authentication","partial_prefix_admission_pending"])req(originalAuthority.qualification[key]===true,"Original runtime-only qualification "+key);
for(const key of ["parent_native_admission_required","compact_completed_prefix_is_new_admission","archive_body_held","compact_binding_body_held","creation_body_held"])req(originalAuthority.qualification[key]===false,"Original absent-body and admission qualification "+key);
req(originalAuthority.qualification.current_whole_output_archive_requests===0&&originalAuthority.qualification.parent_native_result==="FAILURE_AFTER_THREE_REPORTED_COMPLETE_MODULES","Original failure and no-intake report remains preserved");
req(parentPeer.schema==="p196-independent-actual408-runtime-custody-review-v1"&&parentPeer.status==="PASS_INDEPENDENT_REPORTED_USABLE_COMPACT_RUNTIME_AND_EXISTING_FOUNDATION_ONLY","Literal independent runtime-only review");
U.assertIdentity(norm(parentPeer.root_runtime_authority_record),FIXED.parent_original_authority,"Independent review authenticates the original authority before its bounded operative projection");
same(parentPeer.execution,pastExecution,"Independent parent execution is exact");
for(const key of ["compact_artifact","primary_artifact"])same(parentPeer[key],authority[key],"Independent parent artifact "+key);
for(const key of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record","root_custody_review_record","original_job_log_record","terminal_jobs_record","artifact_metadata_record"])U.assertIdentity(norm(parentPeer[key]),norm(authority[key]),"Independent original custody identity "+key);
req(parentPeer.qualification.only_runtime_and_existing_foundation_authorized===true&&parentPeer.qualification.parent_native_admission_required===false&&parentPeer.qualification.compact_completed_prefix_is_new_admission===false&&parentPeer.qualification.whole_member_bijection_verified_by_this_review===false&&parentPeer.qualification.physical_wrapper_inner_archive_binding_runtime_authentication_required_before_first_use===true&&parentPeer.qualification.proof_credit_from_runtime_custody===0,"Independent source observation cannot replace first-intake authentication or grant proof credit");
for(const key of ["archive_body_held","inner_archive_body_held","compact_binding_body_held","primary_binding_body_held","creation_body_held","runtime_retirement_body_held"])req(parentPeer.qualification[key]===false,"Independent reported-only body qualification "+key);
const q=authority.compact_marker_observation;
req(q.schema===spec.producer.compact.creation_schema&&q.status==="CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA"&&q.created===true&&q.usable_compact===true&&q.failure===null,"Only a genuinely reported usable created compact can be the selected parent");
req(q.source_commit===p.source_commit&&q.run_id===String(p.run_id)&&q.attempt==="1"&&q.current_artifact_metadata_binding_pending===true,"Original parent marker environment-string execution remains literal");
for(const key of ["creation_record","archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record"]){const target=key==="archive_record"?"inner_archive_record":key;U.assertIdentity(norm(q[key]),norm(p[target]),"Original parent marker "+key);}
req(q.native_verdict_changed===false&&q.new_mathematical_credit===0&&q.whole_parent_members_selected===0,"Reported reusable compact adds no native credit");
req(q.selected_files===parentPeer.observations.compact_selected_files&&q.selected_payload_bytes===parentPeer.observations.compact_selected_payload_bytes&&q.selected_files>0&&q.selected_files<=spec.producer.compact.max_selected_files&&q.selected_payload_bytes<=spec.producer.compact.max_payload_bytes,"Reported compact selection joins the independent bounded observation");
same(q.selected_completed_prefix_modules,parentPeer.observations.compact_selected_completed_prefix_modules,"Reported worker prefix names remain custody-only observations");
same(parentPeer.copied_Foundation_records,scope.foundation_context,"Independent parent runtime authority names the exact Foundation pair");
same(parentPeer.exact_runtime_contract,scope.runtime,"Independent parent runtime authority uses exact R95");
req(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.parent_artifact_id===p.artifact.id&&inactive.controller_git_blob===FIXED.host_source.computed_git_blob&&inactive.spec_git_blob===FIXED.host_spec.computed_git_blob&&inactive.workflow_git_blob===FIXED.host_workflow.computed_git_blob,"Exact current inactive source identities");
for(const key of ["base_commit","root_host_review","fresh_carrier_clearance"])req(inactive[key]===null,"Current activation field unbound "+key);
req(Object.values(spec.future).every(v=>v===null),"Future current execution and output identities remain NULL");
req(spec.producer.host.computed_git_blob==="2b01ae2396676ca6f81cbc0a60082faaf27a068f"&&spec.producer.spec.computed_git_blob==="9b06559b4d7b416fe9bf0c6257565ff791900e95"&&spec.producer.workflow_record.computed_git_blob==="d26d948daee24c76a4a08a4bddae6e0b7080c257","Literal executed reusable177 writer roles");
req(spec.producer.current_runtime_member==="runtime-cache/exact-r95.zip"&&spec.producer.current_context_prefix==="child/context/"&&spec.producer.source_snapshot_mode==="FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE"&&spec.producer.selected_source_files===47&&Object.keys(spec.producer.source_records).length===47,"Exact parent compact runtime and flattened source snapshot contract");
req(spec.producer.native_acceptance_required===false&&spec.producer.parent_target_objects_installed===0,"No target object from the failed parent enters new native input");
req(spec.compact_intake.wrapper_regular_files===2&&spec.compact_intake.whole_wrapper_copies===1&&spec.compact_intake.inner_archive_virtual===true&&spec.compact_intake.physical_inner_archive_copies===0&&spec.compact_intake.full_inner_inventory_required===true&&spec.compact_intake.unlisted_member_allowed===false&&spec.compact_intake.creation_only_allowed_for_intake===false&&spec.compact_intake.failed_or_omitted_creation_allowed_for_intake===false,"One whole wrapper and virtual fully authenticated inner ZIP; no creation-only intake");
same(spec.compact_intake.wrapper_regular_members,["foundation177-reusable.zip","compact-creation.json"],"Exact two original upload-wrapper member roles");
for(const [key,role] of [["controller","native_controller"],["scope","native_scope"],["inactive_binding","native_inactive"]])U.assertIdentity(norm(spec.component[key]),FIXED[role],"Host/native source join "+key);
for(const pin of [scope.foundation_authority.record,spec.foundation.authority_record])U.assertIdentity(norm(pin),FIXED.foundation_authority,"Literal historical Foundation authority");
req(foundationAuthority.schema==="p196-root179-critical-ancestry3-foundation-authority-v1"&&foundationAuthority.status==="EXISTING_ACCEPTED_R95_FOUNDATION_SOURCE_OBJECT_BINDING_NO_CURRENT_COPY","Historical Foundation authority remains literal without a current-copy claim");
U.assertIdentity(norm(foundationAuthority.source),norm(spec.foundation.source_record),"Accepted Foundation source");
U.assertIdentity(norm(foundationAuthority.object),norm(spec.foundation.object_record),"Accepted R95 Foundation object");
U.assertIdentity(norm(foundationAuthority.compact_record),norm(spec.foundation.historical_compact_record),"Compact320 is historical identity only");
same(spec.foundation.context,scope.foundation_context,"Exact one-object two-file native parent");
req(Object.keys(scope.foundation_context).length===2&&Object.keys(scope.foundation_context).filter(n=>n.endsWith(".olean")).length===1,"Only Foundation source/object enters native context");
same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"New Foundation222 cohort has no prior debit");
same(spec.native_prior_debits,scope.prior_native_costs,"Host/native prior0");
same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Fixed finite native group caps");
same(spec.native_group_caps,scope.native_group_caps,"Host/native group caps");
same(spec.native_limits,scope.limits,"Host/native process limits");
same(spec.runtime,scope.runtime,"Host/native exact R95");
same(foundationAuthority.runtime,scope.runtime,"Historical Foundation exact R95");
U.assertIdentity(norm(spec.runtime_archive_record),norm(scope.exact_runtime_zip_record),"Direct current R95 ZIP exact requirement");
req(spec.counts.new_modules===2&&spec.counts.full_endpoints===9&&spec.counts.explicit_arguments===222&&spec.counts.native_stages===6&&spec.counts.success_native_originals===49&&spec.counts.direct_input_files===3,"Exact Foundation222 two-module scope");
same(spec.component.native_counts,scope.counts,"Whole native count table");
req(scope.targets.length===2&&scope.infrastructure.length===0,"Two fresh modules, no infrastructure build");
same(scope.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[32,15,19,29,30,20,20],[29,28]],"Exact nine full statement argument counts");
req(scope.targets.every(t=>t.imports.length===1&&t.imports[0]==="P196.Foundations.LychrelDigitSums"),"Both target imports are Foundation only");
req(scope.output_contract.success_raw_members===49&&scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===6&&scope.counts.final_context_objects===3&&scope.counts.final_context_files===8,"Exact49 and strict1/2 to1/6 to3/8");
for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"])req(scope.counts[k]===0,"No duplicated accepted work "+k);
same(Object.fromEntries(["schema","status","required_fields","qualification"].map(k=>[k,spec.foundation_copy_contract[k]])),scope.foundation_copy_contract,"Literal thirty-field Foundation-copy contract");
same(Object.keys(nativeTemplate).sort(),spec.component.binding_keys.slice().sort(),"Exact23-field native binding contract");
req(spec.component.binding_keys.length===23&&spec.foundation_copy_contract.required_fields.length===30&&spec.source_files.length===30&&spec.source_preflight_count===33&&spec.source_runtime_file_count===34,"Exact binding/copy and source closure dimensions");
const e=I.execution;
req(e&&hex40(e.source_commit)&&hex40(e.base_commit)&&safeInt(e.run_id,1)&&safeInt(e.job_id,1)&&e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Explicit genuine current execution");
req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id,"Current Foundation222 execution differs from its reusable177 custody producer");
const actualPathsObserved=safeAbs(I.runner_temp)&&typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath);
req((I.runner_temp===null||safeAbs(I.runner_temp))&&(I.os_defpath===null||(typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath)))&&(actualPathsObserved||e.terminal_outcome==="FAILURE"),"Original runner paths, or explicit unavailable fields in a failed run");
const jobs=text(I.terminal_jobs,"Whole genuine current terminal jobs");
req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"Sole current terminal job");
const job=jobs.jobs[0];
req(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch&&job.status==="completed"&&["success","failure"].includes(job.conclusion),"Current actual source/run/job/attempt/terminal metadata");
req(e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE")&&job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Expected terminal outcome and exact workflow/display job");
req(Array.isArray(job.steps),"Original current job steps");
const titles={checkout:"Checkout exact isolated sources",source:"Verify exact two-module scope and reusable compact authority before any request",native:"Authenticate one reusable177 compact and run Foundation222 only",collect:"Verify originals and retire redundant runtime before preserving primary",upload:"Upload whole compact artifact and complete current evidence"};
const steps={};
for(const [role,title]of Object.entries(titles)){
 const rows=job.steps.filter(r=>r.name===title);req(rows.length===1,"One current step "+role);steps[role]=rows[0];
}
req(Object.values(steps).every(s=>s.status==="completed"),"All terminal step records completed");
if(e.terminal_outcome==="SUCCESS")req(["checkout","source","native","collect","upload"].every(k=>steps[k].conclusion==="success"),"All required source/native/preservation/primary-upload steps succeeded");
const rootSourceReview=authored(I.root_source_review,"Whole actual Root source review");
req(rootSourceReview.schema==="p196-root179-foundation222-reusable177-complete-source-approval-v1"&&rootSourceReview.status==="ROOT_SOURCE_APPROVED_FOR_SINGLE_ACTIVATION","Literal Root source approval");
same(rootSourceReview.selected,SELECTED,"Root source approval selects this complete frozen source set");
req(rootSourceReview.native_runs===0&&rootSourceReview.original_archive_requests===0,"Source approval precedes native and original intake");
const clearance=authored(I.fresh_clearance,"Whole actual sole-reusable177 clearance");
req(clearance.schema==="p196-root179-foundation222-reusable177-first-intake-clearance-v1"&&clearance.status==="FRESH_METADATA_CONFIRMED_REUSABLE177_UNREQUESTED","Literal first-intake clearance");
req(clearance.base_commit===e.base_commit&&clearance.parent_artifact.id===p.artifact.id&&clearance.parent_artifact.bytes===p.artifact.bytes&&clearance.parent_artifact.sha256===p.artifact.sha256,"Clearance exact reusable177 uploaded wrapper and clean base");
U.assertIdentity(norm(clearance.parent_authority_record),SELECTED.parent_authority,"Clearance exact runtime-only authority");
req(clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false,"No prior uploaded-wrapper request in this continuation");

const activation=text(I.activation,"Whole actual activation original");
same(activation,{...inactive,state:"ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob},"Exact actual activation from inactive clean-base binding");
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


const source=marker("FOUNDATION222_SOURCE"),custody=marker("FOUNDATION222_CUSTODY"),hostFailure=marker("FOUNDATION222_HOST_FAILURE"),attemptMarker=marker("FOUNDATION222_ATTEMPT");
if(source){
 const s=source.value;
 req(s.status==="EXACT_SOURCE_GATE_PASSED"&&s.source_commit===e.source_commit&&s.selected_files===spec.source_preflight_count&&s.provider_requests===0,"Exact whole frozen source closure before intake");
 req(s.new_source_compiles===2&&s.same_object_replays===2&&s.full_audits===2&&s.full_endpoints===9&&s.explicit_arguments===222&&s.planned_accepted_context_objects===1,"Literal Foundation222 two-module source scope");
 for(const k of ["restored_project_objects","other_parent_project_objects_installed","accepted_dependency_native_runs","historical_archive_extractions"])req(s[k]===0,"Preflight before materialization "+k);
 req(steps.source.conclusion==="success","Source marker joins successful source step");
 req(safeInt(s.observed_free_bytes_before_intake)&&s.observed_free_bytes_before_intake>=spec.limits.minimum_free_bytes_before_intake&&s.minimum_free_bytes_before_intake===spec.limits.minimum_free_bytes_before_intake,"Original source marker reports actual free-space gate");
}
if(hostFailure)req(typeof hostFailure.value.type==="string"&&typeof hostFailure.value.message==="string","Whole original host failure diagnostic");
const c=custody?custody.value:null;
let completeCustody=false;
if(c){
 req(c.parent_target_native_admission===false&&c.inner_archive_virtual===true&&c.physical_inner_archive_copies===0,"Current custody reports virtual inner ZIP and no parent target admission");
 req(typeof c.whole_current_compact_verified==="boolean"&&typeof c.reusable177_parent_authenticated==="boolean"&&typeof c.exact_runtime_archive_verified==="boolean","Original custody authentication flags are explicit booleans");
 if(c.reusable177_parent_authenticated)req(c.whole_current_compact_verified===true&&c.exact_runtime_archive_verified===true,"Authenticated parent requires preserved wrapper and exact runtime");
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
req(Array.isArray(artifacts.artifacts)&&artifacts.total_count===artifacts.artifacts.length&&artifacts.total_count<=1,"Only the single current primary output is defined");
req(new Set(artifacts.artifacts.map(a=>a.id)).size===artifacts.artifacts.length&&new Set(artifacts.artifacts.map(a=>a.name)).size===artifacts.artifacts.length,"Unique original artifact identity and name");
const primaryName="foundation222-reusable177-"+e.run_id+"-"+e.attempt;
let primary=null;
for(const a of artifacts.artifacts){
 req(a.name===primaryName&&safeInt(a.id,1)&&safeInt(a.size_in_bytes,1)&&a.expired===false&&/^sha256:[0-9a-f]{64}$/.test(a.digest),"Exact observed primary output descriptor");
 req(a.workflow_run.id===e.run_id&&a.workflow_run.head_sha===e.source_commit&&a.workflow_run.head_branch===spec.branch&&a.id!==p.artifact.id&&a.id!==p.primary_artifact.id,"Current output exact source/run/branch and distinct from both parent artifact roles");
 req(I.original_log.body.includes("Artifact ID is "+a.id)&&I.original_log.body.includes(a.digest.slice(7)),"Original upload receipt joins artifact metadata");
 primary=a;
}
if(primary)req(steps.upload.conclusion==="success","Primary exists only with successful original upload");
else req(steps.upload.conclusion!=="success","No successful primary upload inferred from absent metadata");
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
req(bindings.schema==="p196-foundation222-host-binding-copy-originals-decoded-v1"&&bindings.source_commit===e.source_commit&&bindings.run_id===e.run_id&&bindings.attempt===1,"Separate binding/copy decoder current execution");
req(Array.isArray(bindings.files)&&bindings.files.length<=2&&new Set(bindings.files.map(f=>f.member)).size===bindings.files.length&&Array.isArray(bindings.incomplete)&&bindings.incomplete.length<=2&&Array.isArray(bindings.reports)&&bindings.reports.length<=1,"Complete bounded binding/copy extraction diagnostics");
req(bindings.native_raw_members_added===0&&bindings.native_acceptance===false&&bindings.missing_bytes_synthesized===0,"Separate decoder adds no native members, proof or missing bytes");
const bindingFrames=[];
for(const line of lines.map(clean)){
 const m=/^FOUNDATION222_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT) (\{.*\})$/.exec(line);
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
 req(currentCarrier.bytes===p.artifact.bytes&&currentCarrier.sha256===p.artifact.sha256,"Whole current reusable177 wrapper matches the selected transport");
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
 req(pin.bytes===p.artifact.bytes&&pin.sha256===p.artifact.sha256,"Foundation-copy selected reusable177 upload-wrapper physical identity");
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
const parentNative=nativeValues["foundation222-foundation-validation.json"]||null;
const attempt=nativeValues["attempt-result.json"]||null,acceptance=nativeValues["foundation222-acceptance.json"]||null;
const successState="FOUNDATION222_NINE_ENDPOINTS_ACCEPTED";
const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved;
if(attempt){
 const execution5=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]]));
 same(Object.fromEntries(Object.keys(execution5).map(k=>[k,attempt[k]])),execution5,"Current native attempt execution");
 req(attempt.schema==="p196-foundation222-attempt-v1"&&attempt.retained_prefix_native_runs===0&&attempt.provider_requests_by_component===0&&attempt.canonical_ledger_written===false,"Whole native attempt exact Foundation222 boundaries");
 req(Array.isArray(attempt.completed_stage_records)&&attempt.accepted_fresh_modules&&typeof attempt.accepted_fresh_modules==="object"&&!Array.isArray(attempt.accepted_fresh_modules),"Literal attempt array and accepted-module map");
 same(attempt.prior_native_costs,scope.prior_native_costs,"Whole native attempt exact prior debit");
 same(attempt.native_group_caps,scope.native_group_caps,"Whole native attempt unchanged caps");
 req(attemptMarker!==null,"Present native attempt has original marker");
 const am=attemptMarker.value;
 req(am.status===attempt.status&&am.stages===Object.keys(attempt.completed_stage_records).length&&am.retained_prefix_native_runs===0&&am.provider_requests_by_component===0,"Attempt marker matches original attempt");
 same(am.accepted_fresh_modules,Object.keys(attempt.accepted_fresh_modules).sort(),"Attempt marker complete accepted candidates");
 same(am.failure,attempt.failure,"Attempt marker exact failure");
}
if(parentNative){
 req(parentNative.schema==="p196-foundation222-foundation-validation-v1"&&parentNative.status==="EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY","Literal native Foundation-validation original");
 req(parentNative.retained_objects===1&&parentNative.retained_context_files===2&&parentNative.new_source_audit_files===4&&parentNative.other_parent_project_objects_installed===0,"Native validation keeps one Foundation pair and four new texts");
 if(copyOriginal)U.assertIdentity(norm(parentNative.current_copy_receipt_record),copyOriginal.record,"Native validation joins complete current copy original");
 if(currentCarrier)U.assertIdentity(norm(parentNative.current_carrier_record),currentCarrier,"Native validation joins current physical carrier");
}
if(acceptance){
 req(acceptance.schema==="p196-foundation222-scoped-acceptance-v1"&&acceptance.status===successState,"Literal current Foundation222 candidate acceptance original");
 same(Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,acceptance[k]])),Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]])),"Native candidate uses current execution");
 req(acceptance.fresh_module_count===2&&acceptance.fresh_full_endpoint_count===9&&acceptance.fresh_explicit_arguments===222,"Candidate exact nine full endpoints with222 explicit arguments");
 same(acceptance.prior_native_costs,scope.prior_native_costs,"Candidate prior0 is distinct from any parent history");
 same(acceptance.native_group_caps,scope.native_group_caps,"Candidate unchanged1200 group caps");
 if(copyOriginal)U.assertIdentity(norm(acceptance.current_copy_receipt_record),copyOriginal.record,"Candidate joins current whole copy receipt");
 if(currentCarrier)U.assertIdentity(norm(acceptance.whole_current_carrier),currentCarrier,"Candidate joins same physical reusable177 wrapper");
}
const fullHostCandidate=e.terminal_outcome==="SUCCESS";
if(fullHostCandidate){
 req(source!==null&&hostFailure===null&&completeCustody&&c.whole_current_compact_verified===true&&c.reusable177_parent_authenticated===true&&c.exact_runtime_archive_verified===true,"Successful complete reusable177 wrapper, inner inventory and runtime custody");
 same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one uploaded reusable177 wrapper acquisition");
 req(c.observed_runtime_retirement!==null&&norm(c.observed_runtime_retirement).bytes>0,"Successful collection reports the original bounded runtime-retirement receipt");
 req(primary!==null&&nativeReady&&completeNative49&&parentNative!==null&&acceptance!==null&&attempt!==null,"Successful host requires its primary and complete49+2 original evidence");
 req(attempt.status===successState&&attempt.failure===null&&attempt.completed_prefix_requires_separate_root_and_peer_admission===false&&Object.keys(attempt.accepted_fresh_modules).length===2,"Successful whole Foundation222 candidate");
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
 schema:"p196-foundation222-reusable177-actual-host-review-v1",
 status:fullHostCandidate?"MATCHED_CURRENT_FOUNDATION222_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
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
 native_candidate_acceptance_record:nativeFiles["foundation222-acceptance.json"]?.record||null,
 current_primary_artifact:primary?{id:primary.id,name:primary.name,bytes:primary.size_in_bytes,sha256:primary.digest.slice(7)}:null,
 current_complete_binding_record:c?norm(c.binding_record):null,complete_custody:completeCustody,
 whole_current_compact_verified:c?c.whole_current_compact_verified:false,
 reusable177_parent_authenticated:c?c.reusable177_parent_authenticated:false,
 exact_runtime_archive_verified:c?c.exact_runtime_archive_verified:false,
 foundation_context:scope.foundation_context,charged_prior_native_costs:scope.prior_native_costs,
 parent_runtime_authority_record:FIXED.parent_authority,
 preserved_parent_custody_authority:{operative:FIXED.parent_authority,original:FIXED.parent_original_authority,peer:FIXED.parent_peer,execution:pastExecution,uploaded_wrapper:authority.compact_artifact,virtual_inner_archive_record:norm(p.inner_archive_record),historical_primary:authority.primary_artifact,reported_creation_record:norm(p.creation_record),reported_compact_binding_record:norm(p.compact_binding_record),reported_primary_binding_record:norm(p.primary_binding_record),parent_native_adoption_record:null,new_mathematical_credit:0},
 inner_archive_virtual:true,physical_inner_archive_copies:0,
 parent_completed_prefix_objects_installed_into_native:0,parent_completed_prefix_payload_read_by_this_verifier:false,
 native_verifier_ready:nativeReady,native_input_bridge:bridge,
 current_optional_compact_defined:false,current_output_archive_body_requests:0,current_output_archive_bodies_held:false,
 artifact_only_records:["artifact-bindings.json","receipts/host-result.json","receipts/reusable177-runtime-validation.json","receipts/runtime-space-plan.json","receipts/runtime-retirement.json","parent177/compact-creation.original.json","parent177/compact-bindings.original.json","parent177/primary-artifact-bindings.original.json","complete archive and binary object payloads"],
 mathematical_admission:false,current_project_object_admission:false,canonical_replay_key:null,canonical_ledger_entries_added:0,
 actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0,
 qualification:"Only current host provenance and original transport are joined here. The literal Foundation222 native reader and independent admission remain required. The parent job failed; its reported usable compact authorizes only exact runtime and the existing Foundation pair after whole-wrapper and virtual-inner authentication. Parent prefix objects are never imported. The uploaded wrapper, virtual inner ZIP and historical primary keep distinct identities. The current output contract has one primary and no optional compact. Artifact-only receipt identities are not complete bodies. No absent original, current execution, measured cost or binary payload is synthesized.",
 check_count:checks.length
};

}
