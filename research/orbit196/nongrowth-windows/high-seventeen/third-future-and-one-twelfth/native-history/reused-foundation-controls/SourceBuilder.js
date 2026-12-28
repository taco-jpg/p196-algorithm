function buildFoundation222OuterReader(B,U){
 const old=B.donor.body,lines=old.split("\n"),journal=[];
 let body=old;
 const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 function block(a,b,next,label){
  const previous=lines.slice(a-1,b).join("\n"),at=body.indexOf(previous);
  if(at<0||body.indexOf(previous,at+previous.length)>=0)throw Error("Nonunique donor block: "+label);
  const before=id(body);
  body=body.slice(0,at)+next+body.slice(at+previous.length);
  journal.push({label,old_line_start:a,old_line_end:b,position:at,removed:previous,inserted:next,before,after:id(body)});
 }
 const FIXED=Object.fromEntries(Object.entries(B.fixed).map(([k,v])=>[k,v.record]));
 block(1,4,`function verifyFoundation222Reusable177Outer(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error('Foundation222 actual outer: '+m);checks.push(m);};
const FIXED=${JSON.stringify(FIXED)};
const PARENT_REPORTED=${JSON.stringify(B.spec.parent)};`,"exact selected Foundation222 source set and parent");
 const commonFoundation=lines.slice(96,112).join("\n").replaceAll("Foundation177","Foundation222");
 block(43,123,`req(I&&I.schema==="p196-foundation222-reusable177-actual-host-input-v1","Exact Foundation222 actual host input");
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
${commonFoundation}
req(spec.counts.new_modules===2&&spec.counts.full_endpoints===9&&spec.counts.explicit_arguments===222&&spec.counts.native_stages===6&&spec.counts.success_native_originals===49&&spec.counts.direct_input_files===3,"Exact Foundation222 two-module scope");
same(spec.component.native_counts,scope.counts,"Whole native count table");
req(scope.targets.length===2&&scope.infrastructure.length===0,"Two fresh modules, no infrastructure build");
same(scope.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[32,15,19,29,30,20,20],[29,28]],"Exact nine full statement argument counts");
req(scope.targets.every(t=>t.imports.length===1&&t.imports[0]==="P196.Foundations.LychrelDigitSums"),"Both target imports are Foundation only");
req(scope.output_contract.success_raw_members===49&&scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===6&&scope.counts.final_context_objects===3&&scope.counts.final_context_files===8,"Exact49 and strict1/2 to1/6 to3/8");
for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"])req(scope.counts[k]===0,"No duplicated accepted work "+k);
same(Object.fromEntries(["schema","status","required_fields","qualification"].map(k=>[k,spec.foundation_copy_contract[k]])),scope.foundation_copy_contract,"Literal thirty-field Foundation-copy contract");
same(Object.keys(nativeTemplate).sort(),spec.component.binding_keys.slice().sort(),"Exact23-field native binding contract");
req(spec.component.binding_keys.length===23&&spec.foundation_copy_contract.required_fields.length===30&&spec.source_files.length===30&&spec.source_preflight_count===33&&spec.source_runtime_file_count===34,"Exact binding/copy and source closure dimensions");`,"runtime-only failed-parent authority and exact two-module source scope");
 block(126,126,`req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id,"Current Foundation222 execution differs from its reusable177 custody producer");`,"current execution separate from parent");
 block(135,135,`const titles={checkout:"Checkout exact isolated sources",source:"Verify exact two-module scope and reusable compact authority before any request",native:"Authenticate one reusable177 compact and run Foundation222 only",collect:"Verify originals and retire redundant runtime before preserving primary",upload:"Upload whole compact artifact and complete current evidence"};`,"exact five workflow steps without optional new compact");
 block(141,150,`if(e.terminal_outcome==="SUCCESS")req(["checkout","source","native","collect","upload"].every(k=>steps[k].conclusion==="success"),"All required source/native/preservation/primary-upload steps succeeded");
const rootSourceReview=authored(I.root_source_review,"Whole actual Root source review");
req(rootSourceReview.schema==="p196-root179-foundation222-reusable177-complete-source-approval-v1"&&rootSourceReview.status==="ROOT_SOURCE_APPROVED_FOR_SINGLE_ACTIVATION","Literal Root source approval");
same(rootSourceReview.selected,SELECTED,"Root source approval selects this complete frozen source set");
req(rootSourceReview.native_runs===0&&rootSourceReview.original_archive_requests===0,"Source approval precedes native and original intake");
const clearance=authored(I.fresh_clearance,"Whole actual sole-reusable177 clearance");
req(clearance.schema==="p196-root179-foundation222-reusable177-first-intake-clearance-v1"&&clearance.status==="FRESH_METADATA_CONFIRMED_REUSABLE177_UNREQUESTED","Literal first-intake clearance");
req(clearance.base_commit===e.base_commit&&clearance.parent_artifact.id===p.artifact.id&&clearance.parent_artifact.bytes===p.artifact.bytes&&clearance.parent_artifact.sha256===p.artifact.sha256,"Clearance exact reusable177 uploaded wrapper and clean base");
U.assertIdentity(norm(clearance.parent_authority_record),SELECTED.parent_authority,"Clearance exact runtime-only authority");
req(clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false,"No prior uploaded-wrapper request in this continuation");`,"authenticated future Root approval and first-intake clearance");
 block(153,153,`same(activation,{...inactive,state:"ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob},"Exact actual activation from inactive clean-base binding");`,"exact bound activation state");
 block(177,185,`const source=marker("FOUNDATION222_SOURCE"),custody=marker("FOUNDATION222_CUSTODY"),hostFailure=marker("FOUNDATION222_HOST_FAILURE"),attemptMarker=marker("FOUNDATION222_ATTEMPT");
if(source){
 const s=source.value;
 req(s.status==="EXACT_SOURCE_GATE_PASSED"&&s.source_commit===e.source_commit&&s.selected_files===spec.source_preflight_count&&s.provider_requests===0,"Exact whole frozen source closure before intake");
 req(s.new_source_compiles===2&&s.same_object_replays===2&&s.full_audits===2&&s.full_endpoints===9&&s.explicit_arguments===222&&s.planned_accepted_context_objects===1,"Literal Foundation222 two-module source scope");
 for(const k of ["restored_project_objects","other_parent_project_objects_installed","accepted_dependency_native_runs","historical_archive_extractions"])req(s[k]===0,"Preflight before materialization "+k);
 req(steps.source.conclusion==="success","Source marker joins successful source step");
 req(safeInt(s.observed_free_bytes_before_intake)&&s.observed_free_bytes_before_intake>=spec.limits.minimum_free_bytes_before_intake&&s.minimum_free_bytes_before_intake===spec.limits.minimum_free_bytes_before_intake,"Original source marker reports actual free-space gate");
}`,"literal current source and native attempt marker namespaces");
 block(190,191,` req(c.parent_target_native_admission===false&&c.inner_archive_virtual===true&&c.physical_inner_archive_copies===0,"Current custody reports virtual inner ZIP and no parent target admission");
 req(typeof c.whole_current_compact_verified==="boolean"&&typeof c.reusable177_parent_authenticated==="boolean"&&typeof c.exact_runtime_archive_verified==="boolean","Original custody authentication flags are explicit booleans");
 if(c.reusable177_parent_authenticated)req(c.whole_current_compact_verified===true&&c.exact_runtime_archive_verified===true,"Authenticated parent requires preserved wrapper and exact runtime");`,"literal reusable-parent custody booleans");
 block(203,251,`const artifacts=text(I.artifacts_metadata_original,"Whole genuine current artifact metadata");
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
else req(steps.upload.conclusion!=="success","No successful primary upload inferred from absent metadata");`,"single current primary; donor optional compact output removed");
 block(255,280,lines.slice(254,280).join("\n").replaceAll("<=121","<=49").replaceAll("i<=18","i<=6").replaceAll("===121","===49").replaceAll("Exactly121","Exactly49").replaceAll("native121","native49").replaceAll("completeNative121","completeNative49"),"native49 exact membership with unchanged raw authentication");
 block(285,285,lines[284].replace("p196-foundation177-relaxed-witness-host-binding-copy-originals-decoded-v1","p196-foundation222-host-binding-copy-originals-decoded-v1"),"selected separate decoder result schema");
 block(290,290,lines[289].replace("FOUNDATION177_HOST_BINDING","FOUNDATION222_HOST_BINDING"),"separate original LOG frame prefix");
 block(354,354,lines[353].replace("Whole current403 matches the selected primary","Whole current reusable177 wrapper matches the selected transport"),"physical wrapper current binding label");
 block(376,376,lines[375].replace("Foundation-copy selected whole403 physical identity","Foundation-copy selected reusable177 upload-wrapper physical identity"),"physical wrapper current copy label");
 block(387,431,`const parentNative=nativeValues["foundation222-foundation-validation.json"]||null;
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
}`,"Foundation222 attempt/validation/acceptance and strict success versus diagnostic failure");
 block(445,475,`return {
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
};`,"explicit runtime-only parent/output result and unchanged typed22 bridge");
 Function(body+";return verifyFoundation222Reusable177Outer;");
 let reconstructed=body;
 for(const s of journal.slice().reverse()){
  if(reconstructed.slice(s.position,s.position+s.inserted.length)!==s.inserted)throw Error("Inverse mismatch "+s.label);
  reconstructed=reconstructed.slice(0,s.position)+s.removed+reconstructed.slice(s.position+s.inserted.length);
 }
 if(reconstructed!==old)throw Error("Donor reconstruction mismatch");
 return {body,record:id(body),journal,syntax_constructed:true,actual_invocations:0};
}
