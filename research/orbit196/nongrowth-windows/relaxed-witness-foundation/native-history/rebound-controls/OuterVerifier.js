function verifyFoundation177RelaxedWitnessCurrent403Outer(I,U){
const checks=[];const req=(v,m)=>{if(!v)throw Error('Foundation177 actual outer: '+m);checks.push(m);};
const FIXED={"host_source":{"bytes":138492,"computed_git_blob":"2b01ae2396676ca6f81cbc0a60082faaf27a068f","sha256":"a4cf271404e4d73c43959c4e6819258f91ea3fdcabdbca7ab3120e1b72ad93a2"},"host_spec":{"bytes":88491,"computed_git_blob":"9b06559b4d7b416fe9bf0c6257565ff791900e95","sha256":"69efc3b31649500e81efda69b4e6e2435df3d59645607503824595d8e97fec31"},"host_workflow":{"bytes":4559,"computed_git_blob":"d26d948daee24c76a4a08a4bddae6e0b7080c257","sha256":"ea6e90ed21f8a442a05bdceaaa4eff8d8a884cceff0d59096757934ca11b5280"},"inactive_activation":{"bytes":841,"computed_git_blob":"0bf371f7a0a9da59ae7ce170f146fc092c03a61f","sha256":"6d5c9faaffd487bab7abd7ff7b5879c1e91202e65e756ca093e490f4fce16dca"},"native_controller":{"bytes":44897,"computed_git_blob":"838fb7e602899c3e2b496f7e866ccf09c5e5774f","sha256":"0f91f19af2f111129dfbcee599f0f3905839aaeb78883971d7c13be7269e49b5"},"native_scope":{"bytes":113566,"computed_git_blob":"3f6d9baed545a434669d22cdf5c7a9120bd1bebd","sha256":"47e3dda8eb169667bd4d6d855c9783257fa95014ee205a1632fe6db733e8ca80"},"native_inactive":{"bytes":1281,"computed_git_blob":"77352204b40ecda1ee3faba765414ac8c6964351","sha256":"ec08302acbb7f210645c5b4c7b2b8153e15e47bdfc06ca6dfa7836e51e5ddd02"},"parent_authority":{"bytes":18266,"computed_git_blob":"0183803f4280766f640254718e7cc52f29d76a85","sha256":"efd8e7f9357578d955db1b299772fa781b38d656070178812de4b221c2f8df51"},"foundation_authority":{"bytes":5695,"computed_git_blob":"13e2d761d4eebec5942198e0fe67983e635ff06e","sha256":"f2653762a2bab5d732ec563d890332bce9e9b42e0eb9ffca5942e5a33e8b7da3"},"parent_peer":{"bytes":18961,"computed_git_blob":"aa77b4b9a52881280cf3d4108a83dcb661d018fa","sha256":"7a37e5e0b4011002a229d66fa1fd8395c8055d1934e12b458d3b1e7f297e1e78"},"parent_reusable":{"bytes":31145,"computed_git_blob":"d33a24a6a1edc1dd84432c6378811f095c3a8ea6","sha256":"34143124de348b1187f7798e10f2d661f007682623dfad21a2e7fc058696b74a"}};
const PARENT_REPORTED={"artifact":{"id":17998747266,"bytes":4330557815,"sha256":"43ecdb13fa134f4a62fea80b67313a8f8a21c586fdc6062aacd4a88daf198acf"},"artifact_name":"actual196-last1-after-full28-52167261281-1","source_commit":"c1b8c5d2e3b79d997aa518f1608477d8a6ac3411","base_commit":"f5dd3670549f1b0ffd8e73c1797faf5edc2ed1b5","run_id":52167261281,"job_id":161313809500,"attempt":1,"terminal_conclusion":"success","archive_prefix":"p196-actual196-last1-after-full28-evidence/","payload_files":581,"regular_files":582,"primary_binding_record":{"bytes":176556,"computed_git_blob":"496cedb5168a8875b61a6630169d295f93e91326","sha256":"b45fb5a3a1d3423df8bfb2efdc6c56eaa3573f4ccfbc4828d1ef776fddfe95bd"},"activation_record":{"bytes":955,"computed_git_blob":"be1860ff0f1a36ddf6eb955ee0b4b3c2fe4fd8cf","sha256":"8a4d12d62a93198e1db95cc472bdf666e6bd84ab4c9967ee4ff88e7ff564e193"},"runtime_authority_file":"research/checkpoints/serotine90-zero-gap-predecessor/foundation177-relaxed-witness-current403-host/authority/current403-root-adoption.original.json","runtime_authority_record":{"bytes":18266,"computed_git_blob":"0183803f4280766f640254718e7cc52f29d76a85","sha256":"efd8e7f9357578d955db1b299772fa781b38d656070178812de4b221c2f8df51"},"independent_review_file":"research/checkpoints/serotine90-zero-gap-predecessor/foundation177-relaxed-witness-current403-host/authority/current403-independent.original.json","independent_review_record":{"bytes":18961,"computed_git_blob":"aa77b4b9a52881280cf3d4108a83dcb661d018fa","sha256":"7a37e5e0b4011002a229d66fa1fd8395c8055d1934e12b458d3b1e7f297e1e78"},"reusable_context_file":"research/checkpoints/serotine90-zero-gap-predecessor/foundation177-relaxed-witness-current403-host/authority/current403-reusable-context.original.json","reusable_context_record":{"bytes":31145,"computed_git_blob":"d33a24a6a1edc1dd84432c6378811f095c3a8ea6","sha256":"34143124de348b1187f7798e10f2d661f007682623dfad21a2e7fc058696b74a"},"archive_body_held":false,"binding_body_held":false,"native_acceptance_required":false,"accepted_parent_context_is_custody_only":true,"original_metadata":{"terminal-run":{"path":"research/checkpoints/serotine90-zero-gap-predecessor/foundation177-relaxed-witness-current403-host/authority/current403-terminal-run.original.json","record":{"bytes":12588,"computed_git_blob":"a714539ddac850a65b66316abc071293300991a7","sha256":"382edd501ad7b5de47d743b8949fb5de2f93a840b3097ba9341b6a4eca99751f"}},"terminal-jobs":{"path":"research/checkpoints/serotine90-zero-gap-predecessor/foundation177-relaxed-witness-current403-host/authority/current403-terminal-jobs.original.json","record":{"bytes":2586,"computed_git_blob":"281c5e5a90d66dd11b3662b3fe40c1b33e1cb60b","sha256":"6ffe39e6fa5e6da75bd7f5f4d1556162019d1ec81bbe5bc3b4eb828a16b70d27"}},"artifact-metadata":{"path":"research/checkpoints/serotine90-zero-gap-predecessor/foundation177-relaxed-witness-current403-host/authority/current403-artifact-metadata.original.json","record":{"bytes":797,"computed_git_blob":"1919a6e0f177b9f4760fbcab5ee381bae6cfb742","sha256":"635d899017b153528f74d439aa069880c60e7ed2bd30c0d7065d1b3ef1c175f0"}},"activation":{"path":"research/checkpoints/serotine90-zero-gap-predecessor/foundation177-relaxed-witness-current403-host/authority/current403-activation.original.json","record":{"bytes":955,"computed_git_blob":"be1860ff0f1a36ddf6eb955ee0b4b3c2fe4fd8cf","sha256":"8a4d12d62a93198e1db95cc472bdf666e6bd84ab4c9967ee4ff88e7ff564e193"}}}};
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


req(I&&I.schema==="p196-foundation177-relaxed-witness-current403-actual-host-input-v1","Exact Foundation177 actual host input");
same(Object.keys(I.fixed).sort(),Object.keys(FIXED).sort(),"Exact frozen source role set");
for(const [role,pin] of Object.entries(FIXED)){
 code(I.fixed[role],pin.computed_git_blob,"Fixed "+role);
 U.assertIdentity(norm(I.fixed[role].record),pin,"Selected whole source "+role);
}
const SELECTED=FIXED;
const spec=text(I.fixed.host_spec,"Exact parent-bound current403 Foundation177 host specification");
const scope=text(I.fixed.native_scope,"Frozen Foundation-only Foundation177 native scope");
const nativeTemplate=text(I.fixed.native_inactive,"Frozen Foundation177 inactive native binding");
const inactive=text(I.fixed.inactive_activation,"Parent-bound but current-inactive host activation");
const authority=authored(I.fixed.parent_authority,"Whole genuine current403 Root adoption");
const parentPeer=authored(I.fixed.parent_peer,"Whole genuine current403 independent review");
const parentReusable=authored(I.fixed.parent_reusable,"Whole genuine current403 reusable-context authority");
const foundationAuthority=authored(I.fixed.foundation_authority,"Historical accepted Foundation pair authority");
const p=spec.parent,byteMap=m=>Object.fromEntries(Object.entries(m).map(([n,r])=>[n,norm(r)]));
req(spec.schema==="p196-foundation177-relaxed-witness-current403-host-spec-v1"&&spec.state==="ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS"&&spec.root_authority_source_pending===false&&spec.component_source_files_pending===false,"Exact operative parent and component source gates are bound");
same(p,PARENT_REPORTED,"Exact already-observed current403 transport, control metadata and source authority");
req(authority.schema==="p196-root179-actual403-final-scoped-native-admission-v1"&&authority.status==="ROOT_AND_INDEPENDENT_ADMISSION_CLOSED_ONE_FULL5_ENDPOINT","Exact final current403 Root authority");
const pastExecution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,p[k]]));
same(authority.execution,{...pastExecution,terminal_outcome:"SUCCESS"},"Exact previously observed successful403 execution");
same(authority.current_output_artifact,{...p.artifact,name:p.artifact_name},"Authority retains exact whole403 primary identity");
U.assertIdentity(norm(authority.current_complete_binding_record),norm(p.primary_binding_record),"Exact reported whole403 primary binding identity");
req(p.payload_files===581&&p.regular_files===582&&p.archive_body_held===false&&p.binding_body_held===false&&p.native_acceptance_required===false&&p.accepted_parent_context_is_custody_only===true,"Current403 whole581+binding inventory is custody, not new native input");
req(authority.current_output_archive_requests===0&&authority.current_output_archive_body_held===false&&authority.native_processes_by_adoption===0&&authority.proof_reruns===0,"Past adoption acquired no current archive or repeated proof");
U.assertIdentity(norm(p.runtime_authority_record),FIXED.parent_authority,"Exact Root403 source authority");
U.assertIdentity(norm(p.independent_review_record),FIXED.parent_peer,"Exact independent403 source authority");
U.assertIdentity(norm(p.reusable_context_record),FIXED.parent_reusable,"Exact reusable403 source authority");
U.assertIdentity(norm(authority.independent_review),FIXED.parent_peer,"Root403 joins original independent review");
U.assertIdentity(norm(authority.reusable_context_record),FIXED.parent_reusable,"Root403 joins original reusable context");
req(parentPeer.schema==="p196-actual403-scoped-independent-acceptance-review-v1"&&parentPeer.status==="INDEPENDENT_ACTUAL403_ONE_COMPLETE_FULL5_ENDPOINT_ACCEPTED_ROOT_ADOPTION_PENDING"&&parentPeer.result.passed===true,"Literal independent403 past acceptance");
same(parentPeer.execution,authority.execution,"Independent403 exact historical execution");
req(parentPeer.result.full_endpoints_accepted===1&&parentPeer.result.explicit_arguments===5&&parentPeer.result.native_originals===31&&parentPeer.result.separate_host_originals===2&&parentPeer.result.accepted_dependencies_rerun===0,"Independent403 exact past full5 acceptance only");
same(parentPeer.custody.current_output_artifact,authority.current_output_artifact,"Independent403 original primary identity");
U.assertIdentity(norm(parentPeer.custody.current_complete_binding_record),norm(p.primary_binding_record),"Independent403 original binding identity");
U.assertIdentity(norm(parentPeer.reusable_context_record),FIXED.parent_reusable,"Independent403 reusable context");
req(parentReusable.schema==="p196-actual403-independent-reusable-context-v1"&&parentReusable.current_artifact_body_held===false&&parentReusable.current_new_olean_body_held===false,"Reusable403 authority truthfully preserves unavailable binary bodies");
same(parentReusable.execution,authority.execution,"Reusable403 exact historical execution");
const accepted403=spec.parent_context_custody.accepted403,accepted399=spec.parent_context_custody.accepted399;
req(authority.accepted_context_objects===4&&authority.accepted_context_files===11&&accepted403.objects===4&&accepted403.files===11&&Object.keys(accepted403.context).length===11,"Exact historical403 four-object eleven-file context");
same(byteMap(authority.accepted_context),byteMap(accepted403.context),"Root403 admitted byte projection remains literal");
same(byteMap(authority.complete_original_final_epoch),byteMap(accepted403.context),"Complete original403 epoch retained separately from current restoration");
same(byteMap(parentReusable.contexts.final.identities),byteMap(accepted403.context),"Reusable403 exact final byte identities");
same(parentReusable.contexts.final.complete_original_final_epoch,authority.complete_original_final_epoch,"Whole historical403 final epoch unchanged");
U.assertIdentity(norm(authority.original_final_stage_record),norm(accepted403.original_final_stage_record),"Historical403 original final audit record");
U.assertIdentity(norm(authority.original_acceptance_record),norm(accepted403.original_acceptance_record),"Historical403 original acceptance record");
req(accepted399.files===8&&accepted399.objects===3&&Object.keys(accepted399.context).length===8&&accepted403.native_objects_installed===0&&accepted399.native_objects_installed===0&&spec.parent_context_custody.new_mathematical_credit===0,"Separate accepted403 and399 contexts never widen Foundation-only input");
for(const [name,record]of Object.entries(scope.foundation_context))U.assertIdentity(norm(accepted403.context[name]),norm(record),"Foundation pair is exact subset of accepted403 "+name);
req(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.parent_artifact_id===p.artifact.id&&inactive.controller_git_blob===FIXED.host_source.computed_git_blob&&inactive.spec_git_blob===FIXED.host_spec.computed_git_blob&&inactive.workflow_git_blob===FIXED.host_workflow.computed_git_blob,"Exact current inactive source identities");
for(const key of ["base_commit","root_host_review","fresh_carrier_clearance"])req(inactive[key]===null,"Current activation field unbound "+key);
req(Object.values(spec.future).every(v=>v===null),"Future current execution and output identities remain NULL");
req(spec.producer.host.computed_git_blob==="4f245468d8a9133b48d14684b5a69be88ba8685f"&&spec.producer.spec.computed_git_blob==="96bb08b38b059c9d605946ce5e5dfeffbe0d7645"&&spec.producer.source_records[spec.producer.workflow.inactive_path].computed_git_blob==="a795ae8eb3c1a55176079ef5f4c513bc1a239e10","Literal executed current403 producer roles");
req(spec.producer.archive_prefix===p.archive_prefix&&spec.producer.current_runtime_member==="runtime-cache/exact-r95.zip"&&spec.producer.current_context_prefix==="child/context/"&&spec.producer.source_snapshot_mode==="FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE"&&spec.producer.selected_source_files===36&&Object.keys(spec.producer.source_records).length===36,"Exact current403 direct runtime/context/source snapshot contract");
req(spec.producer.native_acceptance_required===false&&spec.producer.parent_target_objects_installed===0,"No target objects from current403 enter new native input");
for(const [key,role] of [["controller","native_controller"],["scope","native_scope"],["inactive_binding","native_inactive"]])U.assertIdentity(norm(spec.component[key]),FIXED[role],"Host/native source join "+key);
for(const pin of [scope.foundation_authority.record,spec.foundation.authority_record])U.assertIdentity(norm(pin),FIXED.foundation_authority,"Literal historical Foundation authority");
req(foundationAuthority.schema==="p196-root179-critical-ancestry3-foundation-authority-v1"&&foundationAuthority.status==="EXISTING_ACCEPTED_R95_FOUNDATION_SOURCE_OBJECT_BINDING_NO_CURRENT_COPY","Historical Foundation authority remains literal without a current-copy claim");
U.assertIdentity(norm(foundationAuthority.source),norm(spec.foundation.source_record),"Accepted Foundation source");
U.assertIdentity(norm(foundationAuthority.object),norm(spec.foundation.object_record),"Accepted R95 Foundation object");
U.assertIdentity(norm(foundationAuthority.compact_record),norm(spec.foundation.historical_compact_record),"Compact320 is historical identity only");
same(spec.foundation.context,scope.foundation_context,"Exact one-object two-file native parent");
req(Object.keys(scope.foundation_context).length===2&&Object.keys(scope.foundation_context).filter(n=>n.endsWith(".olean")).length===1,"Only Foundation source/object enters native context");
same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"New Foundation177 cohort has no prior debit");
same(spec.native_prior_debits,scope.prior_native_costs,"Host/native prior0");
same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Fixed finite native group caps");
same(spec.native_group_caps,scope.native_group_caps,"Host/native group caps");
same(spec.native_limits,scope.limits,"Host/native process limits");
same(spec.runtime,scope.runtime,"Host/native exact R95");
same(foundationAuthority.runtime,scope.runtime,"Historical Foundation exact R95");
U.assertIdentity(norm(spec.runtime_archive_record),norm(scope.exact_runtime_zip_record),"Direct current R95 ZIP exact requirement");
req(spec.counts.new_modules===6&&spec.counts.full_endpoints===12&&spec.counts.explicit_arguments===177&&spec.counts.native_stages===18&&spec.counts.success_native_originals===121&&spec.counts.direct_input_files===3,"Exact Foundation177 six-module scope");
same(spec.component.native_counts,scope.counts,"Whole native count table");
req(scope.targets.length===6&&scope.infrastructure.length===0,"Six fresh modules, no infrastructure build");
same(scope.targets.map(t=>t.full_statements.map(x=>x.explicit_arguments)),[[10,21,12,11,15],[14],[7],[30,31],[26],[0,0]],"Exact twelve full statement argument counts");
req(scope.targets.every(t=>t.imports.length===1&&t.imports[0]==="P196.Foundations.LychrelDigitSums"),"All six target imports are Foundation only");
req(scope.output_contract.success_raw_members===121&&scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_objects===1&&scope.counts.initial_context_files===14&&scope.counts.final_context_objects===7&&scope.counts.final_context_files===20,"Exact121 and strict1/2 to1/14 to7/20");
for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"])req(scope.counts[k]===0,"No duplicated accepted work "+k);
same(Object.fromEntries(["schema","status","required_fields","qualification"].map(k=>[k,spec.foundation_copy_contract[k]])),scope.foundation_copy_contract,"Literal thirty-field Foundation-copy contract");
same(Object.keys(nativeTemplate).sort(),spec.component.binding_keys.slice().sort(),"Exact23-field native binding contract");
req(spec.component.binding_keys.length===23&&spec.foundation_copy_contract.required_fields.length===30&&spec.source_files.length===44&&spec.source_preflight_count===47&&spec.source_runtime_file_count===48,"Exact binding/copy and source closure dimensions");

const e=I.execution;
req(e&&hex40(e.source_commit)&&hex40(e.base_commit)&&safeInt(e.run_id,1)&&safeInt(e.job_id,1)&&e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Explicit genuine current execution");
req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id,"Current Foundation177 execution differs from its current403 custody producer");
const actualPathsObserved=safeAbs(I.runner_temp)&&typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath);
req((I.runner_temp===null||safeAbs(I.runner_temp))&&(I.os_defpath===null||(typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath)))&&(actualPathsObserved||e.terminal_outcome==="FAILURE"),"Original runner paths, or explicit unavailable fields in a failed run");
const jobs=text(I.terminal_jobs,"Whole genuine current terminal jobs");
req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"Sole current terminal job");
const job=jobs.jobs[0];
req(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch&&job.status==="completed"&&["success","failure"].includes(job.conclusion),"Current actual source/run/job/attempt/terminal metadata");
req(e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE")&&job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Expected terminal outcome and exact workflow/display job");
req(Array.isArray(job.steps),"Original current job steps");
const titles={checkout:"Checkout exact isolated sources",source:"Verify exact six-module scope and current403 authority before any request",native:"Authenticate one current403 primary and run Foundation177 and witness only",collect:"Verify originals and retire redundant runtime before preserving primary",upload:"Upload whole current403 primary and complete current evidence",compact:"Create bounded reusable compact after primary upload",compact_upload:"Upload reusable compact and exact creation observation"};
const steps={};
for(const [role,title]of Object.entries(titles)){
 const rows=job.steps.filter(r=>r.name===title);req(rows.length===1,"One current step "+role);steps[role]=rows[0];
}
req(Object.values(steps).every(s=>s.status==="completed"),"All terminal step records completed");
if(e.terminal_outcome==="SUCCESS")req(["checkout","source","native","collect","upload"].every(k=>steps[k].conclusion==="success"),"All required source/native/preservation/primary-upload steps succeeded; compact remains separate");
const rootSourceReview=authored(I.root_source_review,"Whole actual Root source review");
req(rootSourceReview.schema==="p196-root179-foundation177-relaxed-witness-complete-source-approval-v1"&&rootSourceReview.status==="ROOT_SOURCE_APPROVED_FOR_SINGLE_ACTIVATION","Literal Root source approval");
same(rootSourceReview.selected,SELECTED,"Root source approval selects this complete frozen source set");
req(rootSourceReview.native_runs===0&&rootSourceReview.original_archive_requests===0,"Source approval precedes native and original intake");
const clearance=authored(I.fresh_clearance,"Whole actual sole-current403 clearance");
req(clearance.schema==="p196-root179-foundation177-current403-first-intake-clearance-v1"&&clearance.status==="FRESH_METADATA_CONFIRMED_ORIGINAL403_UNREQUESTED","Literal first-intake clearance");
req(clearance.base_commit===e.base_commit&&clearance.parent_artifact.id===p.artifact.id&&clearance.parent_artifact.bytes===p.artifact.bytes&&clearance.parent_artifact.sha256===p.artifact.sha256,"Clearance exact current403 subject and clean base");
U.assertIdentity(norm(clearance.parent_authority_record),SELECTED.parent_authority,"Clearance final403 runtime authority");
req(clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false,"No prior current403 original request in this continuation");

const activation=text(I.activation,"Whole actual activation original");
same(activation,{...inactive,state:"ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob},"Exact actual activation from inactive clean-base binding");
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


const source=marker("FOUNDATION177_SOURCE"),custody=marker("FOUNDATION177_CUSTODY"),hostFailure=marker("FOUNDATION177_HOST_FAILURE"),attemptMarker=marker("FOUNDATION177_RELAXED_WITNESS_ATTEMPT"),compactMarker=marker("FOUNDATION177_REUSABLE_COMPACT");
if(source){
 const s=source.value;
 req(s.status==="EXACT_SOURCE_GATE_PASSED"&&s.source_commit===e.source_commit&&s.selected_files===spec.source_preflight_count&&s.provider_requests===0,"Exact whole frozen source closure before intake");
 req(s.new_source_compiles===6&&s.same_object_replays===6&&s.full_audits===6&&s.full_endpoints===12&&s.explicit_arguments===177&&s.planned_accepted_context_objects===1,"Literal Foundation177 six-module source scope");
 for(const k of ["restored_project_objects","other_parent_project_objects_installed","accepted_dependency_native_runs","historical_archive_extractions"])req(s[k]===0,"Preflight before materialization "+k);
 req(steps.source.conclusion==="success","Source marker joins successful source step");
  req(safeInt(s.observed_free_bytes_before_intake)&&s.observed_free_bytes_before_intake>=spec.limits.minimum_free_bytes_before_intake&&s.minimum_free_bytes_before_intake===spec.limits.minimum_free_bytes_before_intake,"Original source marker reports actual free-space gate");
}
if(hostFailure)req(typeof hostFailure.value.type==="string"&&typeof hostFailure.value.message==="string","Whole original host failure diagnostic");
const c=custody?custody.value:null;
let completeCustody=false;
if(c){
 req(c.parent_target_native_admission===false&&safeInt(c.parent_context_custody_files)&&c.parent_context_custody_files<=11&&safeInt(c.accepted399_context_custody_files)&&c.accepted399_context_custody_files<=8,"Separate403 and399 contexts remain bounded custody only");
 req(typeof c.whole_current403_verified==="boolean"&&typeof c.exact_runtime_archive_verified==="boolean","Original custody authentication flags are explicit booleans");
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
req(Array.isArray(artifacts.artifacts)&&artifacts.total_count===artifacts.artifacts.length&&artifacts.total_count<=2,"Only one primary and one distinct optional reusable output");
req(new Set(artifacts.artifacts.map(a=>a.id)).size===artifacts.artifacts.length&&new Set(artifacts.artifacts.map(a=>a.name)).size===artifacts.artifacts.length,"Unique original artifact identities and names");
const primaryName="foundation177-relaxed-witness-current403-"+e.run_id+"-"+e.attempt;
const compactName="foundation177-relaxed-witness-reusable-"+e.run_id+"-"+e.attempt;
let primary=null,compactArtifact=null;
for(const a of artifacts.artifacts){
 req([primaryName,compactName].includes(a.name)&&safeInt(a.id,1)&&safeInt(a.size_in_bytes,1)&&a.expired===false&&/^sha256:[0-9a-f]{64}$/.test(a.digest),"Exact observed output artifact descriptor");
 req(a.workflow_run.id===e.run_id&&a.workflow_run.head_sha===e.source_commit&&a.workflow_run.head_branch===spec.branch&&a.id!==p.artifact.id,"Current output exact source/run/branch, distinct from consumed403");
 req(I.original_log.body.includes("Artifact ID is "+a.id)&&I.original_log.body.includes(a.digest.slice(7)),"Original upload receipt joins artifact metadata");
 if(a.name===primaryName)primary=a;else compactArtifact=a;
}
if(primary)req(steps.upload.conclusion==="success","Primary exists only with successful original upload");
else req(steps.upload.conclusion!=="success","No successful primary upload inferred from absent metadata");
if(compactArtifact)req(primary!==null&&steps.compact_upload.conclusion==="success","Optional upload requires observed prior primary and its own successful upload");
const cfg=spec.reusable_compact;
req(cfg.marker==="FOUNDATION177_REUSABLE_COMPACT"&&cfg.post_primary===true&&cfg.primary_mutation===false&&cfg.creation_only_upload_allowed===true&&cfg.max_archive_bytes===2147483648&&cfg.max_payload_bytes===2113929216&&cfg.max_selected_files===2048&&cfg.max_creation_bytes===1048576&&cfg.max_manifest_bytes===16777216,"Literal bounded optional compact policy");
let compactObservation={status:"NO_ORIGINAL_COMPACT_MARKER",marker_record:null,creation_record:null,reported_archive_record:null,reported_binding_record:null,reported_created:false,reported_usable_compact:false,selected_files:null,selected_payload_bytes:null,selected_completed_prefix_modules:null,runtime_retirement_record:null,failure:null,creation_only_upload_allowed:true,uploaded_artifact:null,artifact_exists_implies_usable_zip:false,archive_body_held:false,creation_body_held:false,compact_binding_body_held:false,member_bijection_checked_by_this_reader:false,new_mathematical_credit:0};
if(compactMarker){
 const q=compactMarker.value;
 const fields=["schema","status","source_commit","run_id","attempt","creation_record","archive_record","compact_binding_record","primary_binding_record","created","usable_compact","selected_files","selected_payload_bytes","selected_completed_prefix_modules","runtime_retirement_record","creation_only_upload_allowed","current_artifact_metadata_binding_pending","whole_parent_members_selected","native_verdict_changed","new_mathematical_credit","failure"];
 same(Object.keys(q).sort(),fields.slice().sort(),"Complete exact compact marker field set");
 req(q.schema===cfg.creation_schema&&q.source_commit===e.source_commit&&q.run_id===String(e.run_id)&&q.attempt==="1","Compact original environment-string execution and schema");
 req(["CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA","OMITTED_NO_REUSABLE_COMPACT","FAILED_REUSABLE_COMPACT_CREATION"].includes(q.status),"Exact created/omitted/failed compact outcome");
 req(primary!==null&&steps.upload.conclusion==="success","Compact constructor follows original successful primary upload");
 req(q.creation_only_upload_allowed===true&&q.current_artifact_metadata_binding_pending===true&&q.whole_parent_members_selected===0&&q.native_verdict_changed===false&&q.new_mathematical_credit===0,"Compact observations neither mutate primary nor grant proof credit");
 const cr=norm(q.creation_record);req(cr.bytes>0&&cr.bytes<=cfg.max_creation_bytes,"Bounded original creation-report identity; body remains artifact-only");
 req(safeInt(q.selected_files)&&q.selected_files<=cfg.max_selected_files&&safeInt(q.selected_payload_bytes)&&q.selected_payload_bytes<=cfg.max_payload_bytes,"Bounded reported compact selection totals");
 req(Array.isArray(q.selected_completed_prefix_modules)&&new Set(q.selected_completed_prefix_modules).size===q.selected_completed_prefix_modules.length&&q.selected_completed_prefix_modules.every(n=>scope.targets.some(t=>t.module===n)),"Reported worker prefix module names are unique and in fixed scope");
 same(q.selected_completed_prefix_modules.slice().sort(),scope.targets.slice(0,q.selected_completed_prefix_modules.length).map(t=>t.module).sort(),"Reported selected worker modules form the unchanged contiguous prefix");
 if(q.primary_binding_record!==null){req(c!==null,"Reported compact primary binding has original custody marker");U.assertIdentity(norm(q.primary_binding_record),norm(c.binding_record),"Compact joins exact original complete-primary binding identity");}
 if(q.runtime_retirement_record!==null){req(c!==null&&c.observed_runtime_retirement!==null,"Compact retirement identity has original custody observation");U.assertIdentity(norm(q.runtime_retirement_record),norm(c.observed_runtime_retirement),"Compact and custody report the same runtime-retirement original");}
 const created=q.status==="CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA";
 if(created){
  req(q.created===true&&q.usable_compact===true&&q.failure===null&&completeCustody&&q.primary_binding_record!==null&&q.runtime_retirement_record!==null&&steps.compact.conclusion==="success","Created reusable ZIP requires complete source-reported primary, retirement and successful compact step");
  req(norm(q.archive_record).bytes>0&&norm(q.archive_record).bytes<=cfg.max_archive_bytes&&norm(q.compact_binding_record).bytes>0&&norm(q.compact_binding_record).bytes<=cfg.max_manifest_bytes,"Reported inner ZIP and binding identities satisfy frozen caps");
  req(q.selected_files>0&&q.selected_payload_bytes>=norm(spec.runtime_archive_record).bytes,"Created selection includes exact direct runtime payload");
 }else{
  req(q.created===false&&q.usable_compact===false&&q.archive_record===null&&q.compact_binding_record===null&&q.failure&&typeof q.failure.type==="string"&&typeof q.failure.message==="string","Omitted/failed compact keeps genuine diagnostics and no usable archive identity");
  req(["success","failure"].includes(steps.compact.conclusion),"Omitted/failed creation marker is authoritative; optional terminal conclusion may reflect continue-on-error");
 }
 compactObservation={...compactObservation,status:q.status,marker_record:compactMarker.record,creation_record:cr,reported_archive_record:q.archive_record===null?null:norm(q.archive_record),reported_binding_record:q.compact_binding_record===null?null:norm(q.compact_binding_record),reported_created:q.created,reported_usable_compact:q.usable_compact,selected_files:q.selected_files,selected_payload_bytes:q.selected_payload_bytes,selected_completed_prefix_modules:q.selected_completed_prefix_modules,runtime_retirement_record:q.runtime_retirement_record===null?null:norm(q.runtime_retirement_record),failure:q.failure};
}else req(compactArtifact===null,"No optional artifact is inferred without its original creation outcome");
if(compactArtifact){
 // This is the GitHub upload wrapper, not the inner reusable ZIP record.
 req(compactArtifact.size_in_bytes<=cfg.max_archive_bytes+cfg.max_creation_bytes+1048576,"Finite two-file upload-wrapper envelope");
 compactObservation.uploaded_artifact={id:compactArtifact.id,name:compactArtifact.name,bytes:compactArtifact.size_in_bytes,sha256:compactArtifact.digest.slice(7)};
 compactObservation.upload_observation=compactObservation.reported_created?"REPORTED_CREATED_ZIP_AND_CREATION_UPLOAD_OBSERVED":"CREATION_DIAGNOSTIC_UPLOAD_OBSERVED_NO_USABLE_ZIP_CLAIM";
}else compactObservation.upload_observation=compactMarker?"ORIGINAL_CREATION_OUTCOME_PRESENT_NO_UPLOADED_ARTIFACT":"NO_CREATION_OR_UPLOAD_OBSERVED";
const native=text(I.native_decoder,"Whole saved generic native decoder result"),bindings=text(I.binding_decoder,"Whole saved separate binding/copy decoder result");
U.assertIdentity(norm(native.original_log),logRecord,"Native extraction uses the same exact original LOG");
U.assertIdentity(norm(bindings.original_log),logRecord,"Binding/copy extraction uses the same exact original LOG");
req(native.schema==="p196-original18-native-raw-decoder-result-v1"&&Array.isArray(native.files)&&native.files.length<=121&&native.file_count===native.files.length,"Literal bounded native extraction index");
req(Array.isArray(native.errors)&&Array.isArray(native.missing_members)&&Array.isArray(native.incomplete_transfers)&&Array.isArray(native.summary_checks),"Complete native extraction diagnostics remain present");
req(native.native_acceptance===false&&native.provider_requests===0&&native.archive_requests===0&&native.native_actions===0,"Native decoder adds no proof/provider/native action");
const expectedNative=[...scope.output_contract.extra_native_members];
for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;expectedNative.push(n+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);}
for(let i=1;i<=18;i++){const n=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);for(const dir of ["stage-inputs","stage-results"])expectedNative.push(dir+"/"+n+".json");}
req(expectedNative.length===121&&new Set(expectedNative).size===121,"Exactly121 prospective native originals, both compiler bundles");
req(new Set(native.files.map(f=>f.member)).size===native.files.length,"Native extraction-index bijection");
const nativeFiles={},nativeValues={};
for(const file of native.files){
 req(expectedNative.includes(file.member)&&typeof file.base64==="string","Only literal native121 member names with canonical original bytes");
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
const completeNative121=nativeTransportComplete&&native.files.length===121&&expectedNative.every(n=>own(nativeFiles,n));


const exportCfg=spec.host_binding_export;
same(exportCfg.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Literal distinct binding/copy member roles");
req(bindings.schema==="p196-foundation177-relaxed-witness-host-binding-copy-originals-decoded-v1"&&bindings.source_commit===e.source_commit&&bindings.run_id===e.run_id&&bindings.attempt===1,"Separate binding/copy decoder current execution");
req(Array.isArray(bindings.files)&&bindings.files.length<=2&&new Set(bindings.files.map(f=>f.member)).size===bindings.files.length&&Array.isArray(bindings.incomplete)&&bindings.incomplete.length<=2&&Array.isArray(bindings.reports)&&bindings.reports.length<=1,"Complete bounded binding/copy extraction diagnostics");
req(bindings.native_raw_members_added===0&&bindings.native_acceptance===false&&bindings.missing_bytes_synthesized===0,"Separate decoder adds no native members, proof or missing bytes");
const bindingFrames=[];
for(const line of lines.map(clean)){
 const m=/^FOUNDATION177_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT) (\{.*\})$/.exec(line);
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
 req(currentCarrier.bytes===p.artifact.bytes&&currentCarrier.sha256===p.artifact.sha256,"Whole current403 matches the selected primary");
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
 req(pin.bytes===p.artifact.bytes&&pin.sha256===p.artifact.sha256,"Foundation-copy selected whole403 physical identity");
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
const parentNative=nativeValues["foundation177-relaxed-foundation-validation.json"]||null;
const attempt=nativeValues["attempt-result.json"]||null,acceptance=nativeValues["foundation177-relaxed-acceptance.json"]||null;
const successState="FOUNDATION177_AND_RELAXED_WITNESS_TWELVE_ENDPOINTS_ACCEPTED";
const nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved;
if(attempt){
 const execution5=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]]));
 same(Object.fromEntries(Object.keys(execution5).map(k=>[k,attempt[k]])),execution5,"Current native attempt execution");
 req(attempt.schema==="p196-foundation177-relaxed-witness-attempt-v1"&&attempt.retained_prefix_native_runs===0&&attempt.provider_requests_by_component===0&&attempt.canonical_ledger_written===false,"Whole native attempt exact Foundation177 boundaries");
 req(Array.isArray(attempt.completed_stage_records)&&attempt.accepted_fresh_modules&&typeof attempt.accepted_fresh_modules==="object"&&!Array.isArray(attempt.accepted_fresh_modules),"Literal attempt array and accepted-module map");
  same(attempt.prior_native_costs,scope.prior_native_costs,"Whole native attempt exact prior debit");
 same(attempt.native_group_caps,scope.native_group_caps,"Whole native attempt unchanged caps");
 req(attemptMarker!==null,"Present native attempt has original marker");
 const am=attemptMarker.value;
 req(am.status===attempt.status&&am.stages===Object.keys(attempt.completed_stage_records).length&&am.retained_prefix_native_runs===0&&am.provider_requests_by_component===0,"Attempt marker matches original attempt");
 same(am.accepted_fresh_modules,Object.keys(attempt.accepted_fresh_modules).sort(),"Attempt marker complete accepted candidates");
 same(am.failure,attempt.failure,"Attempt marker exact failure");
}
if(compactMarker&&compactMarker.value.created===true&&attempt){
 same(compactMarker.value.selected_completed_prefix_modules,Object.keys(attempt.accepted_fresh_modules),"Created compact preserves exact original worker-prefix module order");
}
if(parentNative){
 req(parentNative.schema==="p196-foundation177-relaxed-witness-foundation-validation-v1"&&parentNative.status==="EXACT_ONE_FOUNDATION_SOURCE_OBJECT_RESTORED_ONLY","Literal native Foundation-validation original");
 req(parentNative.retained_objects===1&&parentNative.retained_context_files===2&&parentNative.new_source_audit_files===12&&parentNative.other_parent_project_objects_installed===0,"Native validation keeps one Foundation pair and twelve new texts");
 if(copyOriginal)U.assertIdentity(norm(parentNative.current_copy_receipt_record),copyOriginal.record,"Native validation joins complete current copy original");
 if(currentCarrier)U.assertIdentity(norm(parentNative.current_carrier_record),currentCarrier,"Native validation joins current physical carrier");
}
if(acceptance){
 req(acceptance.schema==="p196-foundation177-relaxed-witness-scoped-acceptance-v1"&&acceptance.status===successState,"Literal current Foundation177 candidate acceptance original");
 same(Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,acceptance[k]])),Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,e[k]])),"Native candidate uses current execution");
 req(acceptance.fresh_module_count===6&&acceptance.fresh_full_endpoint_count===12&&acceptance.fresh_explicit_arguments===177,"Candidate exact twelve full endpoints with177 explicit arguments");
 same(acceptance.prior_native_costs,scope.prior_native_costs,"Candidate prior0 is distinct from any parent history");
 same(acceptance.native_group_caps,scope.native_group_caps,"Candidate unchanged1200 group caps");
 if(copyOriginal)U.assertIdentity(norm(acceptance.current_copy_receipt_record),copyOriginal.record,"Candidate joins current whole copy receipt");
 if(currentCarrier)U.assertIdentity(norm(acceptance.whole_current_carrier),currentCarrier,"Candidate joins same physical403 carrier");
}
const fullHostCandidate=e.terminal_outcome==="SUCCESS";
if(fullHostCandidate){
 req(source!==null&&hostFailure===null&&completeCustody&&c.whole_current403_verified===true&&c.exact_runtime_archive_verified===true,"Successful complete current403 custody");
 same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one current403 acquisition");
 req(c.parent_context_custody_files===11&&c.accepted399_context_custody_files===8,"Successful current403 and399 admitted contexts remain complete outside new native input");
  req(c.observed_runtime_retirement!==null&&norm(c.observed_runtime_retirement).bytes>0,"Successful collection reports the original bounded runtime-retirement receipt");
 req(nativeReady&&completeNative121&&parentNative!==null&&acceptance!==null&&attempt!==null,"Successful host requires complete121+2 original evidence");
 req(attempt.status===successState&&attempt.failure===null&&attempt.completed_prefix_requires_separate_root_and_peer_admission===false&&Object.keys(attempt.accepted_fresh_modules).length===6,"Successful whole Foundation177 candidate");
 req(Object.keys(attempt.completed_stage_records).length===18&&empty(attempt.raw_export_errors),"Complete eighteen stages and no native raw export error");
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
 schema:"p196-foundation177-relaxed-witness-current403-actual-host-review-v1",
 status:fullHostCandidate?"MATCHED_CURRENT_FOUNDATION177_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION",
 checks,execution:e,selected:SELECTED,
 root_source_review_record:norm(I.root_source_review.record),fresh_clearance_record:norm(I.fresh_clearance.record),
 original_job_log_record:logRecord,original_log_acquisition_requests:I.original_log_acquisition_requests,
 terminal_jobs_record:norm(I.terminal_jobs.record),artifact_metadata_record:norm(I.artifacts_metadata_original.record),
 decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),
 source_marker:source,custody_marker:custody,host_failure_marker:hostFailure,native_attempt_marker:attemptMarker,
 optional_compact_marker:compactMarker,optional_compact_observation:compactObservation,
 native_raw_count:native.files.length,expected_success_native_raw_count:121,complete_native121:completeNative121,
 native_raw_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record])),
 separate_original_count:bindings.files.length,separate_original_records:Object.fromEntries(Object.entries(originalBindings).map(([n,r])=>[n,r.record])),
 complete_binding_copy_export:completeBindingExport,separate_export_report:exportReport,separate_export_report_record:exportReportRecord,
 native_attempt_record:nativeFiles["attempt-result.json"]?.record||null,
 native_candidate_acceptance_record:nativeFiles["foundation177-relaxed-acceptance.json"]?.record||null,
 current_primary_artifact:primary?{id:primary.id,name:primary.name,bytes:primary.size_in_bytes,sha256:primary.digest.slice(7)}:null,
 current_complete_binding_record:c?norm(c.binding_record):null,complete_custody:completeCustody,
 whole_current403_verified:c?c.whole_current403_verified:false,exact_runtime_archive_verified:c?c.exact_runtime_archive_verified:false,
 foundation_context:scope.foundation_context,charged_prior_native_costs:scope.prior_native_costs,
 parent_runtime_authority_record:FIXED.parent_authority,
 preserved_past_context_authority:{root403:FIXED.parent_authority,peer403:FIXED.parent_peer,reusable403:FIXED.parent_reusable,accepted403,accepted399,new_mathematical_credit:0},
 parent_completed_prefix_objects_installed_into_native:0,parent_completed_prefix_payload_read_by_this_verifier:false,
 native_verifier_ready:nativeReady,native_input_bridge:bridge,
 current_output_archive_body_requests:0,current_output_archive_bodies_held:false,
 artifact_only_records:["artifact-bindings.json","receipts/host-result.json","receipts/runtime-space-plan.json","receipts/runtime-retirement.json","optional compact-creation.json","optional compact-bindings.json","complete archive and binary object payloads"],
 mathematical_admission:false,current_project_object_admission:false,canonical_replay_key:null,canonical_ledger_entries_added:0,
 actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0,
 qualification:"Only current host provenance and original transport are joined here. The separate Foundation177 native reader and independent admission remain required. Only the accepted Foundation pair enters native input; preserved accepted403 and399 contexts are external custody only. Historical compact320 is provenance only. Optional reusable output observations cannot create native credit or replace primary custody. No absent archive body, original byte, current execution or measured counter is synthesized.",
 check_count:checks.length
};

}
