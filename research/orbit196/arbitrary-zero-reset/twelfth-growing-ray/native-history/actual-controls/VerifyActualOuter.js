/* Pure source-only outer adapter. No decoder, native process, filesystem, archive or provider is invoked. */
function verifyA0Consumer25Runtime408Outer(I,U){
"use strict";
const checks=[];const req=(v,m)=>{if(!v)throw Object.assign(new Error("A0 consumer25 actual outer: "+m),{checks});checks.push(m);};
const FIXED={"host_source":{"bytes":86487,"computed_git_blob":"7523bdaa88f248c462d7122ce10600ca7cedda9a","sha256":"c6765ee9580f7895e82b023e3bf11086d18f4d32c85c9afa4a3e0233563b874a"},"host_spec":{"bytes":101292,"computed_git_blob":"6f85dc5509b5e2422bdc6f91ced44f5c75e81424","sha256":"a01316f7e40532fa580a7a323469e2df71f1c1fce4b88d28e7d6e195165cb8ca"},"host_workflow":{"bytes":3293,"computed_git_blob":"700d3204f148e99ae683b56741d4ff8779ffa037","sha256":"91f141a269dee88e9e1fca64b709052c44050656963b14a35fc97fc4b6ca9e5b"},"inactive_activation":{"bytes":779,"computed_git_blob":"4e48dc61b01567a5f0cebb5090a69f650f232fd1","sha256":"cd69edf4bd910f36729dbf817515cc9421fdd8747d19703be69e0512b7f6d034"},"native_controller":{"bytes":53247,"computed_git_blob":"b5958bebc2cab6a3dc424e3c3837adc16b37759c","sha256":"94caf6eb6c4fb1e5c30a48c52177e87f4b19a3804dad56eb667c6c1355cf2cf6"},"native_scope":{"bytes":94988,"computed_git_blob":"27536e0efefdad42b9f2862750c263f943280f0e","sha256":"5cb28a7f7ec9f50b01a181386633ec408cb2646a1cdb55dfdaaca95012c6e0c5"},"native_inactive":{"bytes":1041,"computed_git_blob":"9e3fcfa852f8d975c85fa4acca20b72f4855ca37","sha256":"78393a0bb966012ed9956690ada810b293d6de739980c907d38e32c2210d26d8"},"parent_authority":{"bytes":11952,"computed_git_blob":"85ff0b43d7ba754e9198fb71efd02ab73673de05","sha256":"d4c7637c9a4be305dc05d8d51a0135a1e7c8b3fcf296a418d1c59cf72fff87fd"},"host_api":{"bytes":56111,"computed_git_blob":"a7e5c58541d903b51dd931b5659274a3fcf9f2c2","sha256":"38b05d0aaade630fd597fc5307f581dc3fc640489fc4800a7cd0b301d8d81628"}};
const PARENT={"role":"RUNTIME_CUSTODY_ONLY_FROM_GENUINE_FOUNDATION177_REUSABLE_COMPACT","source_commit":"5c08bf8f919dd12bba65891002bbec311220dff7","base_commit":"73f785b116691bb17902476c4450cae83824829c","run_id":52176035254,"job_id":161342168130,"attempt":1,"artifact":{"id":18004760272,"name":"foundation177-relaxed-witness-reusable-52176035254-1","bytes":634719345,"sha256":"fd4dbcb1814da695263cb95f59b4f74372d76a8896c28eb246d10902e124ec89","expired":false},"creation_record":{"bytes":2440,"computed_git_blob":"f483b6b4cdd7360e4b317149051e479b8a02eba1","sha256":"ed0010686d84895d74ca3e53585ccd406781e3c72c42f3851467537d8cd1d373"},"inner_archive_record":{"bytes":634716605,"computed_git_blob":"1eaefc598b8a28752fc1a66ca1a35651b5b0b5ad","sha256":"7f9a64391ba091981ebf23e20b25132c3e1d1c5aec0a0333538d28a5b7b51ed5"},"compact_binding_record":{"bytes":201602,"computed_git_blob":"c691c80ee1075c1bc0cc152820820dfd61c50d47","sha256":"77fb37d0f06613cc3a663aa3149ba4d48369477bedb5d901d54104c52aab83c3"},"primary_binding_record":{"bytes":203899,"computed_git_blob":"81c9928aa15a35b990342c082b1ed8604be82c5e","sha256":"69b0152780e50dfb4c402eb01345fbc40e77ca87b0ed66c1092a2dd9048a5cbf"},"primary_payload_files":695,"runtime_retirement_record":{"bytes":1842,"computed_git_blob":"bb04cea059dfaff154392ba47a81c363f3b7515b","sha256":"3541be091d8ce28cce746eb1793fcc90ab7976ddadacfe96ab3bb9c714054514"},"runtime_adoption_record":{"bytes":5356,"computed_git_blob":"d5859cc839e912ab66d96e0088408d56180ffa9d","sha256":"8c2f384b7f18b182e4d78ac4e71b462adfc65ce4576f5e8094a9321f2f8b3c2b"},"independent_runtime_review_record":{"bytes":10443,"computed_git_blob":"a9c8860a2accb6bf70fc57c98133b8f1268af609","sha256":"621ebfc49dfd359229a95d43b7bb451fbe82625fbca8fc06008313f5eb4072cc"},"authority_record":{"bytes":11952,"computed_git_blob":"85ff0b43d7ba754e9198fb71efd02ab73673de05","sha256":"d4c7637c9a4be305dc05d8d51a0135a1e7c8b3fcf296a418d1c59cf72fff87fd"},"authority_file":"research/checkpoints/serotine90-zero-gap-predecessor/a0-consumer25-future177-runtime-host/authority/runtime-parent.original.json","archive_requests_before_current_host":0,"current_native_credit_from177":0,"all_parent_project_objects_installed":0};
const PROTOCOL={"generic_decoder":{"bytes":9838,"computed_git_blob":"f0b23dd08e96aaad9b3dd705396340ac211bfee1","sha256":"db88330442e5b739a4f9452b6ea836c244341f2a1ca5c049583b74fe192b3533"},"binding_decoder":{"bytes":6282,"computed_git_blob":"60be28daa419249583fa65a3c8ff4eaa0f1a679e","sha256":"e873665eb800c9342ee659fc9f589a68b08148017cf0db178ff6773c1f7090b7"},"native_reader":{"bytes":64051,"computed_git_blob":"ed100e12cf53718c7b5151908e71d0e11b0a5670","sha256":"349d75ffcf5a41a3cdbd5d0c2cc6482de77ecb4c8bcbbb9e398026cd1f5c7ba4"},"native_template":{"bytes":277328,"computed_git_blob":"39030815c2f0326167fb04f3ed1077aee6ca42ef","sha256":"30e748c9e07d1f46a22214aed9d0770d780c63c8e3653521fccf415467e06b1b"}};

const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);
const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k);
const obj=x=>x&&typeof x==="object"&&!Array.isArray(x);
const hex40=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
const safeInt=(x,min=0)=>Number.isSafeInteger(x)&&x>=min;
const empty=x=>Array.isArray(x)&&x.length===0;
const safeAbs=x=>typeof x==="string"&&x.startsWith("/")&&!x.endsWith("/")&&!/[\0\r\n\\]/.test(x)&&x.slice(1).split("/").every(p=>p&&p!=="."&&p!=="..");
const fields=(v,keys,label)=>{req(obj(v),label+" object");same(Object.keys(v).sort(),keys.slice().sort(),label+" exact fields");};
function norm(r){
 req(obj(r),"Complete byte record");
 const sizes=["bytes","size"].filter(k=>own(r,k)).map(k=>r[k]),hashes=["computed_git_blob","git_blob"].filter(k=>own(r,k)).map(k=>r[k]);
 req(sizes.length>0&&sizes.every(x=>safeInt(x)&&x===sizes[0])&&hashes.length>0&&hashes.every(x=>hex40(x)&&x===hashes[0])&&typeof r.sha256==="string"&&/^[0-9a-f]{64}$/.test(r.sha256),"Unambiguous whole byte identity");
 return {bytes:sizes[0],computed_git_blob:hashes[0],sha256:r.sha256};
}
function rawText(w,label,maximum=33554432){
 req(obj(w)&&typeof w.body==="string",label+" complete original body");
 const record=U.rawIdentity(U.utf8Encode(w.body,maximum));U.assertIdentity(record,norm(w.record),label);
 checks.push(label+" whole original bytes");return w.body;
}
const original=(w,label)=>U.parseLosslessJSON(rawText(w,label)).value;
const authored=(w,label)=>{const value=JSON.parse(rawText(w,label));req(obj(value),label+" complete authored object");return value;};
const nativePin=r=>{const p=norm(r);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob};};
const byteMap=m=>{req(obj(m),"Complete byte map");return Object.fromEntries(Object.entries(m).map(([n,r])=>[n,norm(r)]));};
const exec5=x=>Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,x[k]]));
req(obj(I)&&I.schema==="p196-a0-consumer25-runtime408-actual-host-input-v1","Exact A0 actual outer input");
fields(I.fixed,Object.keys(FIXED),"Frozen producer roles");
for(const [role,pin]of Object.entries(FIXED)){rawText(I.fixed[role],"Fixed "+role);U.assertIdentity(norm(I.fixed[role].record),pin,"Exact selected "+role);}
const spec=authored(I.fixed.host_spec,"Frozen genuine408-bound host specification");
const scope=authored(I.fixed.native_scope,"Unchanged exact39 A0 native specification");
const nativeTemplate=authored(I.fixed.native_inactive,"Unchanged native inactive binding");
const inactive=authored(I.fixed.inactive_activation,"Frozen current-inactive outer activation");
const authority=authored(I.fixed.parent_authority,"Exact declared genuine408 runtime authority");
const api=authored(I.fixed.host_api,"Exact selected host API");
const p=spec.parent;
req(spec.schema==="p196-a0-consumer25-future177-runtime-compact-host-spec-v1"&&spec.state==="ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25"&&spec.implementation_complete===true,"Exact operative host state and schema");
same(p,PARENT,"All selected past408 parent roles remain literal");
U.assertIdentity(norm(p.authority_record),FIXED.parent_authority,"Exact past runtime authority pin");
fields(authority,spec.parent_authority_contract.exact_fields,"Declared parent authority fields");
req(authority.schema===spec.parent_authority_contract.schema&&authority.state===spec.parent_authority_contract.state&&authority.repository===spec.repository,"Literal parent authority schema/state/repository");
same(authority.execution,exec5(p),"Parent authority exact five historical execution fields");
same(authority.artifact,p.artifact,"Parent authority exact physical runtime wrapper");
same(authority.producer,Object.fromEntries(["host","spec","workflow","api"].map(k=>[k,spec.producer[k]])),"Exact already-reviewed177 compact writer provenance");
for(const key of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record"])U.assertIdentity(norm(authority[key]),norm(p[key]),"Past reported runtime record "+key);
U.assertIdentity(norm(authority.root_runtime_custody_review_record),norm(p.runtime_adoption_record),"Root408 runtime-only authority");
U.assertIdentity(norm(authority.independent_runtime_custody_review_record),norm(p.independent_runtime_review_record),"Independent408 runtime-only verdict");
U.assertIdentity(norm(authority.runtime_archive_record),norm(spec.runtime_archive_record),"Same retained R95 archive");
req(authority.primary_payload_files===695&&authority.archive_requests_before_current_host===0&&authority.native_acceptance_claimed===false&&authority.accepted_project_objects_installed===0&&p.current_native_credit_from177===0&&p.all_parent_project_objects_installed===0,"Past runtime custody grants no177 project object or proof credit");
fields(authority.originals,["jobs","artifacts","primary_custody_marker","compact_marker"],"Four complete past original wrappers");
for(const [role,w]of Object.entries(authority.originals))rawText(w,"Literal historical408 original "+role);
const pastJobs=original(authority.originals.jobs,"Historical408 terminal jobs"),pastArtifacts=original(authority.originals.artifacts,"Historical408 artifact metadata");
req(pastJobs.total_count===1&&pastJobs.jobs.length===1&&pastJobs.jobs[0].id===p.job_id&&pastJobs.jobs[0].run_id===p.run_id&&pastJobs.jobs[0].head_sha===p.source_commit&&pastJobs.jobs[0].conclusion==="failure","Past proof failure remains separate from current runtime usability");
const pastArtifactRows=pastArtifacts.artifacts.filter(a=>a.id===p.artifact.id);
req(pastArtifactRows.length===1,"Exactly the selected past reusable wrapper");
const pa=pastArtifactRows[0];
same({id:pa.id,name:pa.name,bytes:pa.size_in_bytes,sha256:pa.digest.slice(7),expired:pa.expired},p.artifact,"Original historical runtime artifact metadata");
req(pa.workflow_run.id===p.run_id&&pa.workflow_run.head_sha===p.source_commit,"Historical artifact source/run");
req(spec.output.primary_only===true&&spec.output.current_root_admission===null&&Object.values(spec.future).every(v=>v===null),"Frozen source specifies only primary output and no current result");
req(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.parent_artifact_id===p.artifact.id,"Parent-bound activation remains inactive in the fixed source");
for(const key of ["base_commit","root_host_review","fresh_carrier_clearance"])req(inactive[key]===null,"Fixed future activation remains NULL "+key);
for(const [key,role]of [["controller_git_blob","host_source"],["spec_git_blob","host_spec"],["workflow_git_blob","host_workflow"]])req(inactive[key]===FIXED[role].computed_git_blob,"Fixed inactive dependent pin "+key);
for(const [key,role]of [["controller","native_controller"],["scope","native_scope"],["inactive_binding","native_inactive"]])U.assertIdentity(norm(spec.component[key]),FIXED[role],"Exact closed native producer "+key);
same(api.selected,{controller:FIXED.host_source,spec:FIXED.host_spec,workflow:FIXED.host_workflow,inactive:FIXED.inactive_activation},"Host API selected quartet");
req(spec.source_files.length===48&&spec.source_file_count===48&&spec.source_preflight_count===51&&empty(spec.pending_source_files),"Exact48 supplied/51 preflight closure");
req(api.source_closure.runtime_files===52&&api.source_closure.preflight_fixed_files===51&&api.source_closure.supplied_fixed_files===48,"Exact52 inactive runtime API closure");
const expectedSourceMap=Object.fromEntries(spec.source_files.map(r=>[r.path,norm(r)]));
req(Object.keys(expectedSourceMap).length===48,"Unique supplied source rows");
for(const [path,record]of [[spec.workflow.controller_path,FIXED.host_source],[spec.workflow.spec_path,FIXED.host_spec],[spec.workflow.inactive_path,FIXED.host_workflow]]){req(!own(expectedSourceMap,path),"Unique selected host source role");expectedSourceMap[path]=record;}
req(Object.keys(expectedSourceMap).length===51,"Complete fixed preflight source map");
const COUNTS={accepted_pairs:39,accepted_context_objects:39,accepted_context_files:78,accepted_sidecar_files:38,new_source_audit_files:2,initial_context_objects:39,initial_context_files:80,final_context_objects:40,final_context_files:81,new_modules:1,new_endpoints:2,explicit_arguments:25,native_stages:3,accepted_dependency_native_calls:0};
same(scope.counts,COUNTS,"Exact39/78 to39/80 to40/81 native context and full25 counts");
same(scope.stage_order,[{name:"01_compile_consumer",kind:"compile",original_kind:"source"},{name:"02_full13_full12_audit",kind:"audit",original_kind:"audit"},{name:"03_default_official_replay",kind:"replay",original_kind:"replay"}],"Compile then full audit then official same-object replay");
same(spec.component.stage_order,scope.stage_order,"Host uses the closed native order");
same(scope.prior_native_costs,{attempts:0,active_seconds:0},"No prior A0 consumer debit");
same(U.parseLosslessJSON(JSON.stringify(scope.limits)).value,U.parseLosslessJSON(JSON.stringify(spec.component.native_limits)).value,"Unchanged finite native process limits");
req(scope.limits.aggregate_active_seconds===180&&scope.limits.overall_cpu_seconds===180&&scope.limits.cleanup_wall_seconds===5&&scope.limits.sampled_rss_bytes===3221225472&&scope.limits.virtual_memory_bytes===8589934592,"Literal aggregate180/CPU180/RSS3GiB/AS8GiB and cleanup5");
req(scope.targets.length===1&&empty(scope.infrastructure)&&scope.direct_input_count===117&&Object.keys(scope.accepted_context).length===78&&Object.keys(scope.accepted_sidecar_custody).length===38,"Only exact39 pairs and separately retained38 sidecars");
same(scope.targets[0].full_statements.map(f=>f.explicit_arguments),[13,12],"Both complete supplied interfaces");
for(const key of ["extra_native_processes","compiler_version_processes","support_calls","history_calls"])req(scope[key]===0,"No extra native call "+key);
same(scope.runtime,spec.runtime,"Unchanged exact R95 and original core set");
same(scope.host_input_validation,spec.component.host_validation,"Exact genuine117th validation contract");
same(scope.binding_keys,spec.component.binding_keys,"Exact22 current binding keys");
fields(nativeTemplate,scope.binding_keys,"Frozen inactive native binding");
const expectedDATA=Object.fromEntries(Object.entries(scope.accepted_context).map(([n,r])=>["context/"+n,norm(r)]));
for(const [n,r]of Object.entries(scope.accepted_sidecar_custody))expectedDATA["sidecars/"+n]=norm(r);
same(byteMap(spec.data.exact_prevalidation_files),expectedDATA,"Exact116 DATA identities, no parent177 target objects");
req(spec.data.prevalidation_count===116&&spec.data.direct_count===117&&spec.data.native_calls_by_data===0,"DATA materialization count and zero native calls");
same(spec.native_success_members,api.native_output.members,"Literal24 member API");
req(spec.native_success_members.length===24&&new Set(spec.native_success_members).size===24,"Exact24 success members");
same(api.host_binding_export,spec.host_binding_export,"Exact separate binding-validation transport contract");


const e=I.execution;
fields(e,["source_commit","base_commit","run_id","job_id","attempt","terminal_outcome"],"Genuine current execution");
req(hex40(e.source_commit)&&hex40(e.base_commit)&&safeInt(e.run_id,1)&&safeInt(e.job_id,1)&&e.attempt===1&&["SUCCESS","FAILURE"].includes(e.terminal_outcome),"Current source/base/run/job/attempt/outcome are observed");
req(e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id,"Current A0 execution differs from the historical runtime producer");
const actualPathsObserved=safeAbs(I.runner_temp)&&typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath);
req((I.runner_temp===null||safeAbs(I.runner_temp))&&(I.os_defpath===null||(typeof I.os_defpath==="string"&&I.os_defpath.length>0&&!/[\0\r\n]/.test(I.os_defpath)))&&(actualPathsObserved||e.terminal_outcome==="FAILURE"),"Genuine runner paths or explicitly unavailable diagnostic values");
const run=original(I.terminal_run,"Whole genuine current terminal run");
req(run.id===e.run_id&&run.run_attempt===1&&run.head_sha===e.source_commit&&run.head_branch===spec.branch&&run.status==="completed"&&typeof run.conclusion==="string","Current terminal run source/branch/attempt");
req(run.name===spec.workflow.name&&run.path===spec.workflow.active_path,"Current terminal run exact workflow");
if(run.repository!==undefined)req(run.repository.full_name===spec.repository,"Current run repository");
const jobs=original(I.terminal_jobs,"Whole genuine current terminal jobs");
req(jobs.total_count===1&&Array.isArray(jobs.jobs)&&jobs.jobs.length===1,"One genuine terminal job");
const job=jobs.jobs[0],terminalConclusions=["success","failure","cancelled","timed_out","action_required","neutral","skipped"];
req(job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch&&job.status==="completed"&&terminalConclusions.includes(job.conclusion),"Current job source/run/attempt/branch and terminal observation");
req(run.conclusion===job.conclusion&&e.terminal_outcome===(job.conclusion==="success"?"SUCCESS":"FAILURE"),"Run/job observed conclusion and conservative native outcome");
req(job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name,"Exact workflow and displayed job name");
req(Array.isArray(job.steps),"Complete terminal job step array");
const titles={checkout:"Checkout exact isolated sources",source:"Verify exact39 DATA and runtime-only parent authority before any request",native:"Authenticate one runtime compact and run only the A0 full25 consumer",collect:"Export originals and retire only authenticated runtime scratch",upload:"Preserve whole runtime carrier and complete current A0 evidence"};
const steps={};
for(const [role,title]of Object.entries(titles)){const matches=job.steps.filter(s=>s.name===title);req(matches.length===1,"One exact current workflow step "+role);steps[role]=matches[0];req(steps[role].status==="completed"&&terminalConclusions.includes(steps[role].conclusion),"Complete original terminal step "+role);}
if(e.terminal_outcome==="SUCCESS")req(Object.values(steps).every(s=>s.conclusion==="success"),"Every required A0 source/native/collection/primary step succeeded");
const rootSourceReview=authored(I.root_source_review,"Whole current Root source approval");
req(rootSourceReview.schema==="p196-root179-a0-consumer25-complete-source-approval-v1"&&rootSourceReview.status==="ROOT_SOURCE_APPROVED_FOR_SINGLE_ACTIVATION","Exact A0 source approval schema/status");
same(rootSourceReview.selected,FIXED,"Root source approval selects the nine exact frozen roles");
same(rootSourceReview.source_counts,{supplied:48,preflight:51,runtime:52},"Root source approval complete runtime closure");
req(rootSourceReview.base_commit===e.base_commit&&rootSourceReview.native_runs===0&&rootSourceReview.original_archive_requests===0,"Source approval exact clean base and no earlier native/intake action");
const clearance=authored(I.fresh_clearance,"Whole current first-runtime408-intake clearance");
req(clearance.schema==="p196-root179-a0-consumer25-runtime408-first-intake-clearance-v1"&&clearance.status==="FRESH_METADATA_CONFIRMED_ORIGINAL408_RUNTIME_COMPACT_UNREQUESTED","Exact current sole-intake clearance schema/status");
req(clearance.base_commit===e.base_commit&&clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false,"Fresh clearance binds this clean base before first acquisition");
same(clearance.parent_artifact,p.artifact,"Clearance exact reported physical reusable wrapper");
U.assertIdentity(norm(clearance.parent_authority_record),FIXED.parent_authority,"Clearance exact runtime-only authority");
const activation=original(I.activation,"Whole current activation original");
same(activation,{...inactive,state:"ROOT_BOUND_EXACT39_RUNTIME_FOR_A0_CONSUMER25",base_commit:e.base_commit,root_host_review:norm(I.root_source_review.record).computed_git_blob,fresh_carrier_clearance:norm(I.fresh_clearance.record).computed_git_blob},"Only authorized activation substitutions");
req(obj(I.activation_delta)&&I.activation_delta.source_commit===e.source_commit&&Array.isArray(I.activation_delta.parents),"Complete Root-observed activation commit delta");
same(I.activation_delta.parents,[e.base_commit],"One exact clean-base parent");
const delta=I.activation_delta.changes;
req(Array.isArray(delta)&&delta.length===2&&new Set(delta.map(d=>d.path)).size===2,"Exactly two authorized activation paths");
const workflowDelta=delta.find(d=>d.path===spec.workflow.active_path),activationDelta=delta.find(d=>d.path===spec.workflow.activation_path);
req(workflowDelta&&workflowDelta.before===null&&workflowDelta.after&&workflowDelta.after.sha===FIXED.host_workflow.computed_git_blob,"Add exact reviewed workflow only");
req(activationDelta&&activationDelta.before&&activationDelta.before.sha===FIXED.inactive_activation.computed_git_blob&&activationDelta.after&&activationDelta.after.sha===norm(I.activation.record).computed_git_blob,"Replace only exact current-inactive activation");
const logBody=rawText(I.original_log,"Whole genuine current job LOG"),logRecord=norm(I.original_log.record);
req(safeInt(I.original_log_acquisition_requests,1),"Explicit original LOG acquisition count; uniqueness is not invented");
req(I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false,"Current output archive payload remains unrequested and unheld");
const lines=logBody.split("\n"),clean=line=>line.replace(/\r$/,"").replace(/^[ \t]*(?:\uFEFF[ \t]*)?/,"").replace(/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(?:\.\d+)?Z[ \t]+/,"");
function marker(name){
 const prefix=name+" ",rows=lines.map(clean).filter(l=>l.startsWith(prefix));
 req(rows.length<=1,"At most one exact original marker "+name);
 if(!rows.length)return null;
 const raw=rows[0].slice(prefix.length),bytes=U.utf8Encode(raw,4194304);
 return {raw,record:U.rawIdentity(bytes),value:U.parseLosslessJSON(raw).value,frame_bytes:U.utf8Encode(rows[0]+"\n",4194304).length};
}
const source=marker("A0_CONSUMER25_SOURCE"),custody=marker("A0_CONSUMER25_CUSTODY"),hostFailure=marker("A0_CONSUMER25_HOST_FAILURE"),attemptMarker=marker("A0_CONSUMER25_ATTEMPT");
if(source){
 const s=source.value;
 fields(s,["status","source_commit","selected_files","new_compiles","full_audits","official_replays","full_endpoints","explicit_arguments","accepted_pairs","accepted_sidecars","direct_inputs","compiler_version_calls","accepted_dependency_native_calls","project_objects_from177_installed","provider_requests","observed_free_bytes_before_intake"],"Literal source marker");
 req(s.status==="EXACT_SOURCE_GATE_PASSED"&&s.source_commit===e.source_commit&&s.selected_files===51,"Current exact source preflight before intake");
 req(s.new_compiles===1&&s.full_audits===1&&s.official_replays===1&&s.full_endpoints===2&&s.explicit_arguments===25&&s.accepted_pairs===39&&s.accepted_sidecars===38&&s.direct_inputs===117,"Exact one-consumer/full13+12/117-input source plan");
 for(const k of ["compiler_version_calls","accepted_dependency_native_calls","project_objects_from177_installed","provider_requests"])req(s[k]===0,"Preflight zero extra action "+k);
 req(safeInt(s.observed_free_bytes_before_intake)&&s.observed_free_bytes_before_intake>=spec.limits.minimum_free_bytes_before_intake,"Genuine observed pre-intake disk gate");
 req(steps.source.conclusion==="success","Original source marker agrees with successful source step");
}
if(hostFailure)req(obj(hostFailure.value)&&typeof hostFailure.value.type==="string"&&typeof hostFailure.value.message==="string","Whole original host failure type/message");
const c=custody?custody.value:null;let completeCustody=false;
if(c){
 fields(c,["status","binding_record","files","unverified_files","custody_errors","whole_current_runtime_artifact_verified","exact_runtime_archive_verified","request_counts","fallback_upload_paths","native_acceptance_claimed"],"Literal custody marker");
 req(["COMPLETE_OUTPUT_INVENTORY","PARTIAL_DIAGNOSTIC_CUSTODY_NO_ACCEPTANCE"].includes(c.status)&&safeInt(c.files)&&c.files<=spec.limits.collection_file_limit&&safeInt(c.unverified_files)&&safeInt(c.custody_errors)&&Array.isArray(c.fallback_upload_paths)&&c.native_acceptance_claimed===false,"Bounded complete or diagnostic custody observation");
 req(typeof c.whole_current_runtime_artifact_verified==="boolean"&&typeof c.exact_runtime_archive_verified==="boolean","Explicit original whole-carrier/runtime flags");
 req(norm(c.binding_record).bytes>0&&norm(c.binding_record).bytes<=spec.limits.small_json_bytes,"Bounded reported primary binding identity");
 if(c.request_counts!==null){
  fields(c.request_counts,["current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers"],"Original current request counters");
  for(const n of Object.values(c.request_counts))req(safeInt(n)&&n<=1,"At most one current request per authorized role");
  req(c.request_counts.parent_storage_transfers<=c.request_counts.parent_archive_endpoint_requests,"Storage follows parent endpoint");
 }
 completeCustody=c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.unverified_files===0&&c.custody_errors===0&&empty(c.fallback_upload_paths);
 if(completeCustody)req(steps.collect.conclusion==="success","Complete custody agrees with successful collection");
}
const artifacts=original(I.artifacts_metadata_original,"Whole genuine current artifact metadata");
req(Array.isArray(artifacts.artifacts)&&artifacts.total_count===artifacts.artifacts.length&&artifacts.total_count<=1,"At most the one actual primary; host creates no optional compact");
const primaryName="a0-consumer25-exact39-"+e.run_id+"-"+e.attempt;let primary=null;
for(const a of artifacts.artifacts){
 req(a.name===primaryName&&safeInt(a.id,1)&&a.id!==p.artifact.id&&safeInt(a.size_in_bytes,1)&&a.expired===false&&typeof a.digest==="string"&&/^sha256:[0-9a-f]{64}$/.test(a.digest),"Whole current primary identity from original metadata");
 req(a.workflow_run.id===e.run_id&&a.workflow_run.head_sha===e.source_commit&&a.workflow_run.head_branch===spec.branch,"Current output exact run/source/branch");
 req(logBody.includes("Artifact ID is "+a.id)&&logBody.includes(a.digest.slice(7)),"Original upload receipt joins exact artifact ID/hash");
 primary=a;
}
if(primary)req(steps.upload.conclusion==="success","Observed primary requires successful original upload");
else req(steps.upload.conclusion!=="success","Absent primary metadata cannot become a successful upload");

const native=original(I.native_decoder,"Whole saved unchanged generic native decoder result"),bindings=original(I.binding_decoder,"Whole saved A0 binding/117th-validation decoder result");
U.assertIdentity(norm(native.original_log),logRecord,"Native extraction uses the same exact original LOG");
U.assertIdentity(norm(bindings.original_log),logRecord,"Binding/copy extraction uses the same exact original LOG");
req(native.schema==="p196-original18-native-raw-decoder-result-v1"&&Array.isArray(native.files)&&native.files.length<=24&&native.file_count===native.files.length,"Literal bounded native extraction index");
req(Array.isArray(native.errors)&&Array.isArray(native.missing_members)&&Array.isArray(native.incomplete_transfers)&&Array.isArray(native.summary_checks),"Complete native extraction diagnostics remain present");
req(native.native_acceptance===false&&native.provider_requests===0&&native.archive_requests===0&&native.native_actions===0,"Native decoder adds no proof/provider/native action");
const expectedNative=spec.native_success_members.slice();
req(expectedNative.length===24&&new Set(expectedNative).size===24,"Exactly24 literal native originals with no compiler-version bundle");
req(new Set(native.files.map(f=>f.member)).size===native.files.length,"Native extraction-index bijection");
const nativeFiles={},nativeValues={};
for(const file of native.files){
 req(expectedNative.includes(file.member)&&typeof file.base64==="string","Only literal native24 member names with canonical original bytes");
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
const completeNative24=nativeTransportComplete&&native.files.length===24&&expectedNative.every(n=>own(nativeFiles,n));



const exportCfg=spec.host_binding_export;
same(exportCfg.members,["receipts/current-component-binding.json","receipts/host-input-validation.original.json"],"Literal distinct binding/117th-validation member roles");
req(bindings.schema==="p196-a0-consumer25-host-binding-validation-originals-decoded-v1"&&bindings.source_commit===e.source_commit&&bindings.run_id===e.run_id&&bindings.attempt===1,"Separate binding/117th-validation decoder current execution");
req(Array.isArray(bindings.files)&&bindings.files.length<=2&&new Set(bindings.files.map(f=>f.member)).size===bindings.files.length&&Array.isArray(bindings.incomplete)&&bindings.incomplete.length<=2&&Array.isArray(bindings.reports)&&bindings.reports.length<=1,"Complete bounded binding/117th-validation extraction diagnostics");
req(bindings.native_raw_members_added===0&&bindings.native_acceptance===false&&bindings.missing_bytes_synthesized===0,"Separate decoder adds no native members, proof or missing bytes");
const bindingFrames=[];
for(const line of lines.map(clean)){
 const m=/^A0_CONSUMER25_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT) (\{.*\})$/.exec(line);
 if(m)bindingFrames.push({kind:m[1],line,value:U.parseLosslessJSON(m[2]).value});
}
req(bindings.frame_count===bindingFrames.length&&bindings.frame_bytes===bindingFrames.reduce((n,r)=>n+U.utf8Encode(r.line+"\n").length,0)&&bindings.frame_count<=180&&bindings.frame_bytes<=exportCfg.console_bytes,"Exact bounded original binding/117th-validation console frame accounting");
const actualReports=bindingFrames.filter(f=>f.kind==="EXPORT").map(f=>f.value);
same(bindings.reports,actualReports,"Saved separate decoder report is the exact original EXPORT marker");
const originalBindings={};
for(const f of bindings.files){
 const slot=exportCfg.members.indexOf(f.member);
 req(slot>=0&&f.transfer_id===exportCfg.first_transfer_id+slot&&typeof f.body==="string","Exact binding/117th-validation transfer slot");
 const bytes=U.utf8Encode(f.body,exportCfg.per_file_bytes),record=U.rawIdentity(bytes);
 U.assertIdentity(record,norm(f.record),"Complete original binding/117th-validation bytes "+f.member);
 req(bytes.length>0,"Present binding/117th-validation is a whole nonempty JSON original");
 const rows=bindingFrames.filter(r=>r.value.transfer_id===f.transfer_id);
 const begin=rows.filter(r=>r.kind==="BEGIN"),complete=rows.filter(r=>r.kind==="COMPLETE"),chunks=rows.filter(r=>r.kind==="CHUNK");
 req(begin.length===1&&complete.length===1&&rows[0]===begin[0]&&rows[rows.length-1]===complete[0],"Exact ordered present binding/117th-validation BEGIN and COMPLETE");
 const b=begin[0].value,z={...complete[0].value};delete z.status;
 same(b,z,"Separate binding/117th-validation complete header equals BEGIN");
 req(complete[0].value.status==="COMPLETE_ORIGINAL_BYTES"&&b.schema===exportCfg.schema&&b.member===f.member&&b.source_commit===e.source_commit&&b.run_id===String(e.run_id)&&b.attempt==="1"&&b.native_acceptance_claimed===false,"Original binding/117th-validation header current source and string run");
 U.assertIdentity(norm(b.record),record,"Binding/117th-validation original header byte identity");
 req(b.chunk_raw_bytes===exportCfg.chunk_raw_bytes&&b.chunks===Math.ceil(bytes.length/exportCfg.chunk_raw_bytes)&&chunks.length===b.chunks,"Complete exact binding/117th-validation chunk count");
 const reconstructed=new Uint8Array(bytes.length);
 for(let j=0;j<chunks.length;j++){
  const v=chunks[j].value;
  req(v.member===f.member&&v.transfer_id===f.transfer_id&&v.index===j&&v.count===b.chunks&&typeof v.base64==="string"&&v.base64.length<=exportCfg.chunk_base64_bytes,"Canonical ordered separate binding/117th-validation chunk");
  const chunk=U.decodeCanonicalBase64(v.base64);
  req(chunk.length===Math.min(exportCfg.chunk_raw_bytes,bytes.length-j*exportCfg.chunk_raw_bytes),"Exact separate chunk extent");
  reconstructed.set(chunk,j*exportCfg.chunk_raw_bytes);
 }
 req(U.equalBytes(reconstructed,bytes),"Complete binding/117th-validation output joins original console chunks without reserialization");
 originalBindings[f.member]={record,body:f.body,value:U.parseLosslessJSON(f.body).value};
}
req(bindings.raw_bytes===bindings.files.reduce((n,f)=>n+norm(f.record).bytes,0)&&bindings.raw_bytes<=exportCfg.total_original_bytes,"Exact aggregate separate original bytes");
const haveBoth=exportCfg.members.every(n=>own(originalBindings,n));
req(bindings.status===(haveBoth&&bindings.incomplete.length===0?"BOTH_BINDING_AND_HOST_INPUT_VALIDATION_ORIGINALS_COMPLETE":"ONLY_GENUINELY_COMPLETE_BINDING_VALIDATION_ORIGINALS_RETURNED"),"Honest complete versus partial binding/117th-validation decoder status");
let exportReport=null,exportReportRecord=null,completeBindingExport=false;
if(bindings.reports.length){
 const frame=bindings.reports[0],r=frame.report;
 req(frame.schema===exportCfg.schema&&frame.receipt===exportCfg.receipt&&r&&r.schema===exportCfg.schema,"Literal whole binding/117th-validation export report schema and receipt");
 norm(frame.record);exportReportRecord=norm(frame.record);exportReport=r;
 req(r.source_commit===e.source_commit&&r.run_id===String(e.run_id)&&r.attempt==="1","Original exporter current execution strings");
 same(r.caps,exportCfg,"Original exporter retains all literal finite caps");
 req(r.native_acceptance_claimed===false&&r.native_raw_members_added===0&&r.original_bytes_rewritten===0&&r.missing_originals_synthesized===0&&r.provider_requests===0&&r.native_processes===0,"Exporter reports no native members, synthesis, provider or native action");
 req(Array.isArray(r.missing_originals)&&Array.isArray(r.export_errors)&&safeInt(r.raw_original_bytes_read)&&r.raw_original_bytes_read>=bindings.raw_bytes&&r.raw_original_bytes_read<=exportCfg.total_original_bytes,"Original bounded full or partial export accounting");
 req(r.raw_frame_console_bytes===bindingFrames.filter(x=>x.kind!=="EXPORT").reduce((n,x)=>n+U.utf8Encode(x.line+"\n").length,0),"Original exporter reports its pre-EXPORT frame byte total");
 same(Object.keys(r.files).sort(),bindings.files.map(f=>f.member).sort(),"Exporter and decoder exact complete member bijection");
 for(const f of bindings.files)U.assertIdentity(norm(r.files[f.member]),norm(f.record),"Export report exact complete file "+f.member);
 req(r.missing_originals.every(n=>exportCfg.members.includes(n)&&!own(r.files,n))&&new Set(r.missing_originals).size===r.missing_originals.length,"Missing originals remain explicit and never supplied");
 completeBindingExport=haveBoth&&empty(bindings.incomplete)&&empty(r.missing_originals)&&empty(r.export_errors)&&r.status==="BOTH_CURRENT_BINDING_AND_HOST_INPUT_VALIDATION_ORIGINALS_EXPORTED";
 if(completeBindingExport)req(r.raw_original_bytes_read===bindings.raw_bytes,"Successful exporter exact raw total");
 else req(r.status==="PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE","Partial original exporter never claims both originals");
}


const currentBinding=originalBindings[exportCfg.members[0]]||null,inputValidationOriginal=originalBindings[exportCfg.members[1]]||null;
const outRoot=safeAbs(I.runner_temp)?I.runner_temp+"/"+spec.paths.output_directory:null;
const directRoots=safeAbs(I.runner_temp)?{input_root:I.runner_temp+"/"+spec.paths.inputs_directory,runtime_root:I.runner_temp+"/"+spec.paths.runtime_directory}:null;
const expectedCustody=physical=>{
 req(outRoot!==null,"Current protected custody needs genuine runner paths");
 return [
  {path:outRoot+"/"+spec.paths.archive,record:nativePin(physical),role:"WHOLE_GENUINE_RUNTIME_COMPACT_PROVIDER_ARTIFACT"},
  {path:outRoot+"/"+spec.paths.runtime_zip,record:nativePin(spec.runtime_archive_record),role:"EXACT_ORIGINAL_R95_ZIP"},
  {path:outRoot+"/"+spec.paths.selected38_zip,record:nativePin(spec.data.selected38_archive),role:"COMPLETE_SELECTED38_DATA_REASSEMBLY"},
  {path:outRoot+"/data/ray-transport.original.json",record:nativePin(spec.data.ray_transport.record),role:"COMPLETE_ACCEPTED_RAY_TRANSPORT"},
  {path:outRoot+"/parent177/compact-creation.original.json",record:nativePin(p.creation_record),role:"GENUINE_COMPACT_CREATION_ORIGINAL"},
  {path:outRoot+"/parent177/compact-bindings.original.json",record:nativePin(p.compact_binding_record),role:"GENUINE_COMPLETE_COMPACT_BINDING"},
  {path:outRoot+"/parent177/primary-artifact-bindings.original.json",record:nativePin(p.primary_binding_record),role:"GENUINE_COMPLETE_PRIMARY_BINDING"}
 ];
};
let physicalTransport=null,materialization=null;
function observePhysical(record,label){
 const r=norm(record);
 req(r.bytes===p.artifact.bytes&&r.sha256===p.artifact.sha256,label+" is the actual physical provider wrapper, not the virtual inner ZIP");
 if(physicalTransport)U.assertIdentity(r,physicalTransport,label+" same current physical transport");
 else physicalTransport=r;
 return r;
}
if(currentBinding){
 req(directRoots!==null&&source!==null,"Original binding follows observed runner paths and successful source preflight");
 const b=currentBinding.value;fields(b,scope.binding_keys,"Exact22 current native binding");
 observePhysical(b.physical_transport_record,"Current binding");
 const custodyFiles=expectedCustody(physicalTransport);
 const expected={...nativeTemplate,state:spec.component.active_binding_state,...exec5(e),workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,
  root_source_review:norm(I.root_source_review.record).computed_git_blob,current_host_source_review:norm(I.root_source_review.record).computed_git_blob,
  ...directRoots,host_input_validation_record:nativePin(b.host_input_validation_record),physical_transport_record:nativePin(physicalTransport),custody_files:custodyFiles};
 same(b,expected,"Current binding has only genuine authorized execution/materialization substitutions");
 req(norm(b.host_input_validation_record).bytes>0&&norm(b.host_input_validation_record).bytes<=spec.host_binding_export.per_file_bytes,"Bounded expected whole117th original identity");
 if(inputValidationOriginal)U.assertIdentity(norm(b.host_input_validation_record),inputValidationOriginal.record,"Binding joins the complete separate117th original");
 materialization={...directRoots,custody_files:custodyFiles};
}
if(inputValidationOriginal){
 req(directRoots!==null&&source!==null,"Original117th validation follows genuine current paths and source preflight");
 const v=inputValidationOriginal.value;fields(v,scope.host_input_validation.required_fields,"Exact22 genuine current117th validation");
 req(v.schema===scope.host_input_validation.schema&&v.status===scope.host_input_validation.status,"Exact original117th schema/status");
 same(v.current_execution,exec5(e),"Current117th original five execution fields");
 req(v.root_host_source_review===norm(I.root_source_review.record).computed_git_blob,"Current117th uses the same Root source approval");
 for(const [field,role]of [["accepted38_manifest_record","accepted38_manifest"],["accepted38_admission_record","accepted38_admission"],["accepted38_publication_record","accepted38_publication_index"],["generic399_admission_record","adoption399"]])U.assertIdentity(norm(v[field]),norm(scope.authorities[role]),"Exact copied authority "+field);
 same(byteMap(v.accepted_context_identity),byteMap(scope.accepted_context),"Exactly78 copied source/object files, with no177 target object");
 same(byteMap(v.accepted_sidecar_identity),byteMap(scope.accepted_sidecar_custody),"Exactly38 old sidecars outside native context");
 req(norm(v.runtime_manifest_record).sha256===scope.runtime.manifest_sha256&&norm(v.runtime_manifest_record).bytes>0&&norm(v.runtime_manifest_record).bytes<=spec.limits.runtime_manifest_bytes&&v.checker_source_commit===scope.runtime.checker_commit,"Genuine R95 manifest and fixed checker source");
 same(byteMap(v.runtime_core_records),Object.fromEntries(scope.runtime.required_original_core.map(r=>[r.role,norm(r)])),"Exact original runtime core identities; no compiler-version call");
 req(v.all_direct_inputs_authenticated===true&&v.accepted_source_object_pairs===39&&v.sidecars_outside_native_context===38&&v.accepted_dependency_native_calls===0&&v.provider_requests_by_component===0&&v.current_native_attempts===0&&v.native_acceptance_claimed===false,"Genuine117th authenticates DATA/runtime without accepted native work or proof credit");
 observePhysical(v.physical_transport_record,"Current117th validation");
 const custodyFiles=expectedCustody(physicalTransport);
 same(v.protected_custody_files,custodyFiles,"Exactly seven original protected custody files and roles");
 materialization={...directRoots,custody_files:custodyFiles};
}
if(materialization){
 const work=I.runner_temp+"/"+scope.paths.work_directory,overlap=(a,b)=>a===b||a.startsWith(b+"/")||b.startsWith(a+"/");
 req(safeAbs(materialization.input_root)&&safeAbs(materialization.runtime_root)&&!overlap(materialization.input_root,materialization.runtime_root)&&!overlap(materialization.input_root,work)&&!overlap(materialization.runtime_root,work),"Distinct actual input/runtime/native-work roots");
 req(materialization.custody_files.length===7&&new Set(materialization.custody_files.map(x=>x.path)).size===7,"Exactly seven distinct protected whole files");
 for(const item of materialization.custody_files)req(safeAbs(item.path)&&item.path.startsWith(outRoot+"/")&&!overlap(item.path,work)&&norm(item.record).bytes<=scope.limits.carrier_max_bytes,"Bounded protected whole file outside native work");
}
const parentNative=nativeValues["a0-consumer25-parent-validation.json"]||null,runtimeNative=nativeValues["runtime-original-validation.json"]||null;
const attempt=nativeValues["attempt-result.json"]||null,acceptance=nativeValues["a0-consumer25-acceptance.json"]||null;
const successState="A0_CONSUMER25_COMPLETE_TWO_ENDPOINTS_ACCEPTED",row=scope.targets[0];
if(parentNative){
 req(parentNative.schema==="p196-a0-consumer25-exact39-parent-validation-v1"&&parentNative.status==="EXACT39_PAIRS_AND38_SEPARATE_SIDECARS_RESTORED","Literal native accepted39 restoration original");
 same(parentNative.current_execution,exec5(e),"Restoration original current execution");
 same(byteMap(parentNative.accepted_context_identity),byteMap(scope.accepted_context),"Native restoration retains exact accepted78 byte map");
 same(byteMap(parentNative.accepted_sidecar_identity),byteMap(scope.accepted_sidecar_custody),"Native restoration retains exact separate38 sidecars");
 same(byteMap(parentNative.restored_context_epoch),byteMap(scope.accepted_context),"Restored39/78 complete original byte identities");
 const initialPins={...byteMap(scope.accepted_context),[row.context_source]:norm(row.source),[row.context_audit]:norm(row.audit)};
 same(byteMap(parentNative.initial_context_epoch),initialPins,"Only selected new source/audit enters39/80 initial context");
 req(Object.keys(parentNative.restored_object_epoch).length===39&&parentNative.accepted_dependency_native_calls===0&&parentNative.sidecar_context_installations===0&&parentNative.provider_requests_by_component===0&&parentNative.canonical_ledger_written===false,"No restored-object rerun, sidecar installation or ledger mutation");
 if(inputValidationOriginal)U.assertIdentity(norm(parentNative.input_validation_record),inputValidationOriginal.record,"Native restoration joins whole current117th original");
 if(physicalTransport)U.assertIdentity(norm(parentNative.physical_transport_record),physicalTransport,"Native restoration joins physical current wrapper");
}
if(runtimeNative){
 req(runtimeNative.schema==="p196-a0-consumer25-original-runtime-validation-v1"&&runtimeNative.status==="EXACT_R95_TREE_AND_ORIGINAL_RUNTIME36_CORE_BYTES_AUTHENTICATED","Genuine original-byte runtime observation");
 req(runtimeNative.compiler_version_processes===0&&runtimeNative.tool_builds===0&&runtimeNative.compatibility_inferred===false,"Runtime authentication does not infer compatibility or invoke support/version work");
 if(inputValidationOriginal)U.assertIdentity(norm(runtimeNative.manifest_record),norm(inputValidationOriginal.value.runtime_manifest_record),"Native runtime joins current117th manifest");
}
if(attempt){
 req(attempt.schema==="p196-a0-consumer25-attempt-v1"&&[successState,"FAILED_NO_A0_CONSUMER25_ACCEPTANCE"].includes(attempt.status),"Literal current native attempt outcome");
 same(attempt.current_execution,exec5(e),"Attempt original current execution");
 same(attempt.counts,COUNTS,"Attempt fixed one-consumer scope");
 req(Array.isArray(attempt.completed_stage_records)&&attempt.completed_stage_records.length<=3&&obj(attempt.accepted_fresh_modules)&&obj(attempt.present_fresh_objects)&&Array.isArray(attempt.raw_export_errors),"Bounded genuine attempted stages and current object maps");
 for(const [i,st]of attempt.completed_stage_records.entries()){
  req(st.name===scope.stage_order[i].name&&st.kind===scope.stage_order[i].kind&&st.module===row.module&&st.classification==="NEW_SOURCE"&&["PASS","FAILED"].includes(st.status),"Original stage sequence is compile, full audit, official replay");
  const name="stage-results/"+st.name+".json";if(own(nativeFiles,name))U.assertIdentity(norm(st.record),nativeFiles[name].record,"Attempt original stage-result byte join");
 }
 for(const name of [...Object.keys(attempt.accepted_fresh_modules),...Object.keys(attempt.present_fresh_objects)])req(name===row.module,"No unrelated module enters attempted result");
 req(attempt.accepted_dependency_native_calls===0&&attempt.compiler_version_processes===0&&attempt.provider_requests_by_component===0&&attempt.canonical_ledger_written===false&&attempt.partial_objects_are_not_acceptance===true&&attempt.completed_prefix_requires_separate_root_and_peer_admission===true,"Attempt never grants an external admission or reruns accepted work");
 req(attempt.native_costs.active_cap_seconds===180&&attempt.native_costs.prior_consumer_attempts===0&&attempt.native_costs.accepted_dependency_native_calls===0,"Current measured costs retain the fixed180/prior0 envelope");
 if(inputValidationOriginal&&attempt.input_validation_record!==null)U.assertIdentity(norm(attempt.input_validation_record),inputValidationOriginal.record,"Attempt current117th original identity");
 req(attemptMarker!==null,"Present attempt original has its exact exported marker");
 const am=attemptMarker.value;
 fields(am,["status","stages","accepted_fresh_modules","failure","aggregate_active_seconds","accepted_dependency_native_calls","provider_requests_by_component"],"Literal native attempt marker");
 req(am.status===attempt.status&&am.stages===attempt.completed_stage_records.length&&am.accepted_dependency_native_calls===0&&am.provider_requests_by_component===0,"Attempt marker exact status/counts");
 same(am.accepted_fresh_modules,Object.keys(attempt.accepted_fresh_modules).sort(),"Attempt marker exact current candidate names");
 same(am.failure,attempt.failure,"Attempt marker original failure");
 same(am.aggregate_active_seconds,attempt.native_costs.aggregate_active_seconds,"Lossless original active duration, never a rounded or inferred replacement");
}
if(acceptance){
 req(acceptance.schema==="p196-a0-consumer25-scoped-acceptance-v1"&&acceptance.status===successState,"Literal full25 candidate receipt");
 same(acceptance.current_execution,exec5(e),"Candidate current execution");
 same(acceptance.counts,COUNTS,"Candidate exact context/scope counts");
 same(acceptance.stage_order,scope.stage_order,"Candidate original compile-audit-replay order");
 req(Object.keys(acceptance.accepted_parent_context).length===78&&Object.keys(acceptance.accepted_parent_objects).length===39&&Object.keys(acceptance.initial_context).length===80&&Object.keys(acceptance.final_context).length===81&&Object.keys(acceptance.final_context).filter(n=>n.endsWith(".olean")).length===40,"Candidate exact39/78 to39/80 to40/81 contexts");
 req(acceptance.source_and_audit_bytes_unchanged===true&&acceptance.accepted_dependency_native_calls===0&&acceptance.compiler_version_processes===0&&acceptance.provider_requests_by_component===0&&acceptance.canonical_ledger_written===false&&acceptance.new_global_resolution===false,"Candidate scoped acceptance without extra work or global claim");
 if(inputValidationOriginal)U.assertIdentity(norm(acceptance.input_validation_record),inputValidationOriginal.record,"Candidate current117th original");
 if(physicalTransport)U.assertIdentity(norm(acceptance.physical_transport_record),physicalTransport,"Candidate same physical transport");
}
const nativeReady=haveBoth&&completeBindingExport&&source!==null&&physicalTransport!==null&&materialization!==null&&actualPathsObserved;
const fullHostCandidate=e.terminal_outcome==="SUCCESS";
if(fullHostCandidate){
 req(source!==null&&hostFailure===null&&primary!==null&&completeCustody&&c.whole_current_runtime_artifact_verified===true&&c.exact_runtime_archive_verified===true,"Successful current source/whole-carrier/runtime/custody/primary boundary");
 same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},"Exactly one current metadata request, parent endpoint and storage transfer");
 req(nativeReady&&completeNative24&&parentNative!==null&&runtimeNative!==null&&attempt!==null&&acceptance!==null,"Success requires every one of24 native and both separate original bodies");
 req(attempt.status===successState&&attempt.failure===null&&attempt.last_started_stage==="03_default_official_replay"&&attempt.completed_stage_records.length===3&&attempt.completed_stage_records.every(s=>s.status==="PASS")&&empty(attempt.raw_export_errors),"Complete three-stage consumer outcome");
 same(Object.keys(attempt.accepted_fresh_modules),[row.module],"Only the full current consumer is a native candidate");
 same(attempt.accepted_fresh_modules,acceptance.accepted_fresh_modules,"Attempt and acceptance share the full25 candidate");
}


const bridge=nativeReady?{
 host_controller_record:FIXED.host_source,host_run_binding_record:norm(I.activation.record),original_job_log_record:logRecord,
 decoder_record:PROTOCOL.generic_decoder,binding_decoder_record:norm(I.binding_decoder.record),
 host_source_review:norm(I.root_source_review.record).computed_git_blob,host_actual_output_review:null,
 source_commit:e.source_commit,base_commit:e.base_commit,run_id:e.run_id,job_id:e.job_id,attempt:e.attempt,terminal_outcome:e.terminal_outcome,
 workflow_name:spec.workflow.name,job_name:spec.workflow.job_key,os_defpath:I.os_defpath,runner_temp:I.runner_temp,
 component_binding_original:{record:currentBinding.record,body:currentBinding.body},
 host_input_validation_original:{record:inputValidationOriginal.record,body:inputValidationOriginal.body},
 physical_transport_expected:physicalTransport,materialization_paths:materialization,
 raw_file_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record]))
}:null;
if(bridge)fields(bridge,api.native_external_expected_fields,"Exact unchanged22-field native bridge");
return {
 schema:"p196-a0-consumer25-runtime408-actual-host-review-v1",
 status:fullHostCandidate?"MATCHED_CURRENT_A0_CONSUMER25_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION":"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_A0_ADMISSION",
 execution:e,terminal_conclusion:job.conclusion,selected:FIXED,protocol_sources:PROTOCOL,
 root_source_review_record:norm(I.root_source_review.record),fresh_clearance_record:norm(I.fresh_clearance.record),
 activation_record:norm(I.activation.record),original_job_log_record:logRecord,original_log_acquisition_requests:I.original_log_acquisition_requests,
 terminal_run_record:norm(I.terminal_run.record),terminal_jobs_record:norm(I.terminal_jobs.record),artifact_metadata_record:norm(I.artifacts_metadata_original.record),
 decoder_record:norm(I.native_decoder.record),binding_decoder_record:norm(I.binding_decoder.record),
 source_marker:source,custody_marker:custody,host_failure_marker:hostFailure,native_attempt_marker:attemptMarker,
 source_counts:{supplied:48,preflight:51,runtime:52},selected_source_records:expectedSourceMap,
 native_raw_count:native.files.length,expected_success_native_raw_count:24,complete_native24:completeNative24,native_transport_complete:nativeTransportComplete,
 native_raw_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record])),
 missing_success_native_members:expectedNative.filter(n=>!own(nativeFiles,n)),
 native_decoder_diagnostics:{status:native.status,errors:native.errors,missing_members:native.missing_members,incomplete_transfers:native.incomplete_transfers,summary_checks:native.summary_checks},
 separate_original_count:bindings.files.length,separate_original_records:Object.fromEntries(Object.entries(originalBindings).map(([n,r])=>[n,r.record])),
 missing_separate_originals:exportCfg.members.filter(n=>!own(originalBindings,n)),incomplete_separate_transfers:bindings.incomplete,
 complete_binding_validation_export:completeBindingExport,separate_export_report:exportReport,separate_export_report_record:exportReportRecord,
 native_attempt_record:nativeFiles["attempt-result.json"]?.record||null,native_candidate_acceptance_record:nativeFiles["a0-consumer25-acceptance.json"]?.record||null,
 current_primary_artifact:primary?{id:primary.id,name:primary.name,bytes:primary.size_in_bytes,sha256:primary.digest.slice(7)}:null,
 current_complete_binding_record:c?norm(c.binding_record):null,complete_custody:completeCustody,
 whole_current_runtime_artifact_verified:c?c.whole_current_runtime_artifact_verified:null,exact_runtime_archive_verified:c?c.exact_runtime_archive_verified:null,
 observed_request_counts:c?c.request_counts:null,
 physical_transport_record:physicalTransport,protected_custody_files:materialization?materialization.custody_files:null,
 host_input_validation_original_record:inputValidationOriginal?inputValidationOriginal.record:null,
 native_context_counts:COUNTS,native_stage_order:scope.stage_order,prior_native_costs:scope.prior_native_costs,
 parent_runtime_authority_record:FIXED.parent_authority,parent_runtime_execution:exec5(p),parent_runtime_artifact:p.artifact,
 parent177_target_objects_installed_into_native:0,parent177_mathematical_credit:0,
 native_verifier_ready:nativeReady,native_input_bridge:bridge,
 bridge_post_save_requirement:"Set only host_actual_output_review to the exact Git identity of this whole saved outer result before invoking the separately reviewed native reader.",
 output_policy:{primary_only:true,optional_companion_created_by_this_host:false},
 current_output_archive_body_requests:0,current_output_archive_bodies_held:false,
 artifact_only_records:["artifact-bindings.json","receipts/host-result.json","receipts/source-preflight.json","receipts/runtime-storage-before-expansion.json","receipts/runtime-retirement.json","receipts/exact39-materialization.json","complete primary archive and new binary object payloads"],
 mathematical_admission:false,current_project_object_admission:false,canonical_ledger_entries_added:0,new_global_resolution:false,
 actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0,missing_original_bytes_synthesized:0,
 qualification:"This pure outer reader joins genuine current source/activation/metadata/LOG and complete observed transport originals. It preserves exact absent/partial originals and does not infer a measured zero native-attempt count from missing frames. The closed A0 native reader remains required for process, epoch, full13+12, resource and same-object replay predicates; Root and independent admission remain separate. The historical177 compact contributes only runtime custody. Its objects do not enter the exact39 native context. Current primary/binding/other unexported bodies remain artifact-only. No new compact, payload hash computation, proof execution or source/actual gate replay is performed here.",
 checks,check_count:checks.length
};
}
