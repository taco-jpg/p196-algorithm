function verifyIndependentA0Genuine408BindingSource(input,U) {
"use strict";
const checks=[],C=(p,label)=>{if(!p){const e=new Error(label);e.completed_checks=checks;throw e;}checks.push({id:checks.length+1,pass:true,label});};
const keys=x=>Object.keys(x).sort(),canonical=x=>Array.isArray(x)?"["+x.map(canonical).join(",")+"]":x!==null&&typeof x==="object"?"{"+keys(x).map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}":JSON.stringify(x),eq=(a,b)=>canonical(a)===canonical(b),id=b=>U.rawIdentity(U.utf8Encode(b,33554432));
const auth=(w,name,git)=>{C(w&&typeof w.body==="string",name+" whole body");C(w.record&&Number.isSafeInteger(w.record.bytes)&&/^[0-9a-f]{40}$/.test(w.record.computed_git_blob)&&/^[0-9a-f]{64}$/.test(w.record.sha256),name+" complete identity");C(eq(id(w.body),w.record),name+" whole byte/Git/SHA");if(git)C(w.record.computed_git_blob===git,name+" exact selected Git");return w.body;};
C(input.schema==="p196-independent-a0-genuine408-binding-source-input-v1","independent source input schema");
const R=input.review_material,I=JSON.parse(auth(input.author_input,"assembled author source","df723e87b3d1b1d7776fd3b101df4f765e19391e"));
C(input.author_input.availability==="ASSEMBLY_ONLY_FROM_FIVE_AUTHENTICATED_SOURCE_PARTS","author input remains assembly-only");
C(I.schema==="p196-a0-consumer25-genuine408-binding-source-input-v1","author input schema");
auth(R.utility,"byte utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
const sourceManifest=JSON.parse(auth(input.author_input_manifest,"five-part source manifest","0ee34a74dce6d4d0be38591ac6e04f3bb7991e33"));
auth(input.author_input_loader,"source loader retained without gate","321392210d5b0763a322e997b95cd3f7fb55c103");
C(sourceManifest.part_count===5&&eq(sourceManifest.complete_input_record,input.author_input.record),"complete five-part source identity");
C(keys(I.pool).length===37,"complete37 source pool");
for(const [git,w] of Object.entries(I.pool))auth(w,"pool "+git,git);
const before={host:"66357427ca48f2a531bd2d2c484d29a9f8529256",spec:"2fb19c7f721f3754a990e1ed5ab1f4d4fe39f479",workflow:"d8cd9595cee3fb7ddfb46d6815406b79a0484a1e",inactive:"b206dd7c4b3f1daad6d192094a6be7a3a4ec6451",api:"b8925aa4723bfd20ffd3c45b61f5658e8ce6d223",contract:"fc8a442e0d7455b1d68f86f055bc3e6024a46e95",parent_template:"d279a4a995fb5d96122ebffadb5c564dbb427b85"};
const after={host:"7523bdaa88f248c462d7122ce10600ca7cedda9a",spec:"6f85dc5509b5e2422bdc6f91ced44f5c75e81424",workflow:"700d3204f148e99ae683b56741d4ff8779ffa037",inactive:"4e48dc61b01567a5f0cebb5090a69f650f232fd1",api:"a7e5c58541d903b51dd931b5659274a3fcf9f2c2",authority:"85ff0b43d7ba754e9198fb71efd02ab73673de05",contract:"7687b1e3fe7b1c1b58504be8a1afbe29f969f9d8"};
C(eq(I.before,before)&&eq(I.after,after),"exact old and new role maps");
const body=g=>I.pool[g].body,record=g=>I.pool[g].record,parse=g=>JSON.parse(body(g));
const S=parse(after.spec),B=parse(before.spec),A=parse(after.authority),T=parse(before.parent_template),H=body(after.host),activation=parse(after.inactive),oldActivation=parse(before.inactive),API=parse(after.api),oldAPI=parse(before.api),contract=parse(after.contract),oldContract=parse(before.contract),p=S.parent;
const authorIndex=JSON.parse(auth(R.author_index,"sole author index","b64d4d8e632fd54ee55f2f77fcf8c99b96b6088d")),author=JSON.parse(auth(R.author_review,"new author review","bc8f22bc1908d0eb14dcd98b795a07a5c934e3f2")),authorChecks=JSON.parse(auth(R.author_checks,"saved465 checks","8e4f14a02f0fba1e34d01c24464d21aaea83b55c"));
C(authorChecks.check_count===465&&authorChecks.checks.length===465&&author.source_verification.attempts===1&&author.source_verification.pass===true,"new author465 reused without replay");
C(authorIndex.publication_file_count_excluding_index===25&&authorIndex.publication_files_including_index===26,"author25 rows plus index");
for(const [r,g] of Object.entries(after))C(eq(author.selected[r],record(g)),"author selected "+r);
C(Object.values(I.operations).every(x=>x===0),"all historical/native/actual/decoder/provider operations stay zero");
const V={},M=R.inverse_reconstruction;
for(const k of M.serialized_keys)V[k]=k==="pairs"?I.inverse.pairs:k==="source_pool"?Object.fromEntries(M.source_pool_keys.map(g=>[g,I.pool[g]])):M[k];
C(M.record.computed_git_blob==="74246d6bf31c084e57f60f8291dd9ad68f850c37"&&eq(id(JSON.stringify(V,null,2)+"\n"),M.record),"whole original inverse reconstructed exactly");
C(V.pair_count===9&&V.stage_count===14&&V.position_count===14&&V.pairs.length===9&&keys(V.source_pool).length===23,"complete9/14/14 inverse with23 bodies");
const roles=["parent_authority","spec","host","workflow","inactive","HostAPI","OutputContract","new_binding_checker_uninvoked_preparation_to_selected","bounded_source_input_loader"];
C(eq(V.pairs.map(x=>x.role),roles),"all inverse runtime/source-tool roles");
let stageCount=0,spanCount=0;
for(const pair of V.pairs){
 let text=body(pair.before_ref);
 C(V.source_pool[pair.before_ref]&&V.source_pool[pair.after_ref],"inverse endpoints "+pair.role);
 for(const stage of pair.stages){
  C(text===body(stage.before_ref),"whole input stage "+pair.role+"/"+stageCount);
  C(stage.spans.length===1,"one exact span in retained stage "+pair.role+"/"+stageCount);
  const x=stage.spans[0];C(Number.isSafeInteger(x.offset)&&x.offset>=0&&text.slice(x.offset,x.offset+x.before.length)===x.before,"exact replaced span "+pair.role+"/"+stageCount);
  text=text.slice(0,x.offset)+x.after+text.slice(x.offset+x.before.length);
  C(text===body(stage.after_ref),"whole forward stage "+pair.role+"/"+stageCount);stageCount++;spanCount++;
 }
 C(text===body(pair.after_ref),"whole forward endpoint "+pair.role);
 for(const stage of pair.stages.slice().reverse()){
  const x=stage.spans[0];C(text.slice(x.offset,x.offset+x.after.length)===x.after,"exact reverse span "+pair.role);
  text=text.slice(0,x.offset)+x.before+text.slice(x.offset+x.after.length);C(text===body(stage.before_ref),"whole reverse stage "+pair.role);
 }
 C(text===body(pair.before_ref),"whole reverse endpoint "+pair.role);
}
C(stageCount===14&&spanCount===14,"all fourteen positions independently closed");
const replaceOnce=(s,x,y,label)=>{const k=s.indexOf(x);C(k>=0&&s.indexOf(x,k+x.length)<0,label+" unique");return s.slice(0,k)+y+s.slice(k+x.length);};
C(H===replaceOnce(body(before.host),before.spec,after.spec,"SPEC_GIT"),"whole Python unchanged except SPEC_GIT");
let expectedWorkflow=replaceOnce(body(before.workflow),before.host,after.host,"workflow host pin");
expectedWorkflow=replaceOnce(expectedWorkflow,before.spec,after.spec,"workflow spec pin");
C(body(after.workflow)===expectedWorkflow,"whole workflow differs only two pins");
C(eq(activation,{...oldActivation,workflow_git_blob:after.workflow,spec_git_blob:after.spec,controller_git_blob:after.host,parent_artifact_id:18004760272}),"inactive changed only three pins and parent ID");
C(activation.state==="INACTIVE_SOURCE_ONLY"&&["base_commit","root_host_review","fresh_carrier_clearance"].every(k=>activation[k]===null),"current activation remains inactive/null");
const diff=(x,y,path="")=>eq(x,y)?[]:x!==null&&y!==null&&typeof x==="object"&&typeof y==="object"&&Array.isArray(x)===Array.isArray(y)?[...new Set([...Object.keys(x),...Object.keys(y)])].flatMap(k=>diff(x[k],y[k],path+"/"+k.replace(/~/g,"~0").replace(/\//g,"~1"))):[{path,...(x===undefined?{}:{before:x}),...(y===undefined?{}:{after:y})}];
const specDiff=diff(B,S),expectedPaths=["/state","/parent/source_commit","/parent/base_commit","/parent/run_id","/parent/job_id","/parent/attempt","/parent/artifact","/parent/creation_record","/parent/inner_archive_record","/parent/compact_binding_record","/parent/primary_binding_record","/parent/primary_payload_files","/parent/runtime_retirement_record","/parent/runtime_adoption_record","/parent/independent_runtime_review_record","/parent/authority_record","/parent/archive_requests_before_current_host","/source_files/47","/source_file_count","/source_preflight_count","/pending_source_files/0","/qualification"];
C(specDiff.length===22&&eq(specDiff.map(x=>x.path).sort(),expectedPaths.sort()),"exact22 spec JSON paths independently derived");
C(eq(specDiff,R.declared_spec_changes),"declared complete spec delta agrees");
for(const k of Object.keys(B).filter(k=>!["state","parent","source_files","source_file_count","source_preflight_count","pending_source_files","qualification"].includes(k)))C(eq(B[k],S[k]),"unchanged whole spec block "+k);
for(let n=0;n<47;n++)C(eq(B.source_files[n],S.source_files[n]),"unchanged source row "+n);
C(S.source_file_count===48&&S.source_files.length===48&&S.source_preflight_count===51&&new Set(S.source_files.map(x=>x.path)).size===48,"exact48/51 unique closure");
C(eq(S.source_files[47],{path:p.authority_file,...record(after.authority)}),"sole appended authority row byte-closed");
C(S.pending_source_files.length===0&&B.pending_source_files.length===1&&B.pending_source_files[0].path===p.authority_file,"declared pending authority is exactly resolved");
C(S.state==="ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25"&&S.implementation_complete===true,"bound-parent entry state applicable");
C(Object.keys(S.future).length===9&&Object.values(S.future).every(x=>x===null),"nine current future fields remain null");

const selected={controller:record(after.host),spec:record(after.spec),workflow:record(after.workflow),inactive:record(after.inactive)};
C(eq(API.selected,selected)&&eq(contract.selected,selected),"API/contract exact selected quartet");
C(eq(API.source_closure,{...oldAPI.source_closure,supplied_fixed_files:48,preflight_fixed_files:51,runtime_files:52,pending_authority_source_rows:[]}),"API48/51/52 exact closure");
C(API.execution===null&&API.source_review===null&&API.native_admission===null,"API current authorities remain null");
C(eq(API,{...oldAPI,status:"SOURCE_ONLY_GENUINE408_RUNTIME_PARENT_BOUND_CURRENT_A0_EXECUTION_NULL",selected,source_closure:{...oldAPI.source_closure,supplied_fixed_files:48,preflight_fixed_files:51,runtime_files:52,pending_authority_source_rows:[]},physical_parent:p,qualification:API.qualification}),"whole API only declared parent/closure/pin/qualification delta");
for(const k of ["native_component","native_context","actual_bridge","output","resource_limits","storage","retirement","reused_materializer","reused_materializer_spec","decoder_qualification","parent_template"])C(eq(contract[k],oldContract[k]),"unchanged contract block "+k);
C(eq(contract.api,record(after.api)),"contract pins final API");
C(contract.future_binding_amendment.declared_parent_binding_requirements_satisfied===true&&contract.future_binding_amendment.current_activation_still_inactive===true,"bound past parent distinct from inactive current execution");
C(eq(contract.future_binding_amendment.authority_record,record(after.authority))&&eq(contract.future_binding_amendment.source_counts,{supplied:48,preflight:51,runtime:52}),"contract authority/closure exact");
C(contract.binding_amendment.current_A0_execution===null&&contract.binding_amendment.current_archive_requests===0&&contract.binding_amendment.current_native_calls===0,"contract has no current execution or result");
C(contract.inherited_source_evidence.reinvoked===false,"closed source evidence not rerun");
for(const [k,q] of [["source_input","author418_source_input"],["inverse","full12_pair_source_inverse"],["checker","author418_checker"],["checks","author418_checks"]])C(eq(oldContract[k],contract.inherited_source_evidence[q]),"whole old authority retains new inherited role "+k);
C(eq(diff(oldAPI,API),R.declared_metadata_changes.api)&&eq(diff(oldContract,contract),R.declared_metadata_changes.contract)&&eq(diff(oldActivation,activation),R.declared_metadata_changes.inactive),"all complete metadata deltas exact");
const root=parse(I.genuine.root_runtime_authority),peer=parse(I.genuine.independent_runtime_peer),outer=parse(I.genuine.outer_result),log=body(I.genuine.original_log);
C(I.genuine.root_runtime_authority==="d5859cc839e912ab66d96e0088408d56180ffa9d"&&I.genuine.independent_runtime_peer==="a9c8860a2accb6bf70fc57c98133b8f1268af609","whole exact Root/peer observations supplied");
C(eq(record(I.genuine.root_runtime_authority),A.root_runtime_custody_review_record)&&eq(record(I.genuine.independent_runtime_peer),A.independent_runtime_custody_review_record),"whole Root/peer identity joins");
C(root.status==="ROOT_OBSERVED_USABLE_FOUNDATION177_COMPACT_RUNTIME_ONLY"&&peer.status==="PASS_INDEPENDENT_REPORTED_USABLE_COMPACT_RUNTIME_AND_EXISTING_FOUNDATION_ONLY","runtime-only verdicts retained");
C(eq(peer.root_runtime_authority_record,record(I.genuine.root_runtime_authority))&&eq(peer.root_custody_review_record,record(I.genuine.outer_result)),"independent runtime review binds original Root evidence");
const execution={source_commit:"5c08bf8f919dd12bba65891002bbec311220dff7",base_commit:"73f785b116691bb17902476c4450cae83824829c",run_id:52176035254,job_id:161342168130,attempt:1};
C(eq(A.execution,execution)&&eq(Object.fromEntries(Object.keys(execution).map(k=>[k,p[k]])),execution),"exact five-field past execution");
C(eq(root.execution,{...execution,terminal_conclusion:"failure"})&&eq(peer.execution,{...execution,terminal_conclusion:"failure"}),"failed parent outcome preserved in full verdicts");
const authorityFields=["schema","state","repository","execution","producer","artifact","creation_record","inner_archive_record","compact_binding_record","primary_binding_record","primary_payload_files","runtime_retirement_record","runtime_archive_record","root_runtime_custody_review_record","independent_runtime_custody_review_record","archive_requests_before_current_host","originals","native_acceptance_claimed","accepted_project_objects_installed"];
C(authorityFields.length===19&&eq(keys(A),authorityFields.slice().sort())&&eq(keys(T),authorityFields.slice().sort())&&eq(S.parent_authority_contract.exact_fields,authorityFields),"nineteen literal authority fields match template/spec/body");
C(eq(author.authority_exact_fields,authorityFields),"author explicit field list matches literal19");
C(A.schema===S.parent_authority_contract.schema&&A.state===S.parent_authority_contract.state&&A.state==="ROOT_AUTHENTICATED_GENUINE177_REUSABLE_RUNTIME_CUSTODY"&&A.repository===S.repository,"exact runtime-only authority state/schema");
C(eq(A.producer,Object.fromEntries(["host","spec","workflow","api"].map(k=>[k,S.producer[k]])))&&eq(A.producer,T.producer),"four fixed producer identities preserved");
C(eq(A.artifact,p.artifact)&&eq(A.artifact,{...root.compact_artifact,expired:false})&&eq(A.artifact,{...peer.compact_artifact,expired:false}),"wrapper identity matches parent/Root/peer");
C(p.artifact.id===18004760272&&p.artifact.bytes===634719345&&p.artifact.expired===false&&p.artifact.bytes<=S.limits.parent_max_archive_bytes,"observed compact fits fixed physical bound");
C(p.artifact.name==="foundation177-relaxed-witness-reusable-"+p.run_id+"-"+p.attempt,"literal artifact name derives observed execution");
C(p.attempt===1&&p.archive_requests_before_current_host===0&&A.archive_requests_before_current_host===0,"past attempt and first-intake reservation fixed");
C(A.native_acceptance_claimed===false&&A.accepted_project_objects_installed===0&&p.current_native_credit_from177===0&&p.all_parent_project_objects_installed===0,"no177 object installation or theorem credit");
for(const k of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record"])C(eq(A[k],p[k])&&eq(A[k],root[k])&&eq(A[k],peer[k]),"genuine full-record join "+k);
C(eq(A.runtime_archive_record,S.runtime_archive_record)&&eq(A.runtime_archive_record,T.runtime_archive_record),"literal approved R95 identity unchanged");
C(eq(p.runtime_adoption_record,record(I.genuine.root_runtime_authority))&&eq(p.independent_runtime_review_record,record(I.genuine.independent_runtime_peer))&&eq(p.authority_record,record(after.authority)),"all parent authority aliases bind actual whole bodies");
C(A.primary_payload_files===695&&p.primary_payload_files===695,"reported primary payload cardinality695");
C(eq(keys(A.originals),["artifacts","compact_marker","jobs","primary_custody_marker"])&&eq(S.parent_authority_contract.required_originals,["jobs","artifacts","primary_custody_marker","compact_marker"]),"all four original wrappers exact");
for(const [k,v] of Object.entries(A.originals))auth(v,"authority original "+k);
C(A.originals.jobs.body===body(I.genuine.terminal_jobs)&&eq(A.originals.jobs.record,record(I.genuine.terminal_jobs)),"whole jobs body and identity preserved");
C(A.originals.artifacts.body===body(I.genuine.artifact_metadata)&&eq(A.originals.artifacts.record,record(I.genuine.artifact_metadata)),"whole artifacts body and identity preserved");
const jobs=U.parseLosslessJSON(A.originals.jobs.body).value,artifacts=U.parseLosslessJSON(A.originals.artifacts.body).value;
C(jobs.total_count===1&&jobs.jobs.length===1,"one terminal original job");
const job=jobs.jobs[0];
C(job.id===p.job_id&&job.run_id===p.run_id&&job.run_attempt===1&&job.head_sha===p.source_commit&&job.status==="completed"&&job.conclusion==="failure","genuine failed job/source/run/attempt exact");
C(job.workflow_name===S.producer.workflow_descriptor.name&&job.name===S.producer.workflow_descriptor.job_name,"original job names bind frozen producer");
const found=artifacts.artifacts.filter(x=>x.id===p.artifact.id);
C(found.length===1,"one observed reusable artifact metadata row");
const art=found[0];
C(art.name===p.artifact.name&&art.size_in_bytes===p.artifact.bytes&&art.digest==="sha256:"+p.artifact.sha256&&art.expired===false&&art.workflow_run.id===p.run_id&&art.workflow_run.head_sha===p.source_commit,"complete wrapper metadata joins");
const markers={};
for(const [k,prefix,outerKey] of [["primary_custody_marker","FOUNDATION177_CUSTODY","custody_marker"],["compact_marker","FOUNDATION177_REUSABLE_COMPACT","optional_compact_marker"]]){
 const raw=A.originals[k].body;
 C(log.split(raw.trimEnd()).length-1===1,"one exact saved original LOG occurrence "+k);
 const line=raw.replace(/\r?\n$/,"");
 C(!line.includes("\n")&&!line.includes("\r"),"single full original line "+k);
 const untimed=line.replace(/^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:.]+Z /,"");
 C(untimed.startsWith(prefix+" "),"literal marker prefix "+k);
 const json=untimed.slice(prefix.length+1);
 C(json===outer[outerKey].raw&&eq(id(json),outer[outerKey].record),"whole marker JSON payload preserved "+k);
 const v=U.parseLosslessJSON(json).value;C(eq(v,outer[outerKey].value),"lossless marker agrees with completed observation "+k);markers[k]=v;
}
const custody=markers.primary_custody_marker,compact=markers.compact_marker;
C(custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===695&&custody.unverified_files===0&&custody.custody_errors===0&&custody.fallback_upload_paths.length===0,"reported complete primary inventory");
C(custody.whole_current403_verified===true&&custody.exact_runtime_archive_verified===true&&eq(custody.binding_record,p.primary_binding_record)&&eq(custody.observed_runtime_retirement,p.runtime_retirement_record),"reported whole403/R95/binding/retirement join");
C(compact.status==="CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA"&&compact.created===true&&compact.usable_compact===true&&compact.failure===null,"usable compact observation distinct from creation-only");
C(compact.source_commit===p.source_commit&&compact.run_id===String(p.run_id)&&compact.attempt===String(p.attempt),"original string headers exact");
C(compact.native_verdict_changed===false&&compact.new_mathematical_credit===0,"parent native failure not rewritten");
C(compact.selected_files===692&&compact.selected_payload_bytes===634283643&&eq(compact,root.compact_marker_observation),"entire692-file634283643-byte observation unchanged");
for(const [m,k] of [["creation_record","creation_record"],["archive_record","inner_archive_record"],["compact_binding_record","compact_binding_record"],["primary_binding_record","primary_binding_record"],["runtime_retirement_record","runtime_retirement_record"]])C(eq(compact[m],p[k]),"original compact identity "+m);
C(root.qualification.archive_body_held===false&&root.qualification.compact_binding_body_held===false&&root.qualification.creation_body_held===false,"Root qualification retains unheld physical payloads");
C(outer.current_output_archive_bodies_held===false&&outer.current_output_archive_body_requests===0&&outer.optional_compact_observation.member_bijection_checked_by_this_reader===false,"closed observation does not claim a physical archive/member read");
C(contract.runtime_parent.current_observation.wrapper_and_inner_payload_bodies_held===false&&contract.runtime_parent.current_observation.first_intake_authentication_required===true,"new contract explicitly retains future first intake authentication");

C(eq(S.component,B.component)&&eq(S.data,B.data)&&eq(S.runtime,B.runtime)&&eq(S.runtime_helpers,B.runtime_helpers)&&eq(S.runtime_archive_record,B.runtime_archive_record)&&eq(S.limits,B.limits),"native/DATA/runtime/helper/resource blocks unchanged");
C(S.component.controller.computed_git_blob==="b5958bebc2cab6a3dc424e3c3837adc16b37759c"&&S.component.scope.computed_git_blob==="27536e0efefdad42b9f2862750c263f943280f0e"&&S.component.inactive_binding.computed_git_blob==="9e3fcfa852f8d975c85fa4acca20b72f4855ca37","literal native controller/scope/inactive");
C(eq(S.component.native_scope,{modules:1,endpoints:2,arguments:25,full_arities:[13,12],stages:3,accepted_dependency_native_calls:0,compiler_version_calls:0}),"fixed one-module full13+12 three-call scope");
C(eq(S.component.stage_order.map(x=>x.kind),["compile","audit","replay"]),"exact compile/full-audit/official-replay order");
C(S.component.native_raw_success_count===24&&S.native_success_members.length===24&&new Set(S.native_success_members).size===24,"all24 native originals unchanged");
C(S.host_binding_export.maximum_files===2&&S.host_binding_export.members.length===2&&S.host_binding_export.native_raw_members_added===0&&S.host_binding_export.missing_originals_synthesized===0,"two complete host originals remain separate");
C(S.component.native_accepted_objects===39&&S.data.context_files===78&&S.component.native_initial_files===80&&S.component.native_final_objects===40&&S.component.native_final_files===81,"strict39/78 to39/80 to40/81 preserved");
C(S.data.prevalidation_count===116&&S.data.direct_count===117&&S.data.host_validation_count===1&&S.data.sidecar_files===38&&S.data.parts.length===23&&Object.keys(S.data.exact_prevalidation_files).length===116,"exact116 DATA files plus one genuine host validation");
C(S.component.native_limits.aggregate_active_seconds===180&&S.component.native_limits.overall_wall_seconds===180&&S.component.native_limits.overall_cpu_seconds===180&&S.component.native_limits.sampled_rss_bytes===3221225472&&S.component.native_limits.virtual_memory_bytes===8589934592&&S.component.native_limits.cleanup_wall_seconds===5,"unchanged180 wall/CPU,3GiB RSS,8GiB AS,5-second cleanup");
C(S.component.prior_native_attempts===0&&S.component.accepted_dependency_native_calls===0&&S.component.compiler_version_calls===0,"no accepted/compiler/history calls added");
C(S.runtime.regular_file_count===4672&&S.runtime.required_original_core.length===3&&S.runtime.provider_requests===0,"exact R95 inventory and three core binaries preserved");
C(API.native_external_expected_fields.length===22&&eq(API.native_external_expected_fields,contract.actual_bridge.native_external_fields),"unchanged22-field external bridge");
C(eq(API.materialization_paths,oldAPI.materialization_paths)&&eq(contract.actual_bridge.materialization_paths,{input_root:null,runtime_root:null,custody_files:null}),"three current materialization authorities remain null");
C(S.output.primary_only===true&&S.output.new177_objects_installed===0&&S.output.current_root_admission===null,"primary-only output has no177 object or current admission");
const method=name=>{const start=H.indexOf("def "+name+"(");C(start>=0,"literal function "+name);let end=H.indexOf("\ndef ",start+1),cl=H.indexOf("\nclass ",start+1);if(cl>=0&&(end<0||cl<end))end=cl;return H.slice(start,end<0?H.length:end);};
const requireParent=method("require_parent"),validate=method("validate_parent_authority"),preflight=method("source_preflight"),markerParser=method("marker_json");
C(preflight.trimStart().startsWith("def source_preflight(s, raw):\n    require_parent(s)"),"parent applicability precedes current preflight actions");
for(const [label,text,tokens] of [
 ["require_parent",requireParent,['s["implementation_complete"] is True','s["state"] == "ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25"','p["archive_requests_before_current_host"] == 0','artifact.get("expired") is False','p["authority_file"] in rows','require(not s["pending_source_files"]']],
 ["authority",validate,['require(set(a) == required','a["execution"] == execution(p)','a["artifact"] == p["artifact"]','a["native_acceptance_claimed"] is False','a["accepted_project_objects_installed"] == 0','set(a["originals"]) == set(cfg["required_originals"])','compact["usable_compact"] is True']],
 ["preflight",preflight,['activation["state"] == "ROOT_BOUND_EXACT39_RUNTIME_FOR_A0_CONSUMER25"','for key in ("base_commit","root_host_review","fresh_carrier_clearance")','validate_parent_authority(s,authority_raw)','require(len(records) == s["source_preflight_count"]','{w["active_path"]:"A",w["activation_path"]:"M"}']],
 ["marker",markerParser,['require(len(lines) == 1','timestamp = re.match','line = line[timestamp.end():]','line.startswith(prefix + " ")']]
])for(const token of tokens)C(text.includes(token),label+" literal predicate "+token);
const requiredText=validate.slice(validate.indexOf("required = {"),validate.indexOf("require(set(a)"));
const requiredNames=[...requiredText.matchAll(/"([a-z_]+)"/g)].map(m=>m[1]);
C(requiredNames.length===19&&eq(requiredNames,authorityFields),"executable validator requires the same exact19-field set");
C(p.artifact.bytes<=S.limits.parent_max_archive_bytes&&p.authority_record.bytes<=S.limits.root_authority_bytes,"bound wrapper/authority fit unchanged caps");
C(R.notes.literal_authority_top_level_field_count===19&&R.notes.handoff_prose_count===20&&R.notes.executable_and_spec_exact_field_sets_match===true,"descriptive count discrepancy qualified without changing protocol");
C(I.current_execution===null&&I.current_native_admission===null&&R.selected_future_execution===null,"all future A0 execution/admission remains null");
C(Object.values(R.source_only_operations).every(v=>v===0),"no old gate/native/actual/decoder/fixture/original action");
return {schema:"p196-independent-a0-genuine408-binding-source-checks-v1",
 status:"PASS_SOURCE_ONLY_GENUINE408_A0_PARENT_BINDING_CURRENT_EXECUTION_INACTIVE",
 selected:Object.fromEntries(Object.entries(after).map(([r,g])=>[r,record(g)])),
 exact_authority_field_count:19,source_closure:{supplied:48,preflight:51,runtime:52},
 full_inverse:{record:M.record,pairs:9,stages:14,positions:14,source_pool_bodies:23},
 exact_spec_changed_paths:specDiff.map(x=>x.path),
 genuine_parent_execution:execution,parent_terminal_conclusion:"failure",genuine_runtime_wrapper:p.artifact,
 root_runtime_review_record:record(I.genuine.root_runtime_authority),independent_runtime_review_record:record(I.genuine.independent_runtime_peer),
 original_wrapper_records:Object.fromEntries(Object.entries(A.originals).map(([k,v])=>[k,v.record])),
 current_execution:null,current_activation:"INACTIVE_SOURCE_ONLY",current_native_admission:null,
 qualifications:{physical_payloads_held:false,first_intake_authentication_required:true,parent177_project_objects_installed:0,parent177_proof_credit:0,
 authority_count_wording:"Literal template/spec/validator/selected body have19 top-level fields. The handoff's descriptive20 does not match its own explicit list; no runtime field is missing.",
 authorship:"Reviewer authored the prior functional A0 host and the reused independent408 runtime verdict. CurrentGaps authored this binding delta; the current source check is independent of its construction and author465."},
 operations:R.source_only_operations,checks,check_count:checks.length};
}
