function checkA0Consumer25Genuine408BindingSource(I,U){
"use strict";
const checks=[];function require(ok,name,detail){const c={name,pass:!!ok};if(detail!==undefined)c.detail=detail;checks.push(c);if(!ok)throw Object.assign(new Error(name),{checks});}
const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
function equal(a,b,name){require(stable(a)===stable(b),name);}
const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
function whole(git){const w=I.pool[git];require(w&&typeof w.body==="string","Complete original body "+git);U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes)),pin(w.record),"Original "+git);require(pin(w.record).computed_git_blob===git,"Git key equals complete body "+git);return w;}
function obj(git){return JSON.parse(whole(git).body);}
function exact(a,b,name){equal(pin(a),pin(b),name);}
require(I.schema==="p196-a0-consumer25-genuine408-binding-source-input-v1","Bounded source amendment input schema");
for(const git of Object.keys(I.pool))whole(git);
const B=I.before,A=I.after,G=I.genuine;
require(B.host==="66357427ca48f2a531bd2d2c484d29a9f8529256"&&B.spec==="2fb19c7f721f3754a990e1ed5ab1f4d4fe39f479"&&B.workflow==="d8cd9595cee3fb7ddfb46d6815406b79a0484a1e"&&B.inactive==="b206dd7c4b3f1daad6d192094a6be7a3a4ec6451","Exact author418 and independent2076 baseline");
const bs=obj(B.spec),ns=obj(A.spec),ba=obj(B.inactive),na=obj(A.inactive),oldapi=obj(B.api),newapi=obj(A.api),authority=obj(A.authority);
const root=obj(G.root_runtime_authority),result=obj(G.outer_result),jobs=obj(G.terminal_jobs),metadata=obj(G.artifact_metadata),peer=obj(G.independent_runtime_peer);
require(G.root_runtime_authority==="d5859cc839e912ab66d96e0088408d56180ffa9d"&&G.outer_result==="94e7343af9ac7b869c0a0d4998d61a0752f1e42c","Exact genuine Root408 saved records");
require(root.schema==="p196-root179-foundation177-reusable-compact-runtime-authority-v1"&&root.status==="ROOT_OBSERVED_USABLE_FOUNDATION177_COMPACT_RUNTIME_ONLY","Genuine Root runtime-only authority");
require(root.qualification.current_whole_output_archive_requests===0&&!root.qualification.archive_body_held&&!root.qualification.compact_binding_body_held&&!root.qualification.creation_body_held,"Artifact-only provenance remains honest");
const execution=Object.fromEntries(["source_commit","base_commit","run_id","job_id","attempt"].map(k=>[k,root.execution[k]]));
equal(execution,{source_commit:"5c08bf8f919dd12bba65891002bbec311220dff7",base_commit:"73f785b116691bb17902476c4450cae83824829c",run_id:52176035254,job_id:161342168130,attempt:1},"Fixed genuine408 execution");
require(root.execution.terminal_conclusion==="failure","Failure belongs only to parent proof outcome");
require(result.complete_custody===true&&result.whole_current403_verified===true&&result.exact_runtime_archive_verified===true&&result.current_output_archive_body_requests===0,"Saved whole outer result gives usable custody without archive acquisition");
require(jobs.total_count===1&&jobs.jobs.length===1,"One genuine parent job");
const job=jobs.jobs[0];require(job.id===execution.job_id&&job.run_id===execution.run_id&&job.head_sha===execution.source_commit&&job.status==="completed"&&job.conclusion==="failure","Exact completed parent failure metadata");
require(job.name===bs.producer.workflow_descriptor.job_name&&job.workflow_name===bs.producer.workflow_descriptor.name,"Literal parent workflow metadata");
const artifacts=metadata.artifacts||[metadata],matches=artifacts.filter(x=>x.id===18004760272);require(matches.length===1,"One exact genuine reusable artifact");
const artifact=matches[0],art={id:artifact.id,name:artifact.name,bytes:artifact.size_in_bytes,sha256:artifact.digest.slice(7),expired:artifact.expired};
equal(art,{id:18004760272,name:"foundation177-relaxed-witness-reusable-52176035254-1",bytes:634719345,sha256:"fd4dbcb1814da695263cb95f59b4f74372d76a8896c28eb246d10902e124ec89",expired:false},"Exact physical current runtime-wrapper identity");
require(artifact.digest.startsWith("sha256:")&&artifact.workflow_run.id===execution.run_id&&artifact.workflow_run.head_sha===execution.source_commit,"Artifact source/run provenance");
equal(root.compact_artifact,{id:art.id,name:art.name,bytes:art.bytes,sha256:art.sha256},"Root and original artifact metadata agree");
const log=whole(G.original_log);exact(log.record,root.original_job_log_record,"Saved original LOG identity");
const projected={};for(const [role,prefix,resultRole]of [["primary_custody_marker","FOUNDATION177_CUSTODY","custody_marker"],["compact_marker","FOUNDATION177_REUSABLE_COMPACT","optional_compact_marker"]]){
 const raw=authority.originals[role].body;
 U.assertIdentity(U.rawIdentity(U.utf8Encode(raw,U.LIMITS.logical_record_bytes)),pin(authority.originals[role].record),"Complete original timestamped marker "+role);
 const lines=log.body.match(/[^\r\n]*(?:\r\n|\n|$)/g).filter(Boolean).filter(t=>t.replace(/^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:.]+Z /,"").startsWith(prefix+" "));
 require(lines.length===1&&lines[0]===raw,"Literal whole saved LOG line "+role);
 const payload=raw.replace(/^[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9:.]+Z /,"").slice(prefix.length+1).replace(/\r?\n$/,"");
 require(payload===result[resultRole].raw,"Original marker payload equals saved Root observation "+role);
 U.assertIdentity(U.rawIdentity(U.utf8Encode(payload,U.LIMITS.logical_record_bytes)),pin(result[resultRole].record),"Original marker payload identity "+role);
 projected[role]=JSON.parse(payload);equal(projected[role],result[resultRole].value,"Original parsed marker versus saved observation "+role);
}
const custody=projected.primary_custody_marker,compact=projected.compact_marker;
require(custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===695&&custody.unverified_files===0&&custody.custody_errors===0&&custody.fallback_upload_paths.length===0&&custody.whole_current403_verified&&custody.exact_runtime_archive_verified,"Genuine complete695-file parent inventory observation");
require(compact.status==="CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA"&&compact.created===true&&compact.usable_compact===true&&compact.failure===null&&compact.native_verdict_changed===false&&compact.new_mathematical_credit===0,"Created usable compact, no new proof credit");
equal(compact,root.compact_marker_observation,"Root literal compact marker observation");
require(compact.selected_files===692&&compact.selected_payload_bytes===634283643&&compact.whole_parent_members_selected===0,"Exact observed compact count/size");
equal(Object.keys(authority).sort(),bs.parent_authority_contract.exact_fields.slice().sort(),"Exactly the declared20-field future authority");
require(authority.schema===bs.parent_authority_contract.schema&&authority.state===bs.parent_authority_contract.state&&authority.repository===bs.repository,"Declared active authority schema and state");
equal(authority.execution,execution,"Only five parent execution fields in declared authority");
equal(authority.artifact,art,"Declared authority physical artifact");
equal(authority.producer,Object.fromEntries(["host","spec","workflow","api"].map(k=>[k,bs.producer[k]])),"Unchanged literal177 producer");
for(const k of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record"])exact(authority[k],root[k],"Root original reported record "+k);
exact(authority.root_runtime_custody_review_record,whole(G.root_runtime_authority).record,"Whole Root runtime authority reference");
exact(authority.independent_runtime_custody_review_record,whole(G.independent_runtime_peer).record,"Whole independent runtime-custody reference");
exact(authority.runtime_archive_record,bs.runtime_archive_record,"Unchanged R95 archive identity");
require(authority.primary_payload_files===695&&authority.archive_requests_before_current_host===0&&authority.native_acceptance_claimed===false&&authority.accepted_project_objects_installed===0,"Runtime-only authority with no parent native credit");
equal(Object.keys(authority.originals).sort(),["jobs","artifacts","primary_custody_marker","compact_marker"].sort(),"Exact four complete original wrappers");
equal(authority.originals.jobs,{body:whole(G.terminal_jobs).body,record:whole(G.terminal_jobs).record},"Whole original jobs wrapper");
equal(authority.originals.artifacts,{body:whole(G.artifact_metadata).body,record:whole(G.artifact_metadata).record},"Whole original artifact wrapper");

require(G.independent_runtime_peer==="a9c8860a2accb6bf70fc57c98133b8f1268af609","Exact independently saved runtime-only verdict");
require(peer.schema==="p196-independent-actual408-runtime-custody-review-v1"&&peer.status==="PASS_INDEPENDENT_REPORTED_USABLE_COMPACT_RUNTIME_AND_EXISTING_FOUNDATION_ONLY","Independent runtime-only schema/status");
equal(peer.execution,root.execution,"Independent parent execution preserves failure");
exact(peer.root_runtime_authority_record,whole(G.root_runtime_authority).record,"Independent review joins whole Root runtime authority");
exact(peer.root_custody_review_record,whole(G.outer_result).record,"Independent review joins complete Root custody result");
exact(peer.original_job_log_record,whole(G.original_log).record,"Independent review joins original LOG");
exact(peer.terminal_jobs_record,whole(G.terminal_jobs).record,"Independent original jobs identity");
exact(peer.artifact_metadata_record,whole(G.artifact_metadata).record,"Independent artifact metadata identity");
exact(peer.primary_custody_marker_record,result.custody_marker.record,"Independent original primary marker JSON identity");
exact(peer.reusable_compact_marker_record,result.optional_compact_marker.record,"Independent original compact marker JSON identity");
equal(peer.compact_artifact,root.compact_artifact,"Independent exact reusable wrapper");
for(const k of ["creation_record","inner_archive_record","compact_binding_record","primary_binding_record","runtime_retirement_record"])exact(peer[k],root[k],"Independent exact reported "+k);
require(peer.observations.primary_payload_files===695&&peer.observations.primary_unverified_files===0&&peer.observations.primary_custody_errors===0&&peer.observations.compact_created===true&&peer.observations.compact_usable===true&&peer.observations.compact_selected_files===692&&peer.observations.compact_selected_payload_bytes===634283643,"Independent usable compact and complete primary observations");
for(const k of ["archive_body_held","inner_archive_body_held","compact_binding_body_held","primary_binding_body_held","creation_body_held","runtime_retirement_body_held","whole_member_bijection_verified_by_this_review"])require(peer.qualification[k]===false,"Independent record preserves unheld payload qualification "+k);
require(peer.qualification.physical_wrapper_inner_archive_binding_runtime_authentication_required_before_first_use===true&&peer.qualification.proof_credit_from_runtime_custody===0&&peer.qualification.new_native_budget_authorized===false,"Independent runtime custody cannot grant proof or native budget");
for(const [k,v]of Object.entries(peer.exact_runtime_contract))equal(v,bs.runtime[k],"Independent exact R95 descriptor "+k);
for(const [path,record]of Object.entries(peer.copied_Foundation_records))exact(record,bs.producer.foundation_context[path],"Independent existing Foundation pair "+path);
require(peer.independent_check_count===6778&&peer.operations.selected_final_checker_passes===1,"Saved final independent runtime verdict without replay");

const allowedTop=new Set(["state","parent","source_files","source_file_count","source_preflight_count","pending_source_files","qualification"]);
equal(Object.keys(ns).sort(),Object.keys(bs).sort(),"No new runtime specification field");
for(const key of Object.keys(bs))if(!allowedTop.has(key))equal(ns[key],bs[key],"Unchanged runtime specification "+key);
require(ns.state==="ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25"&&ns.implementation_complete===true,"Exact require_parent entry state is now applicable");
const expectedParent={...bs.parent,...execution,artifact:art,creation_record:root.creation_record,inner_archive_record:root.inner_archive_record,compact_binding_record:root.compact_binding_record,primary_binding_record:root.primary_binding_record,primary_payload_files:695,runtime_retirement_record:root.runtime_retirement_record,runtime_adoption_record:whole(G.root_runtime_authority).record,independent_runtime_review_record:whole(G.independent_runtime_peer).record,authority_record:whole(A.authority).record,archive_requests_before_current_host:0};
equal(ns.parent,expectedParent,"Only exact genuine parent data and declared authority pins bind");
require(ns.source_files.length===48&&ns.source_file_count===48&&ns.source_preflight_count===51,"One authority row gives48 supplied and51 preflight sources");
equal(ns.source_files.slice(0,47),bs.source_files,"All47 previously reviewed source rows remain literal");
equal(ns.source_files[47],{path:ns.parent.authority_file,...whole(A.authority).record},"Only the exact final authority row is added");
require(ns.pending_source_files.length===0,"Future-authority pending list now closed");
require(new Set(ns.source_files.map(r=>r.path)).size===48,"Unique bound source paths");
require(Object.values(ns.future).every(x=>x===null),"All current A0 execution/output placeholders stay NULL");
require(ns.output.current_root_admission===null&&ns.parent.current_native_credit_from177===0&&ns.parent.all_parent_project_objects_installed===0,"No new mathematical admission or parent project objects");
require(ns.qualification.includes("genuine408")&&ns.qualification.includes("current A0 execution")&&ns.qualification.includes("NULL"),"Updated qualification distinguishes bound parent from current execution");
const oldHost=whole(B.host).body,newHost=whole(A.host).body;
require((oldHost.match(/SPEC_GIT = "[0-9a-f]{40}"/g)||[]).length===1,"One original SPEC_GIT location");
require(newHost===oldHost.replace('SPEC_GIT = "'+B.spec+'"','SPEC_GIT = "'+A.spec+'"'),"Every functional Python byte unchanged except exact SPEC_GIT");
require(newHost.includes('s["state"] == "ROOT_BOUND_FUTURE177_RUNTIME_COMPACT_FOR_A0_CONSUMER25"'),"Actual entry predicate and selected bound state match");
const oldWorkflow=whole(B.workflow).body,newWorkflow=whole(A.workflow).body;
require(oldWorkflow.split(B.host).length===2&&oldWorkflow.split(B.spec).length===2,"Exactly two workflow dependent pins");
require(newWorkflow===oldWorkflow.replace(B.host,A.host).replace(B.spec,A.spec),"Only workflow controller/spec hashes changed");
equal(na,{...ba,controller_git_blob:A.host,spec_git_blob:A.spec,workflow_git_blob:A.workflow,parent_artifact_id:art.id},"Only inactive parent ID and dependent pins changed");
require(na.state==="INACTIVE_SOURCE_ONLY"&&na.base_commit===null&&na.root_host_review===null&&na.fresh_carrier_clearance===null,"Activation remains inactive pending genuine current Root approval");
const selected={controller:whole(A.host).record,spec:whole(A.spec).record,workflow:whole(A.workflow).record,inactive:whole(A.inactive).record};
equal(newapi.selected,selected,"Current HostAPI exact selected quartet");
const apiChanges=new Set(["status","selected","source_closure","physical_parent","qualification"]);
equal(Object.keys(oldapi).sort(),Object.keys(newapi).sort(),"No HostAPI field expansion");
for(const k of Object.keys(oldapi))if(!apiChanges.has(k))equal(newapi[k],oldapi[k],"Unchanged HostAPI "+k);
equal(newapi.source_closure,{...oldapi.source_closure,supplied_fixed_files:48,preflight_fixed_files:51,runtime_files:52,pending_authority_source_rows:[]},"Exact bound52-file runtime API closure");
equal(newapi.physical_parent,ns.parent,"HostAPI contains genuine past parent only");
require(newapi.execution===null&&newapi.source_review===null&&newapi.native_admission===null,"HostAPI current execution source review and admission remain unbound");
const bc=obj(B.contract),nc=obj(A.contract);
equal(nc.selected,selected,"Bound contract selected quartet");
exact(nc.api,whole(A.api).record,"Bound contract exact HostAPI");
for(const k of ["native_component","native_context","actual_bridge","output","resource_limits","storage","retirement","reused_materializer","reused_materializer_spec","decoder_qualification"])equal(nc[k],bc[k],"Unchanged contract boundary "+k);
exact(nc.binding_amendment.authority_record,whole(A.authority).record,"Bound contract authority identity");
exact(nc.binding_amendment.root_runtime_review_record,whole(G.root_runtime_authority).record,"Bound contract Root runtime-only review");
exact(nc.binding_amendment.independent_runtime_review_record,whole(G.independent_runtime_peer).record,"Bound contract independent runtime-only review");
require(nc.binding_amendment.current_A0_execution===null&&nc.binding_amendment.current_archive_requests===0&&nc.binding_amendment.current_native_calls===0,"Bound contract does not invent a current run or intake");
let stageCount=0,spanCount=0;
for(const pair of I.inverse.pairs){let current=pair.before_ref===null?"":whole(pair.before_ref).body,ref=pair.before_ref;for(const st of pair.stages){require(st.before_ref===ref,"Contiguous binding construction");const before=current;let after=before,last=Infinity;for(const sp of st.spans.slice().sort((a,b)=>b.offset-a.offset)){require(sp.offset>=0&&sp.offset+sp.before.length<=last&&before.slice(sp.offset,sp.offset+sp.before.length)===sp.before,"Whole literal source edit preimage");after=after.slice(0,sp.offset)+sp.after+after.slice(sp.offset+sp.before.length);last=sp.offset;spanCount++;}require(after===whole(st.after_ref).body,"Whole source edit forward image");let reverse=after,shift=0;const adjusted=st.spans.slice().sort((a,b)=>a.offset-b.offset).map(sp=>{const r={...sp,at:sp.offset+shift};shift+=sp.after.length-sp.before.length;return r;});for(const sp of adjusted.reverse()){require(reverse.slice(sp.at,sp.at+sp.after.length)===sp.after,"Whole source edit reverse preimage");reverse=reverse.slice(0,sp.at)+sp.before+reverse.slice(sp.at+sp.after.length);}require(reverse===before,"Whole source edit reverse image");current=after;ref=st.after_ref;stageCount++;}require(ref===pair.after_ref,"Final source construction target");}
equal([I.inverse.pair_count,I.inverse.stage_count,I.inverse.position_count],[I.inverse.pairs.length,stageCount,spanCount],"Complete bounded amendment inverse counts");
require(I.operations.old_author418_replays===0&&I.operations.old_independent2076_replays===0&&I.operations.native_actual389_replays===0,"Reviewed source gates reused without replay");
require(Object.values(I.operations).every(v=>v===0),"No actual native decoder provider or fixture invocation");
require(I.current_execution===null&&I.current_native_admission===null,"Final current A0 values remain NULL");
return {schema:"p196-a0-consumer25-genuine408-binding-source-checks-v1",status:"PASS_SOURCE_ONLY_GENUINE408_RUNTIME_PARENT_BOUND_CURRENT_A0_UNEXECUTED",selected,bound_authority_record:whole(A.authority).record,parent_execution:execution,parent_artifact:art,source_closure:{supplied:48,preflight:51,runtime:52},inverse:{pairs:I.inverse.pairs.length,stages:stageCount,positions:spanCount},native_scope_unchanged:true,prior_native_costs_unchanged:true,functional_python_bytes_changed:false,parent_native_admission_required:false,current_execution:null,current_native_admission:null,current_archive_requests:0,checks,check_count:checks.length};
}
