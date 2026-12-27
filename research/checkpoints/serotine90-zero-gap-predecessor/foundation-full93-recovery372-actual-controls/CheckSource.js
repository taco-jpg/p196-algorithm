function checkFoundationFull93Recovery372ActualControlsSource(I,U){
"use strict";
const checks=[];
function req(ok,label){if(!ok)throw Error("Recovery372 controls source: "+label);checks.push(label);}
function eq(a,b){return U.equalLosslessValues(a,b);}
function norm(r){
 req(r&&typeof r==="object","record object");
 const sizes=["bytes","size"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>r[k]);
 const hashes=["computed_git_blob","git_blob"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>r[k]);
 req(sizes.length>0&&sizes.every(v=>Number.isSafeInteger(v)&&v>=0&&v===sizes[0]),"consistent exact byte count");
 req(hashes.length>0&&hashes.every(v=>/^[0-9a-f]{40}$/.test(v)&&v===hashes[0])&&/^[0-9a-f]{64}$/.test(r.sha256),"consistent full hash identity");
 return{bytes:sizes[0],computed_git_blob:hashes[0],sha256:r.sha256};
}
function auth(w,label,pin){
 req(w&&typeof w.body==="string",label+" whole body");
 const r=U.rawIdentity(U.utf8Encode(w.body,33554432));
 req(eq(r,norm(w.record)),label+" exact UTF8 bytes Git SHA256");
 if(pin)req(r.computed_git_blob===pin,label+" literal selected pin");
 return w.body;
}
function obj(w,label,pin){return JSON.parse(auth(w,label,pin));}
function has(s,x,label){req(s.includes(x),label);}
function between(s,a,b,label){
 const i=s.indexOf(a),j=s.indexOf(b,i+a.length);
 req(i>=0&&j>i,label+" boundaries");
 return s.slice(i,j);
}
req(I&&typeof I==="object","complete source input object");
for(const k of ["current_execution","current_originals","current_host_result","current_native_result","current_optional_manifest_body","current_artifact"])req(I[k]===null,k+" NULL");
req(I.old_sources_reexecuted===false&&I.actual_or_synthetic_invocations===0,"old suites and actual/fixture invocations zero");
req(Object.values(I.operations).every(x=>x===0),"all prohibited operation counters zero");
const X=obj(I.inverse,"complete four-file inverse","a1414891e342955df2d897a85cbdff847e499811");
req(X.source_only===true&&X.pairs.length===4&&eq(X.counts,{changed_files:4,stages:20,positions:20}),"whole inverse exact4/20/20");
req(X.old_optional_source_index==="e08e9cd832fd2e547428e996316ef9d90ba32306"&&X.old_independent_source_index==="190e9c923fa397310ac1b4c43898c1ad0b821717","literal prior764 and optional-source history");
for(const k of ["actual_verifier_invocations","decoder_invocations","synthetic_fixtures","provider_requests","native_processes","ref_changes"])req(X[k]===0,"inverse no "+k);
const expected=[
 ["cfbc63a518653e48bbf821b7dc3126f77f897110","74e007eff0b898f1831ba6ff57fdd454ca997591",17],
 ["58ac3eca94de67b845b140fcc16102385d0715c2","b4f7c9b345fb0396a8a04ff063fa80d73ddcf686",1],
 ["29f93cc42c3dc6e2319f5b759ce136de156e0e53","d84503e665fd986992c3e658d430f0495f3b0844",1],
 ["6bea9f473dc2569da85d0c46b13a13ccac1415cf","00bd66ddf97eb01db1c852841a48048ef8f28d81",1]
];
let stages=0;
for(let n=0;n<X.pairs.length;n++){
 const p=X.pairs[n],e=expected[n];
 auth(p.before,"inverse before "+n,e[0]);auth(p.after,"inverse after "+n,e[1]);
 req(p.stages.length===e[2],"positioned stage count "+n);
 let raw=p.before.body;
 for(let j=0;j<p.stages.length;j++){
  const s=p.stages[j];
  req(Number.isSafeInteger(s.offset)&&s.offset>=0&&typeof s.removed==="string"&&typeof s.inserted==="string"&&s.removed!==s.inserted,"exact positioned change "+n+"/"+j);
  req(raw.slice(s.offset,s.offset+s.removed.length)===s.removed,"forward old span "+n+"/"+j);
  raw=raw.slice(0,s.offset)+s.inserted+raw.slice(s.offset+s.removed.length);
  stages++;
 }
 req(raw===p.after.body,"complete forward reconstruction "+n);
 for(let j=p.stages.length-1;j>=0;j--){
  const s=p.stages[j];
  req(raw.slice(s.offset,s.offset+s.inserted.length)===s.inserted,"inverse new span "+n+"/"+j);
  raw=raw.slice(0,s.offset)+s.removed+raw.slice(s.offset+s.inserted.length);
 }
 req(raw===p.before.body,"complete inverse reconstruction "+n);
}
req(stages===20,"all20 positioned forward/inverse stages");
const literalPins={native:"700a3565e532a00d2466a35fed6d2b1cc6043810",native_template:"7640f08e03f68b57db9dc355da3e56042412a59a",binding_decoder:"99f6cc9474da1d3d281b824473691db15113f241",native_decoder:"f0b23dd08e96aaad9b3dd705396340ac211bfee1",utility:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"};
req(I.literal_sources.length===5&&new Set(I.literal_sources.map(r=>r.role)).size===5,"five distinct literal reuses");
const L={};
for(const row of I.literal_sources){req(Object.prototype.hasOwnProperty.call(literalPins,row.role),"known literal role "+row.role);auth(row.source,"literal "+row.role,literalPins[row.role]);L[row.role]=row.source;}
const P=obj(I.producer_input,"complete final producer source input","2bb3ffd4cae20c67ec12bd8690883d7617bb1a5d");
const PI=obj(I.producer_index,"final producer index","f127dbc32bab98b6373d5715f0da2e93339e5c99");
const PC=obj(I.producer_contract,"literal producer contract","244b07c2a14a5bd228d69efe78630ab8a3038bec");
const pool=P.inverse.pool;
req(pool&&Object.keys(pool).length>=22,"complete producer body pool");
for(const [pin,w] of Object.entries(pool))auth(w,"producer pool "+pin,pin);
req(P.files.length===22&&P.source_preflight_files.length===21,"exact22 files and21 preflight records");
for(const [label,rows] of [["runtime",P.files],["preflight",P.source_preflight_files]]){
 req(new Set(rows.map(r=>r.path)).size===rows.length,"unique "+label+" paths");
 for(const row of rows){req(pool[row.body_ref]&&eq(norm(row.record),norm(pool[row.body_ref].record)),"whole "+label+" row "+row.path);}
}
const selected={controller:"87c136d33c3abeecda996620f6e0ad76cbe92203",spec:"2274947371eea72022898e8610eee7705e14880f",workflow:"f55f0110401a983375cb064e9ee33133526c4b66",activation:"a5033819e27764d19ae771be03094b04413eea53",selector:"8c742785f74958b282a58c90c81f0ad21bd3f3fe"};
req(eq(P.selected,selected),"final selected producer5 exact");
const v=X.pairs[0].after.body,oldV=X.pairs[0].before.body,T=JSON.parse(X.pairs[1].after.body),oldT=JSON.parse(X.pairs[1].before.body),C=JSON.parse(X.pairs[2].after.body),oldC=JSON.parse(X.pairs[2].before.body),R=X.pairs[3].after.body;
const S=JSON.parse(pool[selected.spec].body),H=pool[selected.controller].body,W=pool[selected.workflow].body,A=JSON.parse(pool[selected.activation].body),Q=pool[selected.selector].body;
const slots=["terminal_jobs","original_log","execution","runner_temp","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original","artifacts_metadata","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"];
req(eq(Object.keys(T).filter(k=>T[k]===null).sort(),slots.slice().sort()),"exact15 current NULL slots");
req(T.schema==="p196-foundation-full93-recovery372-actual-host-input-v1"&&T.source_entry==="verifyFoundationFull93Recovery372ActualHostBoundary","distinct exact actual input schema and entry");
req(eq(T.source_verifier,X.pairs[0].after.record),"template exact selected verifier");
for(const [field,key] of [["host_source","controller"],["host_spec","spec"],["host_workflow","workflow"],["inactive_activation","activation"],["host_selector","selector"]])req(eq(T[field],pool[selected[key]]),"literal final producer wrapper "+field);
for(const k of ["baseline_host_source","baseline_host_spec","baseline_host_workflow","baseline_inactive_activation","component_scope","component_binding_template"])req(eq(T[k],oldT[k]),"literal inherited source wrapper "+k);
for(const [k,w] of Object.entries(T))if(w&&typeof w==="object"&&typeof w.body==="string"&&w.record)auth(w,"template pinned complete source "+k);
req(Object.values(S.future).every(x=>x===null),"producer future authority entirely NULL");
for(const k of ["base_commit","root_host_review","fresh_carrier_clearance"])req(A[k]===null,"inactive "+k+" NULL");
req(A.state==="INACTIVE_SOURCE_ONLY"&&A.parent_artifact_id===17977269883,"inactive new current372 parent only");


const root372=obj(T.parent_custody_review,"pinned Root372 authored authority","4071f7a4c37f8f317c58d4628f61654dce0f4cd2");
const peer372=obj(T.parent_custody_peer,"pinned peer372 authored authority","77b5517ac9ad30d173576f5e15480f5e3f46050f");
const p=S.current372,old=S.parent;
const ex={source_commit:p.source_commit,base_commit:p.base_commit,run_id:p.run_id,job_id:p.job_id,attempt:p.attempt};
req(eq(ex,{source_commit:"b35862168665d7e9561091675b697b2263745e48",base_commit:"100387d18bb58e44e54b564c4143c8ecc6b0960a",run_id:52114242993,job_id:161144045714,attempt:1}),"literal failed372 execution");
req(eq(root372.execution,ex),"Root372 exact five-field execution");
req(eq(peer372.execution,{...ex,terminal_outcome:"FAILURE"}),"peer372 exact six-field execution");
req(root372.status==="VERIFIED_PRE_NATIVE_FAILURE_NO_MATHEMATICAL_ADMISSION"&&peer372.status==="PASS_INDEPENDENT_ACTUAL372_PRE_NATIVE_FAILURE_REPORTED_COMPLETE_CUSTODY_NO_PROOF_CREDIT","pinned past pre-native failure status");
req(eq(norm(T.parent_custody_review.record),norm(p.root_custody_review_record))&&eq(norm(T.parent_custody_peer.record),norm(p.independent_custody_review_record)),"new current372 authority source joins");
req(eq(p.artifact,{id:17977269883,bytes:9081714150,sha256:"db7fbb27d30a713b98962b36ed841d8a77a8f6d08f57462d01fcbd45b8ed7012"}),"literal failed372 artifact");
req(eq(root372.new_primary,{...p.artifact,name:p.artifact_name}),"Root372 full original artifact descriptor");
req(eq(norm(root372.new_primary_binding),norm(p.binding_record)),"Root372 full original binding identity");
req(eq(norm(peer372.custody.binding_record),norm(p.binding_record)),"peer372 full original binding identity");
req(peer372.custody.output_primary.id===p.artifact.id&&peer372.custody.output_primary.size_in_bytes===p.artifact.bytes&&peer372.custody.output_primary.digest==="sha256:"+p.artifact.sha256,"peer372 artifact descriptor fields");
req(p.payload_files===68&&p.regular_files===69&&peer372.custody.payload_files===68&&peer372.custody.regular_files_including_binding===69,"literal68+1 past custody counts");
req(root372.native_processes===0&&root372.native_wall_debit===0&&root372.native_cpu_debit===0&&root372.new_mathematical_credit===0,"Root372 no native cost or proof credit");
req(peer372.conclusion.native_started===false&&peer372.conclusion.native_acceptance===false&&peer372.conclusion.full_batch_acceptance===false,"peer372 failure not accepted proof");
for(const k of ["source_compiles","same_object_replays","full_audits","compiler_observations","new_mathematical_endpoints","added_native_wall_debit","added_native_cpu_debit"])req(peer372.conclusion[k]===0,"peer372 zero "+k);
req(p.outcome.component_started===false&&p.outcome.component_closed===false&&p.outcome.native_attempt_present===false&&p.outcome.native_acceptance_present===false,"past372 component never started");
req(p.outcome.current_component_binding_present===false&&p.outcome.materialized_component_binding_present===false,"past372 absent bindings remain absent");
req(root372.parent369_endpoint_state==="CONSUMED_ONCE_CLOSED"&&peer372.custody.runtime_companion===null,"closed369 endpoint and absent372 optional companion");
req(eq(T.retained_full34_custody_review,oldT.parent_custody_review)&&eq(T.retained_full34_custody_peer,oldT.parent_custody_peer),"literal old369 whole wrappers moved to distinct roles");
req(eq(norm(T.retained_full34_custody_review.record),norm(old.root_custody_review_record))&&eq(norm(T.retained_full34_custody_peer.record),norm(old.independent_custody_review_record)),"retained369 source authority joins");
req(old.artifact.id===17975892589&&old.artifact.id!==p.artifact.id&&old.outcome.terminal_conclusion==="success"&&old.native_admission_record===null,"retained369 success distinct from new372 custody and native context");
req(T.qualification.past372_native_cost_basis==="NO_NATIVE_PROCESS_STARTED_NOT_MEASURED_PROCESS_COUNTER"&&T.qualification.past369_native_admission_imported===false,"zero debit is source deduction with no old proof-object transfer");
const scope=JSON.parse(T.component_scope.body),oldScope=JSON.parse(oldT.component_scope.body);
req(eq(scope,oldScope)&&eq(scope.counts,S.component.native_counts),"literal native source scope and host counts");
req(eq(scope.targets.map(r=>r.full_statements.map(s=>s.explicit_arguments)),[[24],[25,44]]),"exact full24/full25/full44 public interfaces");
req(scope.counts.fresh_modules===2&&scope.counts.new_full_endpoints===3&&scope.counts.explicit_arguments===93&&scope.counts.native_stages===6,"exact2/3/93/6 native scope");
req(eq(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(S.native_group_caps,scope.native_group_caps),"unchanged1200 cumulative native caps");
req(eq(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0})&&eq(S.native_prior_debits,scope.prior_native_costs),"unchanged zero prior native charge");
req(scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true,"same nominal1800 limits and8GiB oneCPU");
for(const [k,n] of Object.entries({retained_parent_objects:25,retained_parent_context_files:60,initial_context_files:64,final_context_objects:27,final_context_files:66}))req(S.counts[k]===n,"exact context "+k);
for(const k of ["accepted_native_reruns","new_parent_objects_installed","whole356_archive_copies","older352_349_extractions","whole_audit_archive_copies","historical_archive_endpoint_requests","whole366_archive_copies","whole369_archive_copies","old_full93_native_stages"])req(S.counts[k]===0,"unchanged zero repeated operation "+k);
req(S.counts.whole_current_archives_retained===1&&S.counts.local_compact_zip_extractions===1,"one outer custody and one compact extraction");
req(S.limits.parent_max_archive_bytes===18253611008&&S.limits.collection_total_bytes===23622320128&&S.limits.collection_file_limit===8192,"explicit finite17GiB/22GiB/8192 bounds");
req(S.paths.archive==="original/current372-primary.zip"&&p.whole_full34_member==="original/current-full34-recovery-primary.zip"&&S.producer.whole_current366_member==="original/current366-primary.zip","current372 to virtual369 to failed366 exact route");
req(S.failed366.nested_audit_member==="original/current-audit-primary.zip"&&S.audit_producer.whole356_member==="original/current356-primary.zip"&&S.nested356.compact_member==="retained/compact320.zip","virtual audit362 and356 to compact exact route");
const keyBlock=between(v,"const native=text(","const lines=I.original_log.body.split","new literal native and binding block");
req(keyBlock===between(oldV,"const native=text(","const lines=I.original_log.body.split","old native and binding block"),"entire original native decoder/binding/materialization block unchanged");
const optionBlock=between(v,'const runtimeSelection=marker("FOUNDATION93_RUNTIME_COMPACT"',"req(I.current_output_archive_body_requests===0","new optional boundary");
req(optionBlock===between(oldV,'const runtimeSelection=marker("FOUNDATION93_RUNTIME_COMPACT"',"req(I.current_output_archive_body_requests===0","old optional boundary"),"entire optional metadata boundary unchanged");
req(between(v,"const same=(a,b,m)=>","const baselineSpec=text(","new identity primitives")===between(oldV,"const same=(a,b,m)=>","const baselineSpec=text(","old identity primitives"),"whole lossless-original and authored-report primitives unchanged");
for(const [a,b,label] of [
 ['same(parentRoot.execution,oldExecution','same(parentRoot.execution,oldExecution',"Root five-field comparison"],
 ['same(parentPeer.execution,{...oldExecution,terminal_outcome:"FAILURE"}','same(parentPeer.execution,{...oldExecution,terminal_outcome:"FAILURE"}',"peer six-field comparison"],
 ['const value=JSON.parse(p.body)','const value=JSON.parse(p.body)',"authored report parse"],
 ['return U.parseLosslessJSON(p.body).value','return U.parseLosslessJSON(p.body).value',"lossless genuine original parse"],
 ['native.files.length<=49','native.files.length<=49',"bounded native49"],
 ['if(e.terminal_outcome==="SUCCESS")same(nativeNames.slice().sort(),expectedNativeMembers.slice().sort()','if(e.terminal_outcome==="SUCCESS")same(nativeNames.slice().sort(),expectedNativeMembers.slice().sort()',"full-success native membership"],
 ['bindings.files.length===2','bindings.files.length===2',"two original bindings"],
 ['bindings.native_raw_members_added===0','bindings.native_raw_members_added===0',"binding zero-add field"],
 ['report.native_raw_members_added===0','report.native_raw_members_added===0',"exporter zero-add field"],
 ['report.missing_originals.length===0&&report.export_errors.length===0','report.missing_originals.length===0&&report.export_errors.length===0',"missing originals reject"],
 ['Only three materialization substitutions','Only three materialization substitutions',"three substitutions only"],
 ['NO_NATIVE_PROCESS_STARTED_NOT_A_MEASURED_PROCESS_COUNTER','NO_NATIVE_PROCESS_STARTED_NOT_A_MEASURED_PROCESS_COUNTER',"honest historical zero qualification"]
 ]){has(v,a,label);}


const collector=between(H,"def collect(spec):","def main():","literal collector writer");
for(const [marker,readerNeedle] of [
 ["FOUNDATION93_RECOVERY372_SOURCE",'marker("FOUNDATION93_RECOVERY372_SOURCE")'],
 ["FOUNDATION93_RECOVERY372_CUSTODY",'marker("FOUNDATION93_RECOVERY372_CUSTODY")'],
 ["FOUNDATION93_RECOVERY372_HOST_FAILURE",'marker("FOUNDATION93_RECOVERY372_HOST_FAILURE",false)']
]){has(H,marker+" ",marker+" literal producer");has(v,readerNeedle,marker+" literal reader");}
for(const name of ["binding_record","files","unverified_files","custody_errors","whole_current372_verified","retained_compact320_verified","request_counts","fallback_upload_paths","native_acceptance"])has(collector,'"'+name+'"',"collector literal field "+name);
has(v,"c.whole_current372_verified===true","new current372 custody key");
req(!v.includes("c.whole_current_full34_recovery_verified"),"no old current369 collector read");
has(v,"source.value.selected_files===21","exact source21 reader");
has(H,'"selected_files":len(source["source_records"])',"source count actual writer");
req(P.source_preflight_files.length===21,"source count closed by literal rows");
has(H,'"source_compiles":2,"object_replays":2,"full_audits":2,"explicit_arguments":93',"source count2/2/2/93 writer");
has(v,'"foundation-full93-recovery372-"+e.run_id+"-"+e.attempt',"new primary artifact-name reader");
has(W,"name: foundation-full93-recovery372-","new primary artifact-name writer");
const os=JSON.parse(oldT.host_spec.body),policy=S.runtime_companion,oldPolicy=os.runtime_companion;
const changedPolicyKeys=Object.keys(policy).filter(k=>!eq(policy[k],oldPolicy[k]));
req(eq(changedPolicyKeys.slice().sort(),["selected_source","base_selector","current_source_review","independent_selector_review_scope"].sort()),"only reviewed selector source/provenance policy metadata changes");
req(policy.complete_regular_files===3&&policy.complete_byte_cap===1073741824&&policy.selector_wall_seconds===180&&policy.selector_external_timeout_seconds===180&&policy.selector_external_cleanup_seconds===3,"three-file1GiB180+3 optional bounds");
req(policy.current_artifact===null&&policy.current_manifest_record===null&&policy.current_selection===null,"prospective companion source fields NULL");
req(policy.directory==="p196-foundation93-runtime-companion"&&policy.manifest_member==="selection.json"&&policy.compact_member==="retained/compact320.zip"&&policy.binding_member==="primary-artifact-bindings.original.json","literal optional three-member names");
req(eq(S.host_binding_export,os.host_binding_export),"whole separate-binding exporter schema and caps unchanged");
req(eq(S.host_binding_export.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"])&&S.host_binding_export.prefix==="FOUNDATION93_HOST_BINDING"&&S.host_binding_export.first_transfer_id===8900000000,"binding names/prefix/two IDs unchanged");
req(S.host_binding_export.per_file_bytes===1048576&&S.host_binding_export.total_original_bytes===2097152&&S.host_binding_export.console_bytes===4194304&&S.host_binding_export.chunk_raw_bytes===12288&&S.host_binding_export.chunk_base64_bytes===16384&&S.host_binding_export.wall_seconds===20,"binding finite caps and complete chunks unchanged");
for(const k of ["native_raw_members_added","original_bytes_rewritten","missing_originals_synthesized","provider_requests","native_processes"])req(S.host_binding_export[k]===0,"binding zero operation "+k);
has(L.binding_decoder.body,"FOUNDATION93_HOST_BINDING","literal decoder compatible prefix");
has(L.binding_decoder.body,"native_raw_members_added","literal decoder exact zero-add field");
req(!L.binding_decoder.body.includes("native31_members_added"),"no known native31 field mistake");
has(W,"Select exact runtime companion after complete primary custody","literal optional selection step");
has(W,"Upload complete runtime-only companion","literal optional upload step");
has(W,"steps.primary.outcome == 'success' && steps.collect.outcome == 'success'","optional follows successful collection/upload");
has(W,"steps.runtime_compact.outputs.selected == 'true'","upload requires complete selected companion");
has(W,"continue-on-error: true","optional failure isolation");
has(Q,'MARKER = "FOUNDATION93_RUNTIME_COMPACT"',"same optional marker constant");has(Q,'print(MARKER + " " + json.dumps',"same optional marker emission");
for(const label of ["SELECTED_AND_UPLOADED_METADATA_ONLY","SELECTED_BUT_NO_RUNTIME_ARTIFACT_OBSERVED","OMITTED_NO_RUNTIME_COMPANION","NO_SELECTOR_MARKER_OR_RUNTIME_ARTIFACT"])has(v,label,"optional honest state "+label);
for(const field of ["manifest_body_held:false","artifact_payload_acquired:false","archive_payload_identity_authenticated:false","exact_member_bijection_verified_from_archive:false","native_admission_affected:false","new_mathematical_credit:0"])has(v,field,"no unobserved optional claim "+field);
const memberMatch=v.match(/const expectedNativeMembers=(\[[^\n]+\]);/);
req(!!memberMatch,"literal native member array extract");
const members=JSON.parse(memberMatch[1]);
req(members.length===49&&new Set(members).size===49&&eq(members,C.native_raw.success_files),"exact49 member contract retained");
req(members.filter(x=>/^stage-results\//.test(x)).length===6&&members.includes("compiler-before-native.json")&&members.includes("compiler-after-native.json"),"six actual stages and both compiler original observations");
req(members.includes("foundation-full93-parent-validation.json")&&members.includes("foundation-full93-acceptance.json")&&members.includes("attempt-result.json"),"literal full93 native record names");
for(const k of ["native_producer","scope","full_interfaces","native_raw"])req(eq(C[k],oldC[k]),"whole contract literal "+k);
req(eq(C.entries.host.record,X.pairs[0].after.record)&&eq(C.entries.host.template,X.pairs[1].after.record),"contract current verifier/template identities");
req(C.entries.host.entry==="verifyFoundationFull93Recovery372ActualHostBoundary"&&C.success_semantics.host==="PASS_GENUINE_FOUNDATION_FULL93_RECOVERY372_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING","contract distinct entry/status");
for(const [key,role] of [["native","native"],["binding_decoder","binding_decoder"],["native_decoder","native_decoder"]])req(eq(norm(C.entries[key].record),norm(L[role].record)),"contract literal source "+role);
req(eq(norm(C.entries.native.template),norm(L.native_template.record)),"contract literal native NULL template");
req(eq(C.host_producer.index,I.producer_index.record)&&eq(C.host_producer.complete_source_input,I.producer_input.record)&&eq(C.host_producer.source_contract,I.producer_contract.record),"contract complete producer evidence");
for(const [field,key] of [["controller","controller"],["spec","spec"],["workflow","workflow"],["inactive","activation"],["selector","selector"]])req(eq(norm(C.host_producer[field]),norm(pool[selected[key]].record)),"contract selected producer "+field);
req(C.host_producer.current_runtime_rows===12&&C.host_producer.current_preflight_records===21&&C.host_producer.complete_publication_rows===45,"contract exact12/21/45 producer inventory");
req(C.outer_route.current_execution===null&&C.outer_route.current_log===null&&C.outer_route.current_terminal_jobs===null&&C.outer_route.current_outputs===null,"contract current observations NULL");
req(C.outer_route.current_parent_receipt==="receipts/current372-parent-validation.json"&&C.outer_route.retained_full34_receipt==="receipts/retained-full34-validation.json","contract exact new and retained receipts");
req(C.outer_route.custody_schema==="p196-foundation-full93-recovery372-complete-custody-v1","contract exact collector schema");
req(C.outer_route.post_binding_allowed_spec_fields.length===0,"no post-review source mutation permitted");
req(C.success_semantics.pre_native_absent_required_bindings_or_attempt_rejects_without_synthesis===true&&C.success_semantics.missing_compiler_after_or_audit_prevents_full_acceptance===true,"partial output cannot pass full acceptance");
req(C.qualification.actual_invocations===0&&C.qualification.synthetic_fixture_invocations===0&&C.qualification.previous_source_gate_reruns===0&&C.qualification.previous_independent_source_checks_rerun===0,"contract honest no-current/old-suite invocations");
req(C.qualification.source_author_has_prior_outer_control_and_actual372_peer_authorship===true&&C.qualification.current_producer_authored_by==="CurrentGaps"&&C.qualification.independent_review_pending===true,"authorship disclosure and separate source peer");
req(X.literal_reuses.length===5,"inverse lists all literal reused bodies");
for(const row of X.literal_reuses)req(row.bytes_unchanged===true&&eq(row.before,row.after)&&eq(norm(row.after),norm(L[row.role].record)),"inverse literal reuse "+row.role);
const NT=JSON.parse(L.native_template.body);
req(Object.values(NT.external_expected).every(x=>x===null)&&eq(NT.raw_files,{}),"native current externals and raw originals remain unbound");
for(const pin of Object.values(selected))has(R,pin,"recipe exact producer pin "+pin);
for(const pin of Object.values(literalPins).filter(x=>x!==literalPins.utility))has(R,pin,"recipe exact literal native/decoder pin "+pin);
has(R,"4071f7a4c37f8f317c58d4628f61654dce0f4cd2","recipe genuine Root372 pin");
has(R,"77b5517ac9ad30d173576f5e15480f5e3f46050f","recipe genuine peer372 pin");
has(R,"FOUNDATION93_RECOVERY372_SOURCE","recipe new marker");
has(R,"FOUNDATION93_HOST_BINDING","recipe preserved binding marker");
req(typeof Function(v+";return verifyFoundationFull93Recovery372ActualHostBoundary;")==="function","selected actual source syntax constructed only, never invoked");
return{
 schema:"p196-foundation-full93-recovery372-actual-controls-source-checks-v1",
 status:"PASS_SOURCE_ONLY_CURRENT_ORIGINALS_NULL",
 checks,check_count:checks.length,
 selected:{verifier:X.pairs[0].after.record,template:X.pairs[1].after.record,contract:X.pairs[2].after.record,recipe:X.pairs[3].after.record},
 whole_inverse:I.inverse.record,inverse_counts:X.counts,literal_reuses:literalPins,
 producer:{index:I.producer_index.record,input:I.producer_input.record,contract:I.producer_contract.record,selected,source_preflight_records:21,runtime_rows:12},
 native_scope:{modules:2,endpoints:3,arguments:93,arities:[24,25,44],stages:6,raw_originals:49,separate_bindings:2,parent:[25,60],initial:[25,64],final:[27,66],group_caps:{wall_seconds:1200,cpu_seconds:1200},prior:{wall_seconds:0,cpu_seconds:0}},
 historical_authority:{failed372_root:T.parent_custody_review.record,failed372_peer:T.parent_custody_peer.record,retained369_root:T.retained_full34_custody_review.record,retained369_peer:T.retained_full34_custody_peer.record},
 current_execution:null,current_originals:null,current_host_result:null,current_native_result:null,
 actual_verifier_invocations:0,decoder_invocations:0,synthetic_fixture_invocations:0,provider_requests:0,original_LOG_requests:0,native_processes:0,archive_requests:0,ref_mutations:0,old_suite_reruns:0,
 qualification:"Focused author source gate; not a native invocation, actual-output admission, independent source review, or artifact-body inspection."
};}
