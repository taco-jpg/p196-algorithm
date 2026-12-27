function verifyRecovery372ControlIndependentSource(I,U){
"use strict";
const checks=[],ck=(v,m)=>{if(!v)throw Error("Recovery372 control source peer: "+m);checks.push({check:m,status:"PASS"});};
const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
const eq=(a,b,m)=>ck(canon(a)===canon(b),m);
function norm(r){ck(r&&typeof r==="object","Identity record exists");const ss=["bytes","size"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>r[k]),gs=["computed_git_blob","git_blob"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>r[k]);ck(ss.length>0&&ss.every(n=>Number.isSafeInteger(n)&&n>=0&&n===ss[0])&&gs.length>0&&gs.every(s=>/^[a-f0-9]{40}$/.test(s)&&s===gs[0])&&/^[a-f0-9]{64}$/.test(r.sha256),"Identity aliases complete and consistent");return{bytes:ss[0],computed_git_blob:gs[0],sha256:r.sha256};}
function exact(r,label){ck(r&&typeof r.body==="string",label+" complete text");const a=U.rawIdentity(U.utf8Encode(r.body,33554432));eq(a,norm(r.record),label+" whole UTF-8/Git/SHA256 identity");return r.body;}
function has(s,t,m){ck(s.includes(t),m);}
function order(s,needles,m){let pos=-1;for(const n of needles){const p=s.indexOf(n,pos+1);ck(p>pos,m+" ordering "+n.slice(0,66));pos=p;}}
ck(I.schema==="p196-recovery372-control-independent-source-input-v1","Exact complete source input schema");
ck(I.current_observed_originals===null,"No future actual originals or success fixture");
eq(I.operations,{old_source_gate_reruns:0,actual_verifier_invocations:0,decoder_invocations:0,synthetic_fixture_invocations:0,Python_invocations:0,Lean_invocations:0,provider_requests:0,LOG_requests:0,archive_requests:0,ref_mutations:0},"Source-only operation limits");
eq(I.selected,{verifier:"74e007eff0b898f1831ba6ff57fdd454ca997591",template:"b4f7c9b345fb0396a8a04ff063fa80d73ddcf686",contract:"d84503e665fd986992c3e658d430f0495f3b0844",recipe:"00bd66ddf97eb01db1c852841a48048ef8f28d81"},"Selected immutable control quartet");
const inv=JSON.parse(exact(I.inverse,"Complete positioned inverse"));
ck(I.inverse.record.computed_git_blob==="a1414891e342955df2d897a85cbdff847e499811","Exact supplied inverse");
eq(inv.counts,{changed_files:4,stages:20,positions:20},"Four complete pairs and twenty positions");
ck(inv.source_only===true&&inv.position_unit==="JavaScript UTF-16 code units; exact complete before and after UTF-8 bodies retained.","Inverse units and source qualification");
ck(Array.isArray(inv.pairs)&&inv.pairs.length===4&&new Set(inv.pairs.map(p=>p.path)).size===4,"Inverse path bijection");
const byName={};let stageCount=0;
for(const p of inv.pairs){
 const before=exact(p.before,"Inverse old "+p.path),after=exact(p.after,"Inverse selected "+p.path);
 ck(p.path.startsWith("research/checkpoints/serotine90-zero-gap-predecessor/foundation-full93-recovery372-actual-controls/"),"Publication directory "+p.path.split("/").pop());
 let value=before;
 for(const s of p.stages){ck(typeof s.label==="string"&&s.label.length>0&&Number.isSafeInteger(s.offset)&&s.offset>=0&&typeof s.removed==="string"&&typeof s.inserted==="string","Complete stage shape "+s.label);ck(value.slice(s.offset,s.offset+s.removed.length)===s.removed,"Forward exact removal "+s.label);value=value.slice(0,s.offset)+s.inserted+value.slice(s.offset+s.removed.length);stageCount++;}
 ck(value===after,"Forward whole reconstruction "+p.path.split("/").pop());
 for(const s of p.stages.slice().reverse()){ck(value.slice(s.offset,s.offset+s.inserted.length)===s.inserted,"Reverse exact removal "+s.label);value=value.slice(0,s.offset)+s.removed+value.slice(s.offset+s.inserted.length);}
 ck(value===before,"Reverse whole reconstruction "+p.path.split("/").pop());byName[p.path.split("/").pop()]=p;
}
ck(stageCount===20,"Exactly twenty reversible edits");eq(inv.pairs.map(p=>p.stages.length),[17,1,1,1],"Seventeen reader edits and three complete metadata edits");
for(const k of ["actual_verifier_invocations","decoder_invocations","synthetic_fixtures","provider_requests","native_processes","ref_changes"])ck(inv[k]===0,"Inverse zero "+k);
const V=byName["VerifyHostBoundary.js"].after.body,T=JSON.parse(byName["HostInput.template.json"].after.body),C=JSON.parse(byName["OutputContract.json"].after.body),R=byName["InputRecipe.md"].after.body;
for(const [name,key] of [["VerifyHostBoundary.js","verifier"],["HostInput.template.json","template"],["OutputContract.json","contract"],["InputRecipe.md","recipe"]])ck(byName[name].after.record.computed_git_blob===I.selected[key],"Selected complete body "+key);
const oldT=JSON.parse(byName["HostInput.template.json"].before.body),oldC=JSON.parse(byName["OutputContract.json"].before.body),old=JSON.parse(exact(I.old_independent_index,"Historical independent764 index"));
ck(I.old_independent_index.record.computed_git_blob==="190e9c923fa397310ac1b4c43898c1ad0b821717"&&old.passed===764,"Old independent764 is provenance only");
ck(inv.old_independent_source_index===I.old_independent_index.record.computed_git_blob,"Inverse binds old independent index");
for(const [name,key] of [["VerifyHostBoundary.js","host"],["HostInput.template.json","host_template"],["OutputContract.json","contract"]])ck(byName[name].before.record.computed_git_blob===old.selected[key],"Old selected identity "+key);
const literalPins={native:"700a3565e532a00d2466a35fed6d2b1cc6043810",native_template:"7640f08e03f68b57db9dc355da3e56042412a59a",binding_decoder:"99f6cc9474da1d3d281b824473691db15113f241",generic_decoder:"f0b23dd08e96aaad9b3dd705396340ac211bfee1",utility:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa"};
ck(inv.literal_reuses.length===5,"Exactly five literal sources reused");
for(const [k,pin] of Object.entries(literalPins)){exact(I.literal[k],"Literal "+k);ck(I.literal[k].record.computed_git_blob===pin,"Exact literal "+k);const row=inv.literal_reuses.find(x=>x.role===(k==="generic_decoder"?"native_decoder":k));ck(!!row&&row.bytes_unchanged===true,"Literal reuse declared "+k);eq(norm(row.before),norm(I.literal[k].record),"Historical literal "+k);eq(norm(row.after),norm(I.literal[k].record),"Selected literal "+k);if(k!=="utility")ck(old.selected[k]===pin,"Old index literal "+k);}
for(const k of ["native_producer","scope","full_interfaces","native_raw"])eq(C[k],oldC[k],"Unchanged full contract "+k);
ck(T.schema==="p196-foundation-full93-recovery372-actual-host-input-v1"&&T.status==="SOURCE_ONLY_GENUINE_FAILED372_AND_RETAINED369_BOUND_ALL_CURRENT_ORIGINALS_NULL","Distinct recovery372 input and inactive status");
ck(T.source_entry==="verifyFoundationFull93Recovery372ActualHostBoundary","Distinct current host entry");eq(norm(T.source_verifier),norm(byName["VerifyHostBoundary.js"].after.record),"Template selected verifier");
const externals=["terminal_jobs","original_log","execution","runner_temp","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original","artifacts_metadata","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"];
for(const k of externals)ck(Object.prototype.hasOwnProperty.call(T,k)&&T[k]===null,"Mandatory NULL external "+k);
eq(Object.keys(T).filter(k=>T[k]===null).sort(),externals.slice().sort(),"Exactly fifteen current NULL inputs");
const fixedPins={baseline_host_source:"a1d6a73d2853113cd28861c11146a6c3da6856eb",baseline_host_spec:"62f476f3fefef666dab8c168bcab9f91f7a7f66f",baseline_host_workflow:"e0563c61e3054667575dbba1b4c9f2a490902075",baseline_inactive_activation:"cc2e671144a3b281c743de244fbc83b77e598e9e",component_scope:"7e1852c933a6c9db6e76d712cbcadd9e88443432",component_binding_template:"b7835502248a22725001c504a094659da27df04d",host_source:"87c136d33c3abeecda996620f6e0ad76cbe92203",host_spec:"2274947371eea72022898e8610eee7705e14880f",host_workflow:"f55f0110401a983375cb064e9ee33133526c4b66",inactive_activation:"a5033819e27764d19ae771be03094b04413eea53",parent_custody_review:"4071f7a4c37f8f317c58d4628f61654dce0f4cd2",parent_custody_peer:"77b5517ac9ad30d173576f5e15480f5e3f46050f",host_selector:"8c742785f74958b282a58c90c81f0ad21bd3f3fe",retained_full34_custody_review:"dcf05cce5d5fdcc25d3860fbf0846473f6f0f77c",retained_full34_custody_peer:"7bb07cccedcc7277dff66d252c0e781947a8929d"};
for(const [k,pin] of Object.entries(fixedPins)){exact(T[k],"Fixed full input "+k);ck(T[k].record.computed_git_blob===pin,"Pinned complete source/authority "+k);}
for(const k of ["baseline_host_source","baseline_host_spec","baseline_host_workflow","baseline_inactive_activation","component_scope","component_binding_template"])ck(T[k].body===oldT[k].body,"Literal unchanged baseline "+k);
const S=JSON.parse(T.host_spec.body),N=JSON.parse(T.component_scope.body),B=JSON.parse(T.component_binding_template.body),A=JSON.parse(T.inactive_activation.body),H=T.host_source.body,W=T.host_workflow.body,Sel=T.host_selector.body,p=S.current372,ret=S.parent,pr=JSON.parse(T.parent_custody_review.body),pp=JSON.parse(T.parent_custody_peer.body);
ck(S.schema==="p196-foundation-full93-recovery372-host-spec-v1"&&S.state==="ROOT_BOUND_ONE_FAILED372_PRIMARY_FOR_FOUNDATION_FULL93","Literal final producer schema and custody state");
eq({source_commit:p.source_commit,base_commit:p.base_commit,run_id:p.run_id,job_id:p.job_id,attempt:p.attempt},{source_commit:"b35862168665d7e9561091675b697b2263745e48",base_commit:"100387d18bb58e44e54b564c4143c8ecc6b0960a",run_id:52114242993,job_id:161144045714,attempt:1},"Fixed failed372 execution");
eq(p.artifact,{id:17977269883,bytes:9081714150,sha256:"db7fbb27d30a713b98962b36ed841d8a77a8f6d08f57462d01fcbd45b8ed7012"},"Sole exact failed372 artifact");
ck(p.payload_files===68&&p.regular_files===69,"Historical68 payloads plus original binding");
eq(p.outcome,{terminal_conclusion:"failure",host_status:"FAILED_NO_FULL_FOUNDATION_FULL93_ACCEPTANCE",failure:{type:"KeyError",message:"'current_primary_artifact'"},component_started:false,component_closed:false,native_failure:null,native_attempt_present:false,native_acceptance_present:false,current_component_binding_present:false,materialized_component_binding_present:false,native_wall_debit:0,native_cpu_debit:0},"Historical372 has no native or binding output");
eq(pr.execution,{source_commit:p.source_commit,base_commit:p.base_commit,run_id:p.run_id,job_id:p.job_id,attempt:1},"Root372 exact execution shape");
eq(pp.execution,{...pr.execution,terminal_outcome:"FAILURE"},"Peer372 original terminal field");
ck(pr.native_processes===0&&pr.new_mathematical_credit===0&&pr.parent369_endpoint_state==="CONSUMED_ONCE_CLOSED","Historical zero-native credit and closed369 endpoint");
eq(norm(pr.new_primary_binding),norm(p.binding_record),"Root372 whole binding pin");eq(norm(pp.custody.binding_record),norm(p.binding_record),"Peer372 whole binding pin");
ck(pp.custody.payload_files===68&&pp.custody.regular_files_including_binding===69&&pp.custody.runtime_companion===null,"Independent372 inventory and omission");
for(const k of ["source_compiles","same_object_replays","full_audits","compiler_observations","new_mathematical_endpoints","added_native_wall_debit","added_native_cpu_debit"])ck(pp.conclusion[k]===0,"Historical no-native field "+k);
ck(ret.artifact.id===17975892589&&ret.artifact.id!==p.artifact.id&&ret.source_commit==="e2a2bbb381ba150ca64b441eefa8aed5cd1a9325"&&ret.run_id===52107789627&&ret.job_id===161123498714,"Retained369 separate historical execution");
eq(ret.outcome,{terminal_conclusion:"success",host_status:"A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED",native_attempt_status:"A0_FULL34_TWO_MODULES_TWO_FULL_ENDPOINTS34_ACCEPTED",component_started:true,component_closed:true},"Retained full34 success is historical");
ck(ret.native_admission_record===null,"No retained full34 theorem installed in parent25");
eq(norm(ret.root_custody_review_record),norm(T.retained_full34_custody_review.record),"Retained369 Root identity");eq(norm(ret.independent_custody_review_record),norm(T.retained_full34_custody_peer.record),"Retained369 independent identity");
eq(C.outer_route.genuine_failed372.execution,{...pr.execution,terminal_outcome:"FAILURE"},"Contract current custody execution");eq(C.outer_route.genuine_failed372.artifact,p.artifact,"Contract sole372 carrier");eq(C.outer_route.genuine_retained369_parent.artifact,ret.artifact,"Contract separate369 carrier");
eq(C.outer_route.retained,["369 virtual","failed366 virtual","audit362 virtual","356 virtual","exact compact320 local"],"Exact retained virtual route");
ck(C.outer_route.current_execution===null&&C.outer_route.current_log===null&&C.outer_route.current_outputs===null,"No future output predicted");
eq(S.component.native_counts,N.counts,"Native count projection");eq(N.targets.map(t=>t.full_statements.map(s=>s.explicit_arguments)),[[24],[25,44]],"Full24 then full25 and full44");
eq(N.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"One1200 native group");eq(N.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"No invented native debit");
ck(N.limits.virtual_memory_bytes===8589934592&&N.limits.one_cpu===true,"Literal8GiB and one CPU");eq(S.native_group_caps,N.native_group_caps,"Host/native caps");eq(S.native_prior_debits,N.prior_native_costs,"Host/native prior");
ck(S.counts.retained_parent_objects===25&&S.counts.retained_parent_context_files===60&&S.counts.initial_context_files===64&&S.counts.final_context_objects===27&&S.counts.final_context_files===66,"Mathematical25/60 to27/66 context");
for(const k of ["accepted_native_reruns","new_parent_objects_installed","whole356_archive_copies","older352_349_extractions","whole_audit_archive_copies","historical_archive_endpoint_requests","whole366_archive_copies","whole369_archive_copies","old_full93_native_stages"])ck(S.counts[k]===0,"Zero repeated scope "+k);
ck(S.counts.whole_current_archives_retained===1&&S.counts.local_compact_zip_extractions===1,"One current carrier and one compact");
ck(S.source_files.length===12&&new Set(S.source_files.map(r=>r.path)).size===12,"Twelve pinned local source rows");
for(const r of S.source_files)ck(/^[a-f0-9]{40}$/.test(r.computed_git_blob),"Full source pin "+r.path);

has(H,'len(records) == 21',"Producer preflight21");has(V,"source.value.selected_files===21","Reader source21");
for(const m of ["FOUNDATION93_RECOVERY372_SOURCE","FOUNDATION93_RECOVERY372_HOST_FAILURE","FOUNDATION93_RECOVERY372_CUSTODY"]){has(H,m,"Producer marker "+m);has(V,m,"Reader marker "+m);}
const sourceNeedles=[
["c.whole_current372_verified===true","Current372 collector flag"],["c.retained_compact320_verified===true","Compact collector flag"],
["current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1","Exact1/1/1 current requests"],
["c.custody_errors===0&&c.unverified_files===0&&c.fallback_upload_paths.length===0","Complete reported custody"],
['primary_binding_body:"ARTIFACT_ONLY"',"No fabricated primary binding"],
['object_payload:"ARTIFACT_ONLY_NOT_ACQUIRED"',"Binary bodies unheld"],
["current_output_archive_body_requests===0","No output archive request"],
["current_output_archive_bodies_held===false","No output archive possession"],
["I.original_log_acquisition_requests===1","Required actual LOG acquisition declaration"],
['const primaryName="foundation-full93-recovery372-"+e.run_id+"-"+e.attempt;',"Primary name matches workflow"],
["const p=spec.current372,retained=spec.parent;","Separate372/369 roles"],
["e.source_commit!==p.source_commit&&e.run_id!==p.run_id&&e.job_id!==p.job_id&&e.source_commit!==retained.source_commit&&e.run_id!==retained.run_id&&e.job_id!==retained.job_id","Current execution distinct from both old executions"],
["job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit&&job.head_branch===spec.branch","Actual job/source/run/branch joins"],
["job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name","Actual workflow/job joins"],
["same(activation,expectedActivation","Exact activation derivation"],["I.activation_delta.length===2","Two activation paths"],
["norm(native.original_log),norm(I.original_log.record)","Same native wholeLOG"],["norm(bindings.original_log),norm(I.original_log.record)","Same binding wholeLOG"],
["const value=JSON.parse(p.body)","Authored authority reserved-number tags preserved"],
["return{raw,record:U.rawIdentity(U.utf8Encode(raw,33554432)),value:U.parseLosslessJSON(raw).value}","Raw marker JSON lossless"],
["sizes.every(x=>Number.isSafeInteger(x)&&x>=0&&x===sizes[0])","Size alias conflict rejection"],
["hashes.every(x=>/^[0-9a-f]{40}$/.test(x)&&x===hashes[0])","Git alias conflict rejection"],
["same(Object.keys(root).sort(),Object.keys(template).sort()","Native binding exact field set"],
['["input_root","runtime_root","whole_current_carrier_custody"]',"Only three materialization fields"],
["bound.whole_current_carrier_custody===root.whole_compact_carrier_custody","Native compact custody distinct from outer"],
["same(b.parent,scope.admitted_parent","Admitted25 authority literal"],
["same(b.compact_parent,spec.nested356.compact_descriptor","Compact320 authority literal"]
];
for(const [s,m] of sourceNeedles)has(V,s,m);
order(V,["const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);","return U.parseLosslessJSON(p.body).value;"],"Whole-byte identity before lossless parse");
ck(S.paths.output_directory==="p196-foundation-full93-recovery372-evidence"&&S.paths.archive==="original/current372-primary.zip","Exact current output namespace");
has(W,"foundation-full93-recovery372-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}","Actual workflow primary name");
eq(S.host_binding_export,C.native_raw.binding_contract,"Exact shared binding export contract");
const E=S.host_binding_export;
eq(E.members,["receipts/current-component-binding.json","receipts/materialized-component-binding.json"],"Exactly two current binding originals");
ck(E.schema==="p196-foundation-full93-post-full34-recovery-host-original-component-bindings-export-v1"&&E.prefix==="FOUNDATION93_HOST_BINDING"&&E.first_transfer_id===8900000000,"Literal binding schema/prefix/IDs");
ck(E.per_file_bytes===1048576&&E.total_original_bytes===2097152&&E.console_bytes===4194304&&E.chunk_raw_bytes===12288&&E.chunk_base64_bytes===16384&&E.maximum_files===2&&E.wall_seconds===20,"Finite binding byte/time caps");
for(const k of ["native_raw_members_added","original_bytes_rewritten","missing_originals_synthesized","provider_requests","native_processes"])ck(E[k]===0,"Binding export zero "+k);
has(I.literal.binding_decoder.body,"report.native_raw_members_added===0","Decoder strict genuine zero guard");has(I.literal.binding_decoder.body,"native_raw_members_added:0","Decoder genuine zero result");
for(const [s,m] of [
["bindings.native_raw_members_added===0","Reader genuine decoder field"],
["report.native_raw_members_added===0","Reader genuine exporter field"],
['report.schema==="p196-foundation-full93-post-full34-recovery-host-original-component-bindings-export-v1"',"Literal export schema guard"],
["same(report.caps,spec.host_binding_export","Exact caps join"],
["same(Object.keys(report.files).sort(),names.slice().sort()","Exact report member bijection"],
["norm(report.files[name]),norm(bindings.files.find(f=>f.member===name).record)","Full report identity join"],
["report.raw_original_bytes_read===bindings.files.reduce","Exact report byte sum"]
])has(V,s,m);

const names=[];
for(const phase of ["before","after"]){const n="compiler-"+phase+"-native";for(const suffix of ["started.json","process-result.json","stdout.bin","stderr.bin"])names.push("stages/"+n+"/"+suffix);names.push(n+".json");}
for(let i=0;i<6;i++){const n=String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][i%3];for(const suffix of ["started.json","process-result.json","stdout.bin","stderr.bin"])names.push("stages/"+n+"/"+suffix);names.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
names.push("foundation-full93-parent-validation.json","foundation-full93-acceptance.json","attempt-result.json");
eq(C.native_raw.success_files,names,"Native49 from six stages and both observations");ck(new Set(names).size===49,"Native49 unique membership");
has(V,"const expectedNativeMembers="+JSON.stringify(names)+";","Reader exact native49 literal");
for(const [s,m] of [
["native.files.length>0&&native.files.length<=49","Absent native output cannot pass"],
["native.errors.length===0&&native.missing_members.length===0&&native.incomplete_transfers.length===0","Corrupt or incomplete transfers reject"],
["new Set(nativeNames).size===nativeNames.length&&nativeNames.every(n=>expectedNativeMembers.includes(n))","Partial result remains a unique allowed subset"],
['if(e.terminal_outcome==="SUCCESS")same(nativeNames.slice().sort(),expectedNativeMembers.slice().sort()',"Only full49 can support success"],
["bindings.files.length===2&&bindings.incomplete.length===0","Both current bindings mandatory"],
["native_admission:false","Host control grants no mathematical admission"]
])has(V,s,m);
ck(C.success_semantics.pre_native_absent_required_bindings_or_attempt_rejects_without_synthesis===true,"Pre-binding failure rejects without synthesis");
ck(C.success_semantics.completed_prefix_retained_as_diagnostic_only===true&&C.success_semantics.missing_compiler_after_or_audit_prevents_full_acceptance===true,"No partial prefix promoted to full admission");
ck(C.scope.modules===2&&C.scope.endpoints===3&&C.scope.primary_explicit_arguments===93&&C.scope.native_stages===6&&C.scope.compiler_observations===2,"Literal mathematical scope");
const P=S.runtime_companion;
eq(P,C.outer_route.exact_runtime_companion_policy,"Complete optional policy equality");
ck(P.complete_regular_files===3&&P.complete_byte_cap===1073741824&&P.selector_wall_seconds===180&&P.selector_external_timeout_seconds===180&&P.selector_external_cleanup_seconds===3,"Optional3/1GiB/180s/3s limits");
ck(P.current_artifact===null&&P.current_manifest_record===null&&P.current_selection===null,"Optional future authority NULL");
eq(P.compact_record,{bytes:622486777,sha256:"5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3",computed_git_blob:"23b23a543042e4c1725fe5554f66bb1b58b9f63f"},"Optional exact compact original");
has(Sel,"FOUNDATION93_RUNTIME_COMPACT","Selector original marker");
for(const [s,m] of [
['marker("FOUNDATION93_RUNTIME_COMPACT",false)',"Optional marker may be absent"],
["r.primary_artifact_id===primary.id&&r.complete_artifact_regular_files===3&&r.native_acceptance===false","Selected marker primary/3files/no credit"],
["U.assertIdentity(bindingRecord,norm(c.binding_record)","Exact selected primary binding"],
["U.assertIdentity(norm(r.compact_record),norm(policy.compact_record)","Exact selected compact"],
["r.complete_uncompressed_bytes===optionalUncompressedBytes&&optionalUncompressedBytes<=policy.complete_byte_cap","Exact byte sum and cap"],
['r.status==="OMITTED_NO_RUNTIME_COMPANION"&&r.native_acceptance_changed===false',"Honest omission"],
["runtimeArtifact===null","No invented artifact on omission"],
['runtimeUploadStep.conclusion!=="success"',"No successful upload claim for unobserved artifact"],
['selectorStep.conclusion==="success"&&runtimeUploadStep.conclusion==="success"',"Both genuine optional steps required"],
["primaryRows.length===1&&runtimeRows.length<=1&&primaryRows.length+runtimeRows.length===arts.length","Exact primary+optional metadata namespace"],
["a.workflow_run.id===e.run_id&&a.workflow_run.head_sha===e.source_commit","Artifact source/run joins"],
['I.original_log.body.includes("Artifact ID is "+a.id)',"Upload receipt artifact ID join"],
["I.original_log.body.includes(a.digest.slice(7))","Upload receipt digest join"]
])has(V,s,m);
for(const s of ["manifest_body_held:false","manifest_body_in_primary:false","manifest_identity_is_selector_report_only:true","artifact_payload_acquired:false","archive_payload_identity_authenticated:false","exact_member_bijection_verified_from_archive:false","native_admission_affected:false","new_mathematical_credit:0"])has(V,s,"Metadata-only optional qualification "+s);
ck(C.outer_route.optional_observation.artifact_payload_authentication_claimed===false&&C.outer_route.optional_observation.archive_member_bijection_claimed===false,"Contract excludes unobserved payload claims");
JSON.parse(exact(I.final_producer_source_peer,"Completed producer source review"));
ck(I.final_producer_source_peer.record.computed_git_blob==="b866b61eb4ae9fb9cab60d593588ef626f78541a","Prior producer review explicit");
const read=JSON.parse(exact(I.read_map,"Complete interface read note"));ck(read.source_only===true&&read.current_originals===null,"Read note source-only");
has(R,"49","Recipe native49");has(R,"372","Recipe current372");has(R,"369","Recipe retained369");
ck(C.entries.host.entry===T.source_entry&&C.entries.host.record.computed_git_blob===I.selected.verifier&&C.entries.host.template.computed_git_blob===I.selected.template,"Contract/template entry joins");
for(const k of ["host_source","host_spec","host_workflow","inactive_activation","host_selector"])has(V,T[k].record.computed_git_blob,"Verifier authenticates "+k);
return{schema:"p196-recovery372-control-independent-source-checks-v1",status:"PASS_INDEPENDENT_SOURCE_ONLY_NO_ACTUAL_OUTPUT_CLAIM",passed:checks.length,checks,selected:I.selected,full_inverse:I.inverse.record,counts:{inverse_pairs:4,inverse_positions:20,literal_reuses:5,fixed_full_input_bodies:15,current_null_fields:15,source_preflight_records:21,retained372_payloads:68,retained372_regular_files:69,native_success_members:49,separate_current_bindings:2},source_only:true,actual_or_synthetic_invocations:0,old_source_gate_reruns:0,decoder_invocations:0,native_processes:0,provider_requests:0,original_LOG_requests:0,archive_requests:0,ref_mutations:0,qualification:"Complete source and inverse review; no current execution, original output, archive payload or mathematical acceptance claimed. Historical764 and producer522 reused without invocation.",authorship_disclosure:"Reviewer authored prior host/plumbing and some literal verification primitives and reviewed producer522. This review is independent from StripStates' new control authorship, not from inherited producer or native-verifier authorship."};
}
