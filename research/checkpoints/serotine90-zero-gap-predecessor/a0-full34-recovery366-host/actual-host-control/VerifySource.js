/* Source-only delta checker. It never invokes the actual verifier or any decoder. */
function checkRecoveredFull34RecoveryHostControlSource(I,U){
"use strict";
const checks=[],memo=new Map();
const record=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
const digest=b=>{if(!memo.has(b))memo.set(b,U.rawIdentity(U.utf8Encode(b,U.LIMITS.logical_record_bytes)));return memo.get(b);};
const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
const equal=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
function ck(name,value){if(!value)throw Error("RECOVERY_HOST_SOURCE: "+name);checks.push({name,status:"PASS"});}
function full(name,x){ck(name+" complete body",x&&typeof x.body==="string");ck(name+" full byte identity",equal(digest(x.body),record(x.record)));return x.body;}
function parts(name,s,values){values.forEach((p,i)=>ck(name+" "+i,s.includes(p)));}
ck("no current evidence or fixture",I.current_execution===null&&I.current_original_log===null&&I.current_artifacts===null&&I.current_native_admission===null);
ck("all forbidden invocation counts zero",Object.values(I.operations).every(x=>x===0));
for(const [name,x]of Object.entries(I.selected))full("selected "+name,x);
for(const [name,x]of Object.entries(I.baseline))full("baseline "+name,x);
const V=I.selected.verifier.body,D=I.selected.decoder.body,T=JSON.parse(I.selected.template.body),DT=JSON.parse(I.selected.decoder_template.body),C=JSON.parse(I.selected.contract.body);
Function(V);Function(D);ck("syntax only; selected functions not invoked",true);
ck("exact prior verifier0a06",record(I.baseline.verifier.record).computed_git_blob==="0a06e264d0c769b39c0d0b9c37f97188dece119e");
ck("exact prior decoderdfa37",record(I.baseline.decoder.record).computed_git_blob==="dfa37c1f0c4fc13cac9169367c7139ef6de29259");
ck("decoder is literal previous reviewed body",D===I.baseline.decoder.body);
const N=I.native_actual;
full("literal native verifier",N.verifier);full("literal native contract",N.output_contract);
ck("native1e786 unchanged",record(N.verifier.record).computed_git_blob==="1e7866cc90777211e2b192cf1bb18a13e2f89d92");
ck("native output contract unchanged",record(N.output_contract.record).computed_git_blob==="e2784ed546d969684e9a03f9df41c20d7f0bc8cc");
ck("no native actual invocation",N.invocations===0);
const inv=JSON.parse(full("complete delta inverse",I.inverse));
let count=0,literal=0;
for(const p of inv.pairs){
 let s=full(p.name+" before",p.before);full(p.name+" after",p.after);
 if(p.stages.length===0)literal++;
 for(const [i,x]of p.stages.entries()){
  ck(p.name+" before "+i,equal(digest(s),record(x.before)));
  ck(p.name+" exact deletion "+i,Number.isInteger(x.position)&&x.position>=0&&s.slice(x.position,x.position+x.deleted.length)===x.deleted);
  s=s.slice(0,x.position)+x.inserted+s.slice(x.position+x.deleted.length);
  ck(p.name+" after "+i,equal(digest(s),record(x.after)));count++;
 }
 ck(p.name+" whole forward",s===p.after.body);
 for(const [i,x]of [...p.stages].reverse().entries()){
  ck(p.name+" exact reverse "+i,s.slice(x.position,x.position+x.inserted.length)===x.inserted);
  s=s.slice(0,x.position)+x.deleted+s.slice(x.position+x.inserted.length);
 }
 ck(p.name+" whole backward",s===p.before.body);
}
ck("complete inverse counts",inv.counts.pairs===inv.pairs.length&&inv.counts.stages===count&&inv.counts.positions===count&&inv.counts.literal_pairs===literal);
for(const [name,key]of [["host_actual_verifier","verifier"],["binding_decoder","decoder"],["actual_input_template","template"],["binding_decoder_template","decoder_template"],["host_output_contract","contract"]]){
 const p=inv.pairs.find(p=>p.name===name);
 ck("inverse selected endpoint "+name,!!p&&p.after.body===I.selected[key].body);
}
for(const [name,x]of Object.entries(I.producer.selected))full("producer "+name,x);
const H=I.producer.selected.host.body,S=JSON.parse(I.producer.selected.spec.body),W=I.producer.selected.workflow.body,Q=I.producer.selected.selector.body;
ck("fixed producer selected by complete contract",equal(C.selected_producer.host,record(I.producer.selected.host.record))&&equal(C.selected_producer.spec,record(I.producer.selected.spec.record))&&equal(C.selected_producer.workflow,record(I.producer.selected.workflow.record))&&equal(C.selected_producer.selector,record(I.producer.selected.selector.record)));
ck("template complete selected producer",T.host_source.body===H&&T.host_spec.body===I.producer.selected.spec.body&&T.host_workflow.body===W&&T.host_selector.body===Q);
ck("all declared current slots null",T.required_null_fields.length>=15&&T.required_null_fields.every(k=>T[k]===null));
ck("decoder expected externals null",DT.log===null&&Object.values(DT.expected).every(x=>x===null));
ck("decoder native count remains49 contract",DT.members.length===2&&C.prospective_native.success_original_files===49&&C.prospective_native.stages===6&&C.prospective_native.explicit_arguments===34);
const marker=/const RECOVERY_FIXED=(\{[^\n]*\});/.exec(V);
ck("exact fixed producer binding is concrete",!!marker);
const F=JSON.parse(marker[1]);ck("literal recovery fixed contract",equal(F,I.fixed_recovery_contract));
ck("final draft no NULL source binding gate",!V.includes("RECOVERY_PRODUCER_BINDING = null"));
for(const [field,kind,leaf]of [["root_review_file","root_admission_record","root.original.json"],["peer_review_file","independent_review_record","peer.original.json"]]){
 const path=S.accepted_next18_input[field],rows=S.source_files.filter(r=>r.path===path);
 ck("closed exact current alias "+field,path===F.directory+"/accepted349/"+leaf&&rows.length===1);
 ck("closed exact admitted349 alias bytes "+field,equal(record(rows[0]),record(S.accepted_next18[kind])));
}
parts("actual alias validation retained",V,["spec.source_files.filter(row=>row.path===path)","rows.length===1","norm(spec.accepted_next18[recordKey])"]);
ck("producer source alias preflight reviewed",I.producer.interface.source_alias_preflight_before_provider===true);
const list=/const expectedNativeMembers=(\[[^\n;]*\]);/.exec(V),oldList=/const expectedNativeMembers=(\[[^\n;]*\]);/.exec(I.baseline.verifier.body);
ck("literal unchanged native49 member grammar",!!list&&!!oldList&&list[1]===oldList[1]&&JSON.parse(list[1]).length===49&&new Set(JSON.parse(list[1])).size===49);
parts("complete native49 or truthful present subset",V,["native.files.length>0&&native.files.length<=49","native.errors.length===0&&native.missing_members.length===0&&native.incomplete_transfers.length===0","new Set(nativeNames).size===nativeNames.length","if(e.terminal_outcome===\"SUCCESS\")same(nativeNames.slice().sort()"]);
parts("two original bindings and zero-added distinction",V,["bindings.files.length===2","bindings.native31_files_added===0","report.native_raw_members_added===0","report.run_id===String(e.run_id)&&report.attempt===String(e.attempt)"]);
parts("exact unchanged materialization boundaries",V,["[\"input_root\",\"runtime_root\",\"whole_current_carrier_custody\"]","same(bound[k],root[k],\"Only three materialization substitutions \"+k)","Object.keys(root).sort(),Object.keys(template).sort()"]);
ck("native unchanged2/2/34/6",equal(S.component.unchanged_scope,{new_modules:2,full_endpoints:2,explicit_arguments:34,native_stages:6}));
ck("native group1200 prior0",equal(S.component.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&S.component.native_prior_debits.wall_seconds===0&&S.component.native_prior_debits.cpu_seconds===0);
ck("context27/66->27/70->29/72",S.counts.parent_objects===27&&S.counts.parent_context_files===66&&S.counts.initial_context_files===70&&S.counts.final_objects===29&&S.counts.final_context_files===72);
ck("binding export remains literal",equal(S.host_binding_export,I.literal_binding_export));
ck("native49 plus binding2",S.output_raw_contract.success_native_files===49&&S.output_raw_contract.separate_original_host_binding_files===2);
for(const [k,v]of Object.entries(F.markers))ck("actual marker "+k,V.includes('marker("'+v+'"'));
parts("original bytes and native admission separation",V,["U.parseLosslessJSON","U.assertIdentity(logId,norm(I.original_log.record)","native_admission:false","object_payload:\"ARTIFACT_ONLY_NOT_ACQUIRED\"","primary_binding_body:\"ARTIFACT_ONLY\""]);
parts("optional output remains non-authoritative",V,["SELECTED_BUT_NO_COMPANION_ARTIFACT","OMITTED_NO_PARTIAL_COMPANION_SELECTION","manifest_body_held:false,manifest_body_in_primary:false","does_not_change_native_acceptance:true"]);
ck("primary upload before optional selection",W.indexOf("id: primary")>=0&&W.indexOf("id: primary")<W.indexOf("id: compact")&&W.includes("always() && steps.primary.outcome == 'success'"));
ck("literal inherited companion no proof credit",Q.includes('"native_acceptance":False')&&Q.includes('"primary_retained":True,"native_acceptance_changed":False'));
ck("no original366 success or proof invention",C.failure_history_mathematical_credit===false&&C.failure366_native_attempts===0&&C.current_native_admission===null);

ck("restoration source gate is distinctly identified",I.recovery.status==="SAVED_CORE_RESTORED_NEW_SOURCE_GATE_NO_CLAIM_OF_LOST_BYTES_RECOVERY");
ck("lost staged artifacts remain explicitly unheld",I.recovery.lost_staged_bodies.length===5&&I.recovery.lost_staged_bodies.every(x=>x.whole_body_recovered===false));
ck("selected saved core retained literally",I.recovery.selected_core_changed===false&&I.recovery.saved_inverse===record(I.inverse.record).computed_git_blob);
full("final complete producer author index",I.producer.author_index);
const PI=JSON.parse(I.producer.author_index.body);
ck("final producer authority pin",record(I.producer.author_index.record).computed_git_blob==="0afd15aafda371681f50862356ceb5c71e8e0031");
ck("complete producer source/runtime cardinality",PI.runtime_file_count===29&&PI.source_gate_records===28);
const R=JSON.parse(full("pinned authored Root366 report",T.parent_custody_review));
const P=JSON.parse(full("pinned authored peer366 report",T.parent_custody_peer));
const A=JSON.parse(full("separate retained audit362 report",T.retained_audit_custody_review));
ck("exact historical Root366 identity",record(T.parent_custody_review.record).computed_git_blob==="7577b545983bf56af1dfa47cce3d74ada8744f76");
ck("exact historical peer366 identity",record(T.parent_custody_peer.record).computed_git_blob==="c26c8a7b0c3a38c997ef1442ec44315494145a03");
ck("exact separate audit362 identity",record(T.retained_audit_custody_review.record).computed_git_blob==="cd82882fe84ecf36401b145d5f67c4a74f135808");
ck("authored past reports preserve separate executions",equal(R.execution,P.execution)&&R.execution.source_commit===S.parent.source_commit&&R.execution.run_id===S.parent.run_id&&R.execution.job_id===S.parent.job_id&&R.execution.attempt===1&&R.execution.terminal_outcome==="FAILURE");
ck("historical Root zero native debit",R.native_stages===0&&R.native_wall_debit===0&&R.native_cpu_debit===0&&R.native_acceptance===false);
ck("historical peer zero new native credit",P.conclusion.current_native_stages===0&&P.conclusion.added_native_wall_debit===0&&P.conclusion.added_native_cpu_debit===0&&P.conclusion.new_mathematical_endpoints===0&&P.conclusion.native_acceptance===false);
ck("past primary records agree",equal(R.output_primary,P.custody.output_primary)&&R.output_primary.id===S.parent.artifact.id&&R.output_primary.size_in_bytes===S.parent.artifact.bytes&&R.output_primary.digest==="sha256:"+S.parent.artifact.sha256);
ck("past binding records agree",equal(record(R.current_output_binding_record),record(P.custody.primary_binding_record))&&equal(record(R.current_output_binding_record),S.parent.primary_binding_record));
ck("both historical binding bodies remain artifact-only",R.current_output_binding_body==="ARTIFACT_ONLY_UNREQUESTED"&&P.custody.primary_binding_body==="ARTIFACT_ONLY_UNREQUESTED");
ck("past366 and retained362 never conflated",S.parent.artifact.id===17972463584&&S.retained_audit.artifact.id===17971991313&&S.parent.artifact.id!==S.retained_audit.artifact.id);
parts("current verifier keeps distinct historical bodies",V,["parent_custody_peer","retained_audit_custody_review","original366_native_debit:{wall_seconds:0,cpu_seconds:0}","authority_source_aliases:aliasRows","virtual_retained_audit:spec.retained_audit.artifact"]);
const pre=H.slice(H.indexOf("def source_preflight("),H.indexOf("\nclass Full34Host"));
ck("producer aliases close before current metadata or intake",pre.indexOf("validate_authority_source_paths(spec)")>=0&&pre.indexOf("validate_authority_source_paths(spec)")<pre.indexOf("h.current_environment(spec)")&&pre.indexOf("validate_failed366_authorities(spec, workspace)")>=0);
ck("input restored only from saved whole sources",I.recovery.original_or_native_reacquisitions===0&&I.recovery.actual_or_fixture_invocations===0);

return {schema:"p196-full34-recovery-restored-host-control-source-checks-v1",status:"PASS_SOURCE_ONLY_CURRENT_ORIGINALS_NULL",checks_passed:checks.length,checks_failed:0,checks,selected:Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,record(v.record)])),inverse_counts:inv.counts,native_actual:record(N.verifier.record),fixed_recovery_contract:F,recovery:I.recovery,operations:I.operations,current_execution:null,current_original_log:null,current_native_admission:null};
}
