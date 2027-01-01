return function(H,inputRaw,rawByRole){
"use strict";
const I=JSON.parse(inputRaw),checks=[],P={},byRole={};
const need=(v,label)=>{checks.push({label,pass:!!v});if(!v)throw Error(label);};
const samePin=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const valid=p=>p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{40}$/.test(p.git_blob)&&/^[0-9a-f]{64}$/.test(p.sha256);
need(I.schema==="p196.root.fixed210.guard-and-tail-status-input.v1","input-schema");
need(I.records.length===16&&new Set(I.records.map(r=>r.role)).size===16,"exact16-roles");
need(JSON.stringify(Object.keys(rawByRole).sort())===JSON.stringify(I.records.map(r=>r.role).sort()),"complete-domain");
for(const r of I.records){
 need(valid(r.identity)&&samePin(H.pin(rawByRole[r.role]),r.identity),"whole:"+r.role);
 need(r.endpoint_tuple.mode==="100644"&&r.endpoint_tuple.type==="blob"&&r.endpoint_tuple.sha===r.identity.git_blob&&r.endpoint_tuple.size===r.identity.bytes,"typed-endpoint:"+r.role);
 P[r.role]=JSON.parse(rawByRole[r.role]);byRole[r.role]=r;
}
const rows=[];
function ev(role,list,kind,arr){
 return arr.map((x,index)=>{
  need(typeof x.module==="string"&&valid(x.source),"source-tuple:"+role+":"+list+":"+index);
  if(kind==="recorded_accepted_original")need(valid(x.object),"object:"+role+":"+index);
  return {module:x.module,source:x.source,recorded_disposition:kind,original_status:x.status??x.verification_status??null,object:x.object??null,public_types:x.public_types??null,ordered_source_audits:x.ordered_source_audits??null,ordered_type_audits:x.ordered_type_audits??null,ordered_audits:x.ordered_audits??x.audits??null,complete_original_record:byRole[role].identity,json_pointer:"/"+list+"/"+index};
 });
}
for(const [role,a,r,u]of [["guard33",0,2,12],["guard34",4,1,14],["guard36",1,1,17],["prior_guard31_copy",1,1,12]]){
 const p=P[role];
 need(p.source_and_type_admissions.length===a&&p.rejected_sources.length===r&&p.uninvoked.length===u,"guard-partition:"+role);
 need((role==="guard33"?p.findings===0:Array.isArray(p.findings)&&p.findings.length===0)&&p.provider_recompilations===0&&p.new_external_archive_acquisitions===0,"guard-original-scope:"+role);
 const accepted=ev(role,"source_and_type_admissions","recorded_accepted_original",p.source_and_type_admissions);
 need(accepted.every(x=>x.original_status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"),"guard-accept-status:"+role);
 const events=[...accepted,...ev(role,"rejected_sources","recorded_rejected_original",p.rejected_sources),...ev(role,"uninvoked","recorded_uninvoked_original",p.uninvoked)];
 need(new Set(events.map(x=>x.module+"@"+x.source.git_blob)).size===events.length,"guard-disjoint:"+role);
 rows.push({role,record:byRole[role].identity,status:p.status,counts:{accepted:a,rejected:r,uninvoked:u},public_types:accepted.reduce((n,x)=>n+x.public_types,0),qualification:p.qualification,global_status:p.global_status,events,prior_copy_only:role==="prior_guard31_copy",verification_scope:"Recorded original source and imported public-type processes. This projection adds no independent kernel replay or current canonical credit."});
}
const g=P.guard35,j=P.guard35_jobs.jobs,reg=P.guard35_registration,rel=P.guard35_release;
need(g.status==="CLOSED_ORIGINAL35_PRE_ENTRY_FAILURE_ZERO_SOURCE_OR_TYPE_ENTRY","guard35-status");
need(g.unentered_selected_sources.length===19&&g.source_result_partition_complete===false,"guard35-domain");
need(g.execution_facts.source_processes===0&&g.execution_facts.provider_processes===0&&g.execution_facts.imported_type_processes===0&&g.execution_facts.new_object_admissions===0&&g.execution_facts.new_full_type_admissions===0&&g.execution_facts.consumed_source_ids.length===0,"guard35-zero-entry");
need(j.length===1&&j[0].id===g.job_id&&j[0].run_id===g.run_id&&j[0].conclusion==="failure"&&j[0].status==="completed","guard35-completed-job");
need(samePin(g.terminal_jobs,byRole.guard35_jobs.identity)&&samePin(reg.jobs_metadata,byRole.guard35_jobs.identity)&&samePin(reg.release,byRole.guard35_release.identity),"guard35-metadata-joins");
need(reg.run_id===g.run_id&&reg.job_id===g.job_id&&reg.activation_commit===g.activation_commit&&reg.stage_commit===g.stage_commit&&rel.stage_commit===g.stage_commit,"guard35-run-joins");
need(rel.actual35_started===false&&reg.actual_observer_invoked===false&&g.execution_facts.actual_result_observer_invocations===0,"guard35-chronological-not-overwritten");
const g35ev=ev("guard35","unentered_selected_sources","recorded_unentered_infrastructure",g.unentered_selected_sources);
need(g35ev.every(x=>x.original_status==="NOT_STARTED_DUE_TO_PRE_ENTRY_CONTROLLER_FAILURE"),"guard35-all-unentered");
const g36=rows.find(x=>x.role==="guard36");
for(const e of g36.events)need(g35ev.some(x=>x.module===e.module&&samePin(x.source,e.source)),"guard35-to36-exact-source:"+e.module);
rows.push({role:"guard35",record:byRole.guard35.identity,status:g.status,counts:{accepted:0,rejected_source_processes:0,unentered:19},qualification:g.qualification,events:g35ev,verification_scope:"Authenticated original pre-entry infrastructure failure as recorded; no source/type process occurred. Earlier readiness and pending-review snapshots remain separate."});
for(const [role,wantA,wantR]of [["ffba101",4,1],["ffba103",1,4],["ffba105",3,2],["ffba107",1,1],["ffba111",5,0]]){
 const p=P[role];let accepted,rejected,acceptKey,rejectKey;
 if(p.outcomes){accepted=p.outcomes.filter(x=>x.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS");rejected=p.outcomes.filter(x=>x.status==="COMPILE_OR_INLINE_AUDIT_REJECTED");acceptKey=rejectKey="outcomes";need(accepted.length+rejected.length===p.outcomes.length,"tail-outcome-domain:"+role);}
 else {accepted=p.accepted??p.selected;rejected=p.rejected??[];acceptKey=p.accepted?"accepted":"selected";rejectKey="rejected";}
 need(accepted.length===wantA&&rejected.length===wantR,"tail-count:"+role);
 need(p.checks.every(c=>(c.pass??c.passed??c.ok)===true),"tail-recorded-checks:"+role);
 const acceptedEvents=ev(role,acceptKey,"recorded_accepted_original",accepted).map((e,i)=>({...e,json_pointer:"/"+acceptKey+"/"+(p.outcomes?p.outcomes.indexOf(accepted[i]):i)}));
 const rejectedEvents=ev(role,rejectKey,"recorded_rejected_original",rejected).map((e,i)=>({...e,json_pointer:"/"+rejectKey+"/"+(p.outcomes?p.outcomes.indexOf(rejected[i]):i)}));
 const events=[...acceptedEvents,...rejectedEvents];
 need(new Set(events.map(x=>x.module+"@"+x.source.git_blob)).size===events.length,"tail-disjoint:"+role);
 if(p.findings)need(p.findings.length===0,"tail-no-findings:"+role);
 if(p.copied_source_compiles!==undefined)need(p.copied_source_compiles===0&&p.copied_source_replays===0,"tail-no-copy-replay:"+role);
 rows.push({role,record:byRole[role].identity,status:p.status,counts:{accepted:wantA,rejected:wantR},qualification:p.qualification??p.qualifications??p.verification_scope??null,mathematical_status:p.mathematical_status??p.open_objectives??p.P196??null,events,verification_scope:"Recorded exact original compile, same-object kernel and imported-axiom passes only. Full original receipts and hypotheses remain in the bound records; no new execution or canonical acceptance."});
}
const z=P.ffba108_zero,bad=P.ffba108_original_erroneous_emission,entry=P.ffba111_original_entry,late=P.ffba111;
need(z.status==="ALL_SIX_ORIGINAL_SELECTED_SOURCES_UNENTERED"&&z.targets.length===6,"tail-zero-status");
need(samePin(z.original_admission,byRole.ffba108_original_erroneous_emission.identity),"tail-bad-emission-join");
need(bad.frozen_manifest!==undefined&&bad.manifest===undefined&&z.precise_diagnosis.expected_key==="manifest"&&z.precise_diagnosis.emitted_key==="frozen_manifest"&&z.precise_diagnosis.compiler_or_mathematical_failure===false,"tail-zero-infrastructure-cause");
need(z.targets.every(t=>t.invocations===0&&t.verification_status===null&&["UNENTERED_INFRASTRUCTURE_STOP","UNENTERED_BLOCKED"].includes(t.status)),"tail-zero-all-six");
need(samePin(entry.zero_entry_adoption,byRole.ffba108_zero.identity)&&samePin(late.original_admission,byRole.ffba111_original_entry.identity)&&samePin(entry.manifest,late.manifest),"tail-first-entry-record-joins");
const later=rows.find(x=>x.role==="ffba111").events,zero=ev("ffba108_zero","targets","recorded_unentered_infrastructure",z.targets);
const sameSources=later.filter(e=>zero.some(x=>x.module===e.module&&samePin(x.source,e.source)));
const changedSources=later.filter(e=>!sameSources.includes(e));
need(sameSources.length===4&&changedSources.length===1,"tail-first-entry-exact-versus-changed");
need(changedSources[0].source.git_blob==="bae048b057b3655f308d70a3a2714025bee2b5f5"&&zero.some(x=>x.module===changedSources[0].module&&x.source.git_blob==="f8c9f4a6f6dc608a5df609099ae41438cf03322a"),"tail-joint-witness-distinct-source");
rows.push({role:"ffba108_zero",record:byRole.ffba108_zero.identity,status:z.status,counts:{accepted:0,rejected_source_processes:0,unentered:6},qualification:z.disposition,diagnosis:z.precise_diagnosis,events:zero});
const accepted=rows.flatMap(r=>r.events.filter(e=>e.recorded_disposition==="recorded_accepted_original").map(e=>({...e,role:r.role})));
const rejected=rows.flatMap(r=>r.events.filter(e=>e.recorded_disposition==="recorded_rejected_original").map(e=>({...e,role:r.role})));
const versionRelations=[];
for(const a of accepted)for(const b of rejected)if(a.module===b.module&&a.source.git_blob!==b.source.git_blob)versionRelations.push({module:a.module,rejected:{role:b.role,source:b.source},accepted:{role:a.role,source:a.source},qualification:"Different exact source identities. Original failure is retained, not transferred or erased."});
return JSON.stringify({schema:"p196.root.fixed210.guard-and-tail-original-status-projection.v1",status:"PASS_STATIC_ORIGINAL_RECORD_PARTITIONS_WITH_EXPLICIT_LIMITS",input:H.pin(inputRaw),records:I.records,checks,rows,version_relations:versionRelations,first_entry_relations:{four_literal_sources:sameSources.map(x=>({module:x.module,source:x.source})),one_distinct_source:changedSources.map(x=>({module:x.module,source:x.source})),original_six_zero_events_retained:true},qualification:["The checker authenticates16 complete original records and checks their selected recorded partitions and version joins; it does not reexecute their Lean processes or recover opaque evidence pins.","Guard source/imported-type admission is reported with that exact scope. The present checker does not invent a separate original official-kernel replay absent from these selected status records.","All conditional hypotheses and exact original interfaces remain in the original complete records and linked source/type evidence. No conditional theorem is treated as a constructed global witness.","Copied prior Guard31 is a historical record, not new mathematical credit. Repaired identities never inherit failed identities as proofs.","All source-only packages and unselected later records retain their original unverified/pending status. This finite projection is not an exhaustive semantic audit of every incoming payload.","Current canonical Lean compilation, all same-object replay/audit gates, final path/version preservation, and main publication remain separate. P196 and the unrestricted original DFA obstruction remain open."],original_endpoint_requests:0,new_Lean_execution:0,current_canonical_native_credit:false},null,2)+"\n";
};