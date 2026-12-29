function buildOriginalD5ContinuationInventory(U,inputs){
const eq=(a,b)=>JSON.stringify(U.canon(a))===JSON.stringify(U.canon(b));
const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
const {report,accepted,projection,restore}=inputs;
const ext=report.complete_original_archive_extraction,bodies=ext.complete_original_text_bodies_by_git,checks=[],rows=[];
function ck(label,ok,evidence){checks.push({label,pass:!!ok,...(evidence===undefined?{}:{evidence})});}
for(const c of report.audit.classifications){
 const g=ext.groups.find(x=>x.group===c.group);ck(c.group+": original archive group",!!g);
 const npPin=g.retained_text_members.find(x=>x.relative==="NATIVE_PLAN.json"),smPin=g.retained_text_members.find(x=>x.relative==="SUMMARY.json");
 const np=JSON.parse(bodies[npPin.git_blob].complete_body),sm=JSON.parse(bodies[smPin.git_blob].complete_body);
 ck(c.group+": complete original plan source count",np.modules.length===16);ck(c.group+": completed summary boundary",sm.results.length===c.completed_summary_count);
 for(const cl of c.unattempted_tail){
  const seq=cl.module_sequence,t=np.modules[seq-1],member=g.complete_member_catalog.find(x=>x.relative==="input_sources/"+t.relative),body=bodies[member.git_blob].complete_body;
  const imports=[...body.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]),start=Number(t.module.match(/\.Source(\d+)Count001024$/)[1]);
  ck(t.short+": original NOT_REACHED classification",cl.status==="NOT_REACHED_BY_NATIVE_DRIVER_IN_COMPLETE_TERMINAL_CENSUS"&&cl.evidence_members.length===0&&cl.native_output_members.length===0&&seq>sm.results.length);
  ck(t.short+": original target and classification",t.module===cl.module&&eq(pin(t.source_pin),pin(cl.source_pin)));
  ck(t.short+": exact source member pin",eq(pin(t.source_pin),pin(member))&&eq(U.textPin(body),pin(member)));
  ck(t.short+": unchanged original direct imports",eq(imports,projection.direct_roots));
  ck(t.short+": exact original universal public contract",body.includes(`theorem valid (hI : D2Inverse) : ValidRange (sourceCheck5 hI) ${start} 1024 :=`));
  ck(t.short+": no admitted module or range repeated",!accepted.records.some(a=>a.module===t.module||a.range?.start===start));
  ck(t.short+": failed51264 and54336 excluded",![51264,54336].includes(start));
  ck(t.short+": disjoint from admitted intervals",accepted.intervals.every(([a,b])=>start+1024<=a||start>=b));
  rows.push({ordinal:rows.length+1,original_group:c.group,original_module_sequence:seq,module:t.module,short:t.short,relative:t.relative,source_pin:pin(t.source_pin),endpoints:t.endpoints,imports,range:{start,count:1024,end_exclusive:start+1024},source_body:body,original_target:t,original_classification:cl,original_plan:pin(npPin),original_summary:pin(smPin),original_archive:g.archive,source_member:member,status:"EXACT_ORIGINAL_UNATTEMPTED_SOURCE_ONLY",selected_for_current_prefix:rows.length<5});
 }
}
ck("exact34 original untouched sources",rows.length===34);
ck("original group sizes11/12/11",eq(report.audit.classifications.map(c=>rows.filter(r=>r.original_group===c.group).length),[11,12,11]));
ck("unique modules",new Set(rows.map(x=>x.module)).size===34);ck("unique original source pins",new Set(rows.map(x=>x.source_pin.git_blob)).size===34);
ck("pairwise range disjointness",rows.every((a,i)=>rows.slice(i+1).every(b=>a.range.end_exclusive<=b.range.start||b.range.end_exclusive<=a.range.start)));
const rp=ext.groups[0].retained_text_members.find(x=>x.relative==="RESTORE_PLAN.json"),oldRestore=JSON.parse(bodies[rp.git_blob].complete_body);
const id=x=>({module:x.module,kind:x.kind,relative:x.relative,...pin(x)}),byRel=new Map(restore.files.map(x=>[x.relative,x]));
ck("old332 exact file counts",oldRestore.module_count===332&&oldRestore.file_count===664&&oldRestore.files.length===664);
for(const f of oldRestore.files)ck("literal original provider identity: "+f.relative,eq(id(f),id(byRel.get(f.relative)||{})));
const oldMods=[...new Set(oldRestore.files.map(x=>x.module))].sort();
ck("332 original set equals closed import projection",eq(oldMods,[...projection.required_modules].sort()));
ck("514 superset counts unchanged",restore.module_count===514&&restore.file_count===1028&&restore.files.length===1028);
ck("609 original import edges close",projection.required_edges.length===609&&projection.required_edges.every(e=>oldMods.includes(e.consumer)&&oldMods.includes(e.provider)));
const selected=rows.slice(0,5),deferred=rows.slice(5);
ck("five original consecutive first entries",selected.every((x,i)=>x.original_group==="d5bulk03"&&x.original_module_sequence===6+i&&x.range.start===56384+1024*i));
return {inventory:{schema:"p196.frontier190.original-d5-unattempted34-continuation.v1",status:"SOURCE_ONLY_FIVE_SELECTED_TWENTY_NINE_DEFERRED_NATIVE_NOT_INVOKED",original_audit_index:inputs.audit_index,original_logical_report:inputs.logical_report,logical_report_whole_GET_FORBIDDEN:true,stopping_cause:inputs.cause,accepted15_authority:inputs.accepted_authority,prior_source_authorities:report.prior_source_authorities,rows,selected_ordinals:selected.map(x=>x.ordinal),deferred_ordinals:deferred.map(x=>x.ordinal),selected_intervals:[[56384,61504]],selected_potential_indices:5120,deferred_potential_indices:29696,all34_potential_indices:34816,accepted15_excluded:accepted.records.map(x=>({module:x.module,source:x.source,range:x.range,acceptance:x.acceptance})),failed_original1024_excluded:[51264,54336],restoration:{classification:"EXACT_REVIEWED_514_PROVIDER_SUPERSET_FOR_D5_NOT_A_MINIMAL_D5_RESTORE",pin:inputs.restore_pin,old332_authority:pin(rp),d5_import_containment:projection},scheduling:inputs.timing,checks,source_generation:0,predicate_evaluation:0,accepted_stage_rechecks:0,native_invocations:0,provider_body_fetches:0,original_artifact_requests:0,ref_mutations:0,mathematical_status:"All34 sources remain unverified; no new full_D5, HeadRigid7, or P196 claim."},oldRestore:{pin:pin(rp),value:oldRestore},checks};
}
