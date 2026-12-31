function reviewGuard24(x,H){
const checks=[];function ck(label,ok){checks.push({label,ok:!!ok});}
const pin=v=>({git_blob:v.git_blob,bytes:v.bytes,sha256:v.sha256});
for(const [name,iv,current] of x.inverses){
 ck(name+" previous identity",H.equal(H.textPin(iv.previous.text),pin(iv.previous)));
 ck(name+" current identity",H.equal(H.textPin(current),pin(iv.current))&&iv.current.text===current);
 let f=iv.previous.text;
 for(let i=0;i<iv.operations.length;i++){const o=iv.operations[i];ck(name+" forward span "+i,f.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);f=f.slice(0,o.offset_utf16)+o.after+f.slice(o.offset_utf16+o.before.length);}
 ck(name+" whole forward",f===current);let r=current;
 for(let i=iv.operations.length-1;i>=0;i--){const o=iv.operations[i];ck(name+" reverse span "+i,r.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);r=r.slice(0,o.offset_utf16)+o.before+r.slice(o.offset_utf16+o.after.length);}
 ck(name+" whole reverse",r===iv.previous.text);
}
const old=x.inverses[0][1].previous.text,newc=x.controller;
function blocks(t){const starts=[...t.matchAll(/^(?:def|class) ([A-Za-z_0-9]+)\b/gm)];return Object.fromEntries(starts.map((m,i)=>[m[1],t.slice(m.index,starts[i+1]?.index??t.length)]));}
const ob=blocks(old),nb=blocks(newc);
for(const n of x.interface.immutable_functions.literal_names)ck("literal retained definition "+n,ob[n]===nb[n]);
ck("activation guard only new path",ob.activation_guard.replaceAll("original-guard23-ACTIVATE.json","original-guard24-ACTIVATE.json")===nb.activation_guard);
const between=(t,a,b)=>t.slice(t.indexOf(a),t.indexOf(b,t.indexOf(a)));
ck("complete source and imported-type validation literal",between(x.validation,"    for i,t in enumerate(targets):","    all_rows=")===between(x.inverses[2][1].previous.text,"    for i,t in enumerate(targets):","    all_rows="));
ck("source invocation and dependent-block gate literal",between(x.main,"    for index,target in enumerate","    save(OUT/\"FRESH_CACHE_MANIFE")===between(x.inverses[3][1].previous.text,"    for index,target in enumerate","    save(OUT/\"FRESH_CACHE_MANIFE").replaceAll("ORIGINAL_GUARD23_SOURCE_BUILD","ORIGINAL_GUARD24_SOURCE_BUILD"));
ck("failure tail literal",newc.slice(newc.indexOf('if __name__'))===old.slice(old.indexOf('if __name__')));
ck("no archive acquisition helper",!newc.includes("def restore_run_normalize")&&!x.main.includes("restore_run_normalize("));
const m=x.manifest,a=x.authority,c=x.context,g=x.graph,b=x.bundle,t=x.types;
for(const k of ["selection","counts","limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","workflow_path","checkpoint_root","activation_path","global_qualification_policy","owner_freeze"])ck("shared authority "+k,H.equal(a[k],m[k]));
ck("disabled current",a.execution_authorized===false&&a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&newc.includes('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"'));
const strip=(o,ks)=>Object.fromEntries(Object.entries(o).filter(([k])=>!ks.includes(k)));
ck("literal selection",H.equal(strip(x.selection,["schema","status"]),strip(m,["schema","selection"])));
for(const k of ["dependency_cache_sources","quarantined_objects","quarantined_type_audits","old_source_or_type_replays","new_external_archive_acquisitions","first_carrier_objects","external_new_full_public_type_credit"])ck("zero "+k,m.counts[k]===0);
ck("931 consumed exactly",c.count===931&&c.excluded_source_ids.length===931&&new Set(c.excluded_source_ids).size===931&&c.entered_guard23_count===1);
ck("actual source rejection",H.equal(c.entered_guard23,x.adoption.consumed)&&x.adoption.source_and_type_admissions.length===0&&x.batch.results.length===1&&x.batch.results[0].status==="REJECTED");
ck("six truly uninvoked",H.equal(c.guard23_uninvoked,x.adoption.uninvoked)&&x.batch.uninvoked.length===6&&x.batch.imported_type_audit_results.length===0);
ck("fresh source0",m.build_order[0].source.git_blob==="29a36608790869d914fd6686a69acd08446f3852"&&m.build_order[0].public_type_audit.source.git_blob==="44659496d9054129fb00f2bd20a21da6160edd6f");
for(let i=1;i<7;i++)ck("uninvoked exact source "+i,H.equal(m.build_order[i].source,c.guard23_uninvoked[i-1].source));
const seen=new Set(["Std","Lean"]);
ck("all38 saved",g.providers.length===38&&g.counts.first_carrier_providers===0&&g.counts.saved_git_providers===38);
for(const p of g.providers){ck("provider order "+p.module,!seen.has(p.module)&&p.imports.every(n=>seen.has(n))&&p.transport_kind==="SAVED_GIT_PROVIDER");seen.add(p.module);}
ck("88 complete type bindings",t.rows.length===88&&t.modules.length===7&&t.schema==="guard24_current_88_public_type_bindings_v1");
for(let i=0;i<7;i++){
 const q=m.build_order[i],r=b.rows[i];ck("new scope "+i,q.role==="new_guard_source"&&!seen.has(q.module)&&q.imports.every(n=>seen.has(n))&&!c.excluded_source_ids.includes(q.source.git_blob));
 ck("whole source "+i,H.equal(H.textPin(r.full_source),q.source)&&H.equal(r.source,q.source)&&r.module===q.module);
 ck("whole driver "+i,H.equal(H.textPin(r.full_driver),q.public_type_audit.source)&&H.equal(r.driver,q.public_type_audit));
 ck("no proof bypass "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(r.full_source+"\n"+r.full_driver));
 const ts=t.rows.filter(z=>z.source_index===i);
 ck("type count "+i,ts.length===q.public_type_count&&q.audits.length===[6,3,4,4,4,5,11][i]);
 for(const z of ts){
  ck("complete type "+i+"/"+z.type_index,H.equal(z.source,q.source)&&H.equal(z.driver,q.public_type_audit.source)&&r.full_source.slice(z.source_header_start_utf16,z.source_header_end_utf16)===z.complete_source_header&&r.full_driver.slice(z.driver_example_start_utf16,z.driver_example_end_utf16)===z.complete_imported_example&&r.full_source.includes(z.complete_source_declaration)&&H.equal(H.textPin(z.complete_source_header),z.source_header_identity)&&H.equal(H.textPin(z.complete_imported_example),z.imported_example_identity));
 }
 seen.add(q.module);
}
ck("exact closure45",seen.size===47&&g.module_order.length===45);
ck("actual byte totals",b.source_bytes===97730&&b.driver_bytes===32634&&m.counts.source_bytes===97730&&m.counts.driver_bytes===32634);
for(const o of x.owners){ck("separate owner "+o.id,!o.body.includes("Guard24")&&!o.body.includes("29a36608790869d914fd6686a69acd08446f3852"));}
return{schema:"P196_GUARD24_ROOT_INDEPENDENT_CONTROL_CHECKS_V1",comparisons:checks.length,findings:checks.filter(z=>!z.ok),checks,controller_execution:0,source_execution:0,provider_execution:0};
}
