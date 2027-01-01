function checkGuard30Control(d,H){
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok});
 const eq=(label,a,b)=>ck(label,H.equal(a,b));
 const pin=(label,w,p)=>eq(label,H.textPin(w.raw),p);
 const blocks=s=>{const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)/gm)];return ms.map((m,i)=>({name:m[1],raw:s.slice(m.index,ms[i+1]?.index??s.length)}));};
 const constant=(s,n)=>{const m=s.match(new RegExp("^[ \\t]*"+n+"=(.+)$","m"));if(!m)throw Error("Missing constant "+n);return JSON.parse(m[1]);};
 const replaceOnce=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Not unique region");return s.replace(a,b);};
 const before=d.parent.raw,current=d.current.raw,iv=d.inverse;
 pin("parent controller",d.parent,iv.before);pin("current controller",d.current,iv.after);
 eq("complete parent controller",iv.complete_before_utf8,before);eq("complete current controller",iv.complete_after_utf8,current);
 eq("exact five changed regions",iv.regions.map(r=>r.name),["header","activation_guard","validate_inputs","finalizer","main_and_failure_tail"]);
 let forward=before;for(const r of [...iv.regions].sort((a,b)=>b.before_start_utf16-a.before_start_utf16)){eq("inverse old span "+r.name,before.slice(r.before_start_utf16,r.before_start_utf16+r.before.length),r.before);forward=forward.slice(0,r.before_start_utf16)+r.after+forward.slice(r.before_start_utf16+r.before.length);}
 eq("whole controller forward",forward,current);
 let reverse=current;for(const r of [...iv.regions].sort((a,b)=>b.after_start_utf16-a.after_start_utf16)){eq("inverse new span "+r.name,current.slice(r.after_start_utf16,r.after_start_utf16+r.after.length),r.after);reverse=reverse.slice(0,r.after_start_utf16)+r.before+reverse.slice(r.after_start_utf16+r.after.length);}
 eq("whole controller reverse",reverse,before);
 const oldB=blocks(before),newB=blocks(current),changed=new Set(["activation_guard","validate_inputs","finalize_prior_cloud_inventory","main"]);
 eq("function/class names and order",newB.map(x=>x.name),oldB.map(x=>x.name));
 const protected_bodies=[];for(let i=0;i<oldB.length;i++)if(!changed.has(oldB[i].name)){eq("literal inherited body "+oldB[i].name,newB[i].raw,oldB[i].raw);protected_bodies.push({name:oldB[i].name,pin:H.textPin(oldB[i].raw)});}
 eq("literal inherited functions/classes count",protected_bodies.length,27);
 const region=n=>iv.regions.find(r=>r.name===n);
 eq("activation guard sole current filename",region("activation_guard").after,region("activation_guard").before.replaceAll("original-guard29-ACTIVATE.json","original-guard30-ACTIVATE.json"));
 for(const [key,n]of [["validate","validate_inputs"],["main","main_and_failure_tail"],["finalizer","finalizer"]])eq("complete current component "+key,d[key].raw,region(n).after);
 let expectedMain=region("main_and_failure_tail").before.replaceAll("guard29","guard30").replaceAll("GUARD29","GUARD30");
 expectedMain=expectedMain.replaceAll('        "guard28_consumption_snapshot":m["guard28_consumption_snapshot"],','        "guard28_consumption_snapshot":m["guard28_consumption_snapshot"],\n        "guard29_consumption_snapshot":m["guard29_consumption_snapshot"],');
 eq("main only current literals and two snapshot rows",region("main_and_failure_tail").after,expectedMain);
 eq("main two latest snapshot rows",(d.main.raw.match(/"guard29_consumption_snapshot":m\["guard29_consumption_snapshot"\]/g)||[]).length,2);
 const tailMark='if __name__=="__main__":';ck("main/failure-tail marker present",before.includes(tailMark)&&current.includes(tailMark));
 if(before.includes(tailMark)&&current.includes(tailMark))eq("literal exception/finally tail",current.slice(current.indexOf(tailMark)),before.slice(before.indexOf(tailMark)));
 eq("finalizer only current inventory schema",region("finalizer").after,region("finalizer").before.replaceAll("P196_GUARD29_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1","P196_GUARD30_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1"));
 ck("historical adopted28 result schema retained",d.finalizer.raw.includes("P196_GUARD29_ADOPTED_GUARD28_COPY_RESULT_V1"));
 const validationBefore=region("validate_inputs").before,validationAfter=region("validate_inputs").after;
 const sourceMarker='    graph=json.loads(get_blob(m["current_dependency_bindings"]))';
 const endMarker='    save(OUT/"INPUTS_VERIFIED.json"';
 const a=validationBefore.indexOf(sourceMarker),b=validationAfter.indexOf(sourceMarker);
 const z=validationBefore.indexOf(endMarker),y=validationAfter.indexOf(endMarker);
 ck("shared source/type gate boundaries present",a>=0&&b>=0&&z>a&&y>b);
 if(a>=0&&b>=0&&z>a&&y>b)eq("graph/source/type gate only current metadata literals",validationAfter.slice(b,y),validationBefore.slice(a,z).replaceAll("P196_ORIGINAL_GUARD29_EXACT_DEPENDENCIES_V1","P196_ORIGINAL_GUARD30_EXACT_DEPENDENCIES_V1").replaceAll("P196_GUARD29_CURRENT_SOURCE_OWNER_QUALIFICATION_V1","P196_GUARD30_CURRENT_SOURCE_OWNER_QUALIFICATION_V1").replaceAll("P196_ORIGINAL_GUARD29_COMPLETE_SOURCE_BUNDLE_V1","P196_ORIGINAL_GUARD30_COMPLETE_SOURCE_BUNDLE_V1").replaceAll("P196_ORIGINAL_GUARD29_82_COMPLETE_PUBLIC_TYPES_V1","P196_ORIGINAL_GUARD30_82_COMPLETE_PUBLIC_TYPES_V1").replaceAll("200137","200404"));
 for(const n of ["ORIGINAL_GUARD29_SOURCE_BUILD","original-guard29-ACTIVATE.json"])ck("no current stale generation "+n,!d.main.raw.includes(n)&&!region("activation_guard").after.includes(n));
 eq("current authority schema",d.authority.doc.schema,"P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1");
 eq("disabled status",d.authority.doc.status,"DISABLED_REVIEW_REQUIRED");eq("disabled execution",d.authority.doc.execution_authorized,false);
 eq("controller authority pin",constant(current,"AUTHORITY_PIN"),d.authority.pin);eq("controller manifest pin",constant(current,"MANIFEST_PIN"),d.manifest.pin);
 eq("controller disabled plan",constant(current,"PLAN_STATUS"),"DISABLED_REVIEW_REQUIRED");
 for(const k of ["controller","authority","workflow","manifest","selection"])eq("template "+k,d.template.doc[k],d[k==="controller"?"current":k].pin);
 eq("inert template status",d.template.doc.status,"DISABLED_TEMPLATE_NOT_ACTIVATION");eq("inert template stage",d.template.doc.stage_commit,null);
 const wi=d.workflowInverse;pin("parent workflow",d.parentWorkflow,wi.before);pin("current workflow",d.workflow,wi.after);
 eq("workflow complete parent",wi.complete_before_utf8,d.parentWorkflow.raw);eq("workflow complete current",wi.complete_after_utf8,d.workflow.raw);
 let wf=d.parentWorkflow.raw;for(const s of wi.substitutions){eq("workflow substitution count "+s.before.slice(0,24),wf.split(s.before).length-1,s.count);wf=wf.split(s.before).join(s.after);}eq("whole workflow forward",wf,d.workflow.raw);
 let wb=d.workflow.raw;for(const s of [...wi.substitutions].reverse())wb=wb.split(s.after).join(s.before);eq("whole workflow reverse",wb,d.parentWorkflow.raw);
 eq("workflow controller pin",constant(d.workflow.raw,"CONTROLLER_PIN"),d.current.pin);
 ck("active temp30 writer",d.workflow.raw.includes("original-guard30-ACTIVATE.json"));ck("active temp30 reader",region("activation_guard").after.includes("original-guard30-ACTIVATE.json"));
 ck("no stale temp29 writer/reader",!d.workflow.raw.includes("original-guard29-ACTIVATE.json")&&!region("activation_guard").after.includes("original-guard29-ACTIVATE.json"));
 ck("uppercase staged controller path",region("activation_guard").after.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'));
 for(const fix of d.correction.files){const old=d.initial[fix.name],now=d[fix.name==="controller"?"current":fix.name],r=fix.region;pin("schema correction before "+fix.name,old,fix.before);pin("schema correction after "+fix.name,now,fix.after);eq("schema correction old span "+fix.name,old.raw.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);eq("schema correction forward "+fix.name,old.raw.slice(0,r.start_utf16)+r.after+old.raw.slice(r.start_utf16+r.before.length),now.raw);eq("schema correction reverse "+fix.name,now.raw.slice(0,r.start_utf16)+r.before+now.raw.slice(r.start_utf16+r.after.length),old.raw);}
 const oldAuthority=JSON.parse(d.initial.authority.raw);oldAuthority.schema=d.authority.doc.schema;eq("only authority schema corrected",JSON.stringify(oldAuthority,null,2)+"\n",d.authority.raw);
 const fr=d.freeze;eq("exact five permitted freeze fields",fr.permitted_fields,d.interface.root_freeze.permitted_fields);
 for(const k of ["authority","controller","workflow"]){const old=d[k==="controller"?"current":k],now=d.frozen[k],pair=fr[k];pin("freeze input "+k,old,pair.before);pin("freeze output "+k,now,pair.after);const br=k==="authority"?JSON.stringify(pair.complete_before,null,2)+"\n":pair.complete_before_utf8,ar=k==="authority"?JSON.stringify(pair.complete_after,null,2)+"\n":pair.complete_after_utf8;eq("freeze complete before "+k,br,old.raw);eq("freeze complete after "+k,ar,now.raw);}
 const authExpected=JSON.parse(d.authority.raw);authExpected.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";authExpected.execution_authorized=true;eq("freeze authority only two assignments",JSON.stringify(authExpected,null,2)+"\n",d.frozen.authority.raw);
 let controlExpected=replaceOnce(current,'PLAN_STATUS="DISABLED_REVIEW_REQUIRED"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"');
 controlExpected=replaceOnce(controlExpected,"AUTHORITY_PIN="+JSON.stringify(d.authority.pin),"AUTHORITY_PIN="+JSON.stringify(d.frozen.authority.pin));
 eq("freeze controller only two assignments",controlExpected,d.frozen.controller.raw);
 eq("freeze workflow sole controller pin",replaceOnce(d.workflow.raw,"CONTROLLER_PIN="+JSON.stringify(d.current.pin),"CONTROLLER_PIN="+JSON.stringify(d.frozen.controller.pin)),d.frozen.workflow.raw);
 eq("frozen authority schema preserved",JSON.parse(d.frozen.authority.raw).schema,d.authority.doc.schema);
 eq("frozen controller authority linkage",constant(d.frozen.controller.raw,"AUTHORITY_PIN"),d.frozen.authority.pin);
 eq("frozen workflow controller linkage",constant(d.frozen.workflow.raw,"CONTROLLER_PIN"),d.frozen.controller.pin);
 eq("frozen manifest literal",constant(d.frozen.controller.raw,"MANIFEST_PIN"),d.manifest.pin);
 eq("freeze preserved schema finding",fr.preserved_schema_finding,Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,d.findingPin[k]])));
 return {schema:"P196_GUARD30_INDEPENDENT_CONTROL_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),protected_bodies,execution:{controller:0,python:0,lean:0,endpoints:0}};
}
