function checkGuard33StatusCorrection(T,H) {
 const out=[]; const ck=(name,ok)=>{out.push({name,pass:!!ok});};
 const eq=(a,b)=>H.equal(a,b); const J=k=>JSON.parse(T[k]);
 const inverse=J("inverse"), ctx=J("context");
 const old='consumed["status"]=="VERIFIED_ACTUAL_ENTERED_SOURCE_UNION_ONLY"';
 const fresh='consumed["status"]=="CURRENT_AFTER_COMPLETE_ORIGINAL32_PARTITION"';
 ck("original context schema",ctx.schema==="P196_GUARD33_CURRENT_CONSUMPTION_CONTEXT_V1");
 ck("original context exact status",ctx.status==="CURRENT_AFTER_COMPLETE_ORIGINAL32_PARTITION");
 ck("original context count",ctx.count===953);
 ck("five exact changed documents",eq(inverse.documents.map(x=>x.subject),["validate","controller","workflow","template","interface"]));
 for(const d of inverse.documents){
  ck(d.subject+" before complete identity",eq(H.textPin(d.before_utf8),d.before));
  ck(d.subject+" after complete identity",eq(H.textPin(d.after_utf8),d.after));
  let text=d.before_utf8,forward=true;
  for(const e of d.regions){forward=forward&&text.slice(e.start_utf16,e.start_utf16+e.before.length)===e.before;text=text.slice(0,e.start_utf16)+e.after+text.slice(e.start_utf16+e.before.length);}
  ck(d.subject+" forward whole identity",forward&&text===d.after_utf8);
  let reverse=true;
  for(const e of [...d.regions].reverse()){reverse=reverse&&text.slice(e.start_utf16,e.start_utf16+e.after.length)===e.after;text=text.slice(0,e.start_utf16)+e.before+text.slice(e.start_utf16+e.after.length);}
  ck(d.subject+" reverse whole identity",reverse&&text===d.before_utf8);
 }
 const doc=n=>inverse.documents.find(d=>d.subject===n);
 for(const n of ["validate","controller"]){
  const d=doc(n);
  ck(n+" one old predicate",d.before_utf8.split(old).length===2);
  ck(n+" one corrected predicate",d.after_utf8.split(fresh).length===2);
  ck(n+" only required literal changes",d.before_utf8.replace(old,fresh)===d.after_utf8);
  ck(n+" no old predicate remains",!d.after_utf8.includes(old));
 }
 const dc=doc("controller"),dw=doc("workflow"),dt=doc("template");
 ck("workflow only controller binding changes",dw.before_utf8.replace(JSON.stringify(dc.before),JSON.stringify(dc.after))===dw.after_utf8);
 const beforeTemplate=JSON.parse(dt.before_utf8),afterTemplate=JSON.parse(dt.after_utf8);
 beforeTemplate.controller=dc.after;beforeTemplate.workflow=dw.after;
 ck("template only exact dependent pins",eq(beforeTemplate,afterTemplate));
 ck("template stays disabled",afterTemplate.status==="DISABLED_TEMPLATE_NOT_ACTIVATION"&&afterTemplate.stage_commit===null);
 const prior=J("prior_interface"),current=J("current_interface");
 const projection=JSON.parse(JSON.stringify(current));
 delete projection.preentry_correction;
 for(const key of ["controller","workflow","template","validate","controller_inverse","workflow_inverse","validate_inverse"])projection.artifacts[key]=prior.artifacts[key];
 ck("interface only exact binding and qualification changes",eq(projection,prior));
 ck("held freeze explicitly unentered",current.preentry_correction.prior_freeze_status==="HELD_SUPERSEDED_NEVER_STAGED_OR_ACTIVATED");
 ck("finding retained",current.preentry_correction.finding.git_blob==="bc68b2771c7da73acf464d9f577afeed1b73f6d7");
 for(const n of ["authority","manifest","selection","bundle","types","graph","owner","main","finalizer"]){
  ck(n+" original pin unchanged",eq(current.artifacts[n],prior.artifacts[n]));
  ck(n+" exact actual bytes retained",eq(H.textPin(T[n]),prior.artifacts[n]));
 }
 for(const n of ["controller","workflow","validate"]){
  const inv=J(n+"_inverse");let text=inv.before_utf8;let ok=true;
  for(const e of inv.regions){ok=ok&&text.slice(e.start_utf16,e.start_utf16+e.before.length)===e.before;text=text.slice(0,e.start_utf16)+e.after+text.slice(e.start_utf16+e.before.length);}
  ck(n+" full executed32 forward inverse",ok&&text===inv.after_utf8);
  for(const e of [...inv.regions].reverse()){ok=ok&&text.slice(e.start_utf16,e.start_utf16+e.after.length)===e.after;text=text.slice(0,e.start_utf16)+e.before+text.slice(e.start_utf16+e.after.length);}
  ck(n+" full executed32 reverse inverse",ok&&text===inv.before_utf8);
  ck(n+" full inverse current after pin",eq(inv.after,doc(n).after));
 }
 ck("current source/type counts unchanged",eq(current.counts,prior.counts));
 ck("source order unchanged",eq(current.source_order,prior.source_order));
 ck("immutable context is authenticated",eq(H.textPin(T.context),current.preentry_correction.immutable_context));
 ck("original acceptance loop unchanged by single literal",doc("controller").before_utf8.replace(old,fresh)===doc("controller").after_utf8);
 return {schema:"P196_GUARD33_STATUS_CORRECTION_CHECKS_V1",status:"STATIC_TEXT_AND_DATA_ONLY",comparisons:out.length,findings:out.filter(x=>!x.pass),checks:out,execution:{controller:0,helper:0,native:0,original_endpoints:0}};
}
