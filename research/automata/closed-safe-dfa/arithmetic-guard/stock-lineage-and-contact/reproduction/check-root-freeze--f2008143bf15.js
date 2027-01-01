function(B,F,H){
 const checks=[],eq=(a,b)=>H.canonical(a)===H.canonical(b),ck=(id,a,b=true)=>checks.push({id,pass:eq(a,b)}),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),D=x=>JSON.parse(x.raw);
 const inv=D(F.inverse);ck("freeze current interface",inv.interface,pin(B.interface.pin));ck("exact five permitted fields",inv.permitted_fields,D(B.interface).root_freeze.permitted_fields);ck("no other mutation",inv.other_mutations,0);
 for(const k of ["authority","controller","workflow"]){const r=inv[k];ck(k+" exact old identity",r.before,pin(H.textPin(B[k].raw)));ck(k+" exact new identity",r.after,pin(H.textPin(F[k].raw)));ck(k+" complete before",r.complete_before_utf8,B[k].raw);ck(k+" complete after",r.complete_after_utf8,F[k].raw);}
 const a=D(B.authority),fa=D(F.authority);a.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";a.execution_authorized=true;
 ck("authority only two assignments",JSON.stringify(a,null,2)+"\n",F.authority.raw);const ar=D(F.authority);ar.status="DISABLED_REVIEW_REQUIRED";ar.execution_authorized=false;ck("authority whole inverse",JSON.stringify(ar,null,2)+"\n",B.authority.raw);
 ck("complete authority structured before",inv.authority.complete_before,D(B.authority));ck("complete authority structured after",inv.authority.complete_after,fa);
 let c=B.controller.raw.replace('PLAN_STATUS="DISABLED_REVIEW_REQUIRED"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(pin(B.authority.pin)),"AUTHORITY_PIN="+JSON.stringify(pin(F.authority.pin)));
 ck("controller only two assignments",c,F.controller.raw);
 const cr=F.controller.raw.replace('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','PLAN_STATUS="DISABLED_REVIEW_REQUIRED"').replace("AUTHORITY_PIN="+JSON.stringify(pin(F.authority.pin)),"AUTHORITY_PIN="+JSON.stringify(pin(B.authority.pin)));
 ck("controller whole inverse",cr,B.controller.raw);
 const w=B.workflow.raw.replace("CONTROLLER_PIN="+JSON.stringify(pin(B.controller.pin)),"CONTROLLER_PIN="+JSON.stringify(pin(F.controller.pin)));
 ck("workflow only one assignment",w,F.workflow.raw);ck("workflow whole inverse",F.workflow.raw.replace("CONTROLLER_PIN="+JSON.stringify(pin(F.controller.pin)),"CONTROLLER_PIN="+JSON.stringify(pin(B.controller.pin))),B.workflow.raw);
 ck("all function bodies literal through freeze",F.controller.raw.slice(F.controller.raw.indexOf("\ndef require")),B.controller.raw.slice(B.controller.raw.indexOf("\ndef require")));
 ck("current task",fa.task,"root494839-original-guard31");ck("authority current manifest",fa.manifest,pin(B.manifest.pin));ck("authority current selection",fa.selection,pin(B.selection.pin));
 ck("current manifest controller pin",JSON.parse(F.controller.raw.match(/^MANIFEST_PIN=(.+)$/m)[1]),pin(B.manifest.pin));
 ck("current authority controller pin",JSON.parse(F.controller.raw.match(/^AUTHORITY_PIN=(.+)$/m)[1]),pin(F.authority.pin));
 ck("current controller workflow pin",JSON.parse(F.workflow.raw.match(/^\s*CONTROLLER_PIN=(.+)$/m)[1]),pin(F.controller.pin));
 ck("same temp31 reader/writer",F.workflow.raw.includes("original-guard31-ACTIVATE.json")&&F.controller.raw.includes('Path(os.environ["RUNNER_TEMP"])/"original-guard31-ACTIVATE.json"'));
 ck("uppercase required stage path",F.controller.raw.includes('CHECKPOINT_ROOT+"/CONTROLLER.py"'));ck("current source count14",fa.source_ids.length,14);
 ck("current type89",fa.counts.new_public_types,89);ck("current audit66",fa.counts.total_source_ordered_axioms,66);ck("current copied49",fa.counts.restored_qualified_objects,49);
 return{schema:"FRONTIER_GUARD31_EXACT_CORRECTED_ROOT_FREEZE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
