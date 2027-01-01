function verifyGuard26Freeze(I,H){
 const checks=[],ck=(n,v)=>checks.push({name:n,pass:!!v}),eq=(a,b)=>H.canonical(a)===H.canonical(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),pin=(s,p)=>eq(H.textPin(s),p3(p)),J=I.inverse;
 for(const n of ["authority","controller","workflow"]){const d=J[n];ck(n+" inverse before full bytes",d.before_text===I[n].raw&&pin(d.before_text,d.before));ck(n+" inverse after full bytes",d.after_text===I["frozen_"+n].raw&&pin(d.after_text,d.after));}
 ck("exact five assignments",J.authority.changes.length===2&&J.controller.changes.length===2&&J.workflow.changes.length===1);
 const a=JSON.parse(I.authority.raw);ck("disabled authority input",a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&a.execution_authorized===false);a.status="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE";a.execution_authorized=true;
 ck("whole authority independently reconstructed",JSON.stringify(a,null,2)+"\n"===I.frozen_authority.raw);
 const c=I.controller.raw.replace('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"','PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"').replace("AUTHORITY_PIN="+JSON.stringify(p3(I.authority.pin)),"AUTHORITY_PIN="+JSON.stringify(p3(I.frozen_authority.pin)));
 ck("whole controller independently reconstructed",c===I.frozen_controller.raw);
 const w=I.workflow.raw.replace("CONTROLLER_PIN="+JSON.stringify(p3(I.controller.pin)),"CONTROLLER_PIN="+JSON.stringify(p3(I.frozen_controller.pin)));
 ck("whole workflow independently reconstructed",w===I.frozen_workflow.raw);
 for(const n of ["controller","workflow"]){let text=J[n].after_text;for(const o of [...J[n].changes].reverse()){ck(n+" changed field occurs once",text.split(o.after).length===2);text=text.replace(o.after,o.before);}ck(n+" exact reverse",text===J[n].before_text);}
 const ar=JSON.parse(I.frozen_authority.raw);for(const o of [...J.authority.changes].reverse()){ck("authority reverse field "+o.path[0],eq(ar[o.path[0]],o.after));ar[o.path[0]]=o.before;}ck("whole authority reverse",JSON.stringify(ar,null,2)+"\n"===I.authority.raw);
 const funcs=s=>{const ms=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)/gm)],res={};for(let i=0;i<ms.length;i++){let end=i+1<ms.length?ms[i+1].index:s.indexOf('if __name__=="__main__":');if(end<0)end=s.length;res[ms[i][1]]=s.slice(ms[i].index,end);}return res;},oldF=funcs(I.controller.raw),newF=funcs(I.frozen_controller.raw);
 ck("exact same function/class names",eq(Object.keys(oldF),Object.keys(newF)));for(const k of Object.keys(oldF))ck("frozen literal body "+k,oldF[k]===newF[k]);
 ck("manifest pin preserved",I.frozen_controller.raw.includes("MANIFEST_PIN="+JSON.stringify(p3(I.manifest.pin))));ck("selection literal authority",eq(a.selection,I.manifest_doc.selection));
 ck("no source/scope/data amendment",eq(a.counts,I.authority_doc.counts)&&eq(a.source_ids,I.authority_doc.source_ids));
 ck("same literal failure tail",I.controller.raw.slice(I.controller.raw.indexOf('if __name__=="__main__":'))===I.frozen_controller.raw.slice(I.frozen_controller.raw.indexOf('if __name__=="__main__":')));
 return{schema:"P196_GUARD26_DISTINCT_FIVE_FIELD_FREEZE_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
