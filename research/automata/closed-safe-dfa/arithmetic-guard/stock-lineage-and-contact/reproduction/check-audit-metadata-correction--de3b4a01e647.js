function(B,N,C,H){
 const checks=[],eq=(a,b)=>H.canonical(a)===H.canonical(b),ck=(id,a,b=true)=>checks.push({id,pass:eq(a,b)}),D=x=>JSON.parse(x.raw),pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),path=(x,p)=>p.reduce((v,k)=>v?.[k],x);
 const fix=D(C);ck("finding retained",fix.finding.git_blob,"745c830514bf931c8844840649cc13716dc75004");ck("old first freeze held",fix.first_Root_freeze.status.includes("HELD"));
 ck("unchanged full source API",fix.source_API_unchanged.git_blob,"4e64283d51161c045293801b1f975c1bdae99270");ck("unchanged source",fix.source_unchanged.git_blob,"6eed976d2b7b75ddeecbe205804421a3130d3970");ck("unchanged driver",fix.driver_unchanged.git_blob,"6cb8b13d62ebcca83f48b6a329494d2ae7a69cfe");
 const oldAudits=D(B.manifest).build_order[1].audits,names=oldAudits.map(x=>x.qualified_name);ck("eleven original ordered qualified names",fix.qualified_names,names);ck("exact eight documents",fix.documents.map(r=>r.name),["bundle","types","selection","manifest","authority","template","controller","workflow"]);
 let projections=0,pinChanges=0;
 const allowedPinPairs=Object.keys(N).filter(k=>B[k]&&N[k].pin.git_blob!==B[k].pin.git_blob).map(k=>[pin(B[k].pin),pin(N[k].pin)]);
 for(const d of fix.documents){const before=B[d.name],after=N[d.name];ck(d.name+" whole before pin",d.before,pin(H.textPin(before.raw)));ck(d.name+" whole after pin",d.after,pin(H.textPin(after.raw)));
 if(d.edits){let fw=D(before),rev=D(after);for(let i=0;i<d.edits.length;i++){const e=d.edits[i],p=e.path;ck(d.name+" recorded old value "+i,path(fw,p),e.before);ck(d.name+" recorded new value "+i,path(rev,p),e.after);
 const projection=e.before&&typeof e.before==="object"&&!Array.isArray(e.before)&&typeof e.before.qualified_name==="string"&&e.after===e.before.qualified_name&&typeof p.at(-1)==="number";
 const pinEdit=["git_blob","bytes","sha256"].includes(p.at(-1))&&allowedPinPairs.some(([a,b])=>eq(path(D(before),p.slice(0,-1)),a)&&eq(path(D(after),p.slice(0,-1)),b));
 ck(d.name+" only qualified-name projection or dependent pin "+i,projection||pinEdit);if(projection)projections++;if(pinEdit)pinChanges++;
 path(fw,p.slice(0,-1))[p.at(-1)]=JSON.parse(JSON.stringify(e.after));}
 for(const e of [...d.edits].reverse())path(rev,e.path.slice(0,-1))[e.path.at(-1)]=JSON.parse(JSON.stringify(e.before));
 ck(d.name+" full forward serialization",JSON.stringify(fw,null,2)+"\n",after.raw);ck(d.name+" full inverse serialization",JSON.stringify(rev,null,2)+"\n",before.raw);
 }else{ck(d.name+" complete before snapshot",d.complete_before_utf8,before.raw);ck(d.name+" complete after snapshot",d.complete_after_utf8,after.raw);}
 }
 ck("exact eight eleven-entry projections",projections,88);
 let c=B.controller.raw;for(const k of ["manifest","authority"])c=c.replace(JSON.stringify(pin(B[k].pin)),JSON.stringify(pin(N[k].pin)));ck("whole controller only two pin replacements",c,N.controller.raw);
 ck("workflow only current controller pin",B.workflow.raw.replace(JSON.stringify(pin(B.controller.pin)),JSON.stringify(pin(N.controller.pin))),N.workflow.raw);
 ck("all complete public type rows literal",D(B.types).rows,D(N.types).rows);
 for(let i=0;i<14;i++){ck("whole source bytes unchanged "+i,D(B.bundle).rows[i].full_source,D(N.bundle).rows[i].full_source);ck("whole driver bytes unchanged "+i,D(B.bundle).rows[i].full_driver,D(N.bundle).rows[i].full_driver);}
 for(const k of ["validate","main","finalizer","graph","owner"])ck("unchanged component "+k,D(N.interface).artifacts[k],pin(B[k].pin));
 ck("corrected authority schema literal",D(N.authority).schema,D(B.authority).schema);ck("corrected authority disabled",D(N.authority).execution_authorized,false);
 const m=D(N.manifest);ck("corrected Lineage source audit strings",m.build_order[1].audits,names);ck("corrected Lineage driver audit strings",m.build_order[1].public_type_audit.audits,names);ck("all current expected audits string-valued",m.build_order.every(t=>t.audits.every(x=>typeof x==="string")&&t.public_type_audit.audits.every(x=>typeof x==="string")));
 ck("no type/source count changes",m.counts,D(B.manifest).counts);ck("no exclusion changes",m.current_consumption_context,D(B.manifest).current_consumption_context);
 return{schema:"FRONTIER_GUARD31_AUDIT_METADATA_CORRECTION_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,qualified_name_projections:projections,dependent_pin_scalar_changes:pinChanges};
}
