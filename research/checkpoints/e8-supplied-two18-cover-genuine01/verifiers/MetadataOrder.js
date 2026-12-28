function verifyTwo18MetadataCorrection(oldR,newR,oldD,newD,sourceAPI,postSevenAcceptance){
 const checks=[],c=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const canon=v=>JSON.stringify((function s(x){if(Array.isArray(x))return x.map(s);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,s(x[k])]));return x;})(v)),eq=(a,b)=>canon(a)===canon(b);
 const without=(o,ks)=>Object.fromEntries(Object.entries(o).filter(([k])=>!ks.includes(k)));
 c("required exactly one order field correction",eq(without(oldR,["topological_order"]),without(newR,["topological_order"])));
 c("same102 order membership",eq([...oldR.topological_order].sort(),[...newR.topological_order].sort()));
 c("base exact102 records",eq(oldD.base.accepted_required_records,newD.base.accepted_required_records)&&eq(newR.records,newD.base.accepted_required_records));
 c("base only accepted and logical order fields changed",eq(without(oldD.base,["accepted_required_order","logical_order"]),without(newD.base,["accepted_required_order","logical_order"])));
 const order=(label,names,imports)=>{c(label+" unique members",names.length===new Set(names).size);const pos=new Map(names.map((n,i)=>[n,i]));for(const n of names)for(const p of imports[n]||[])if(p.startsWith("P196."))c(label+" dependency "+n+" <- "+p,pos.has(p)&&pos.get(p)<pos.get(n));};
 const acceptedImports=Object.fromEntries(Object.entries(newR.records).map(([n,r])=>[n,r.imports]));
 order("required102",newR.topological_order,acceptedImports);
 c("required102 and base order exact",eq(newR.topological_order,newD.base.accepted_required_order));
 const baseImports={...acceptedImports,...Object.fromEntries(newD.base.pending_providers.map(p=>[p.module,p.imports])),[sourceAPI.modules[0].module]:sourceAPI.modules[0].imports};
 order("base105",newD.base.logical_order,baseImports);
 const r=newD.residual,ps=r.separately_accepted_postseven;
 c("separate PostSeven exact native source",eq(ps.source,postSevenAcceptance.source));
 c("separate PostSeven exact native object",eq(ps.object,postSevenAcceptance.object));
 c("separate PostSeven endpoints",eq(ps.endpoints,postSevenAcceptance.endpoints));
 c("separate PostSeven has no derived record",ps.record_in_derived_successor_map===null&&r.compatible_runtime_map===null&&r.union_created===false);
 c("base remains independent of PostSeven",newD.base.PostSeven_dependency===false&&newD.base.Foundation_dependency===false&&newD.base.LateFifteen_dependency===false);
 const allImports={...baseImports,[r.separately_accepted_foundation.module]:r.separately_accepted_foundation.record.imports,[ps.module]:ps.imports,...Object.fromEntries(r.pending_providers.filter(p=>p.imports).map(p=>[p.module,p.imports])),[r.module]:sourceAPI.modules[1].imports};
 order("residual109 logical only",r.logical_order,allImports);
 c("pending exact old minus PostSeven",eq(oldD.residual.pending_providers.filter(p=>p.module!==ps.module),r.pending_providers));
 c("all sources unchanged",eq(oldD.base.source,newD.base.source)&&eq(oldD.residual.source,newD.residual.source));
 return{schema:"p196.two18.independent-metadata-order-correction.v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,scope:"Order and authority metadata only; no source change, accepted-input union, object execution, or residual theorem approval."};
}
