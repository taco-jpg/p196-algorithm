
function reviewNative61Sources(I,H){
const checks=[];const check=(name,ok,detail)=>checks.push({name,ok:!!ok,...(ok?{}:{detail})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const sel=I.selection.subjects,inv=I.inventory.subjects,bundle=I.bundle.sources;
const accepted=new Map(I.registry.map(x=>[x.module,x]));
const used=new Set(I.ledger.consumed_source_ids),disposed=new Map(I.dispositions.dispositions.map(x=>[x.index,x]));
const newMath=new Map(I.new_math.subjects.map(x=>[x.module,x]));
const selected=new Map(sel.map(x=>[x.module,x]));
check("exact76",sel.length===76&&inv.length===76&&bundle.length===76);
check("unique-modules",selected.size===76);
check("unique-fresh-source-identities",new Set(sel.map(x=>x.source.git_blob)).size===76);
check("canonical-registry1053",I.registry.length===1053&&accepted.size===1053);
check("canonical-consumed732",used.size===732&&I.ledger.count===732);
const partitions={measured_repair:0,original60_uninvoked:0,new_math:0},oldUninvoked=[],repairOld=[];
for(let k=0;k<sel.length;k++){
const x=sel[k],v=inv[k],b=bundle[k],a=I.admission.subjects[k];
check("ordered-index:"+k,x.index===k&&v.index===k&&a.index===k);
check("inventory-selection-exact:"+k,eq(x,v));
check("full-source-pin:"+k,eq(H.textPin(b.full_source),x.source));
check("bundle-subject:"+k,b.module===x.module&&eq(b.source,x.source)&&eq(b.imports,x.imports)&&eq(b.audits,x.audits));
check("admission-subject:"+k,a.module===x.module&&eq(a.source,x.source)&&a.partition===x.partition);
check("unconsumed:"+k,!used.has(x.source.git_blob));
check("unaccepted:"+k,!accepted.has(x.module));
const literalImports=[...b.full_source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
const literalAudits=[...b.full_source.matchAll(/^#print axioms .+$/gm)].map(m=>m[0]);
const options=[...b.full_source.matchAll(/^set_option .+$/gm)].map(m=>m[0]);
check("literal-imports:"+k,eq(literalImports,x.imports));
check("literal-ordered-audits:"+k,eq(literalAudits,x.literal_ordered_audits)&&literalAudits.length===x.audits.length);
check("literal-options:"+k,eq(options,x.options));
check("no-forbidden-proof-tokens:"+k,!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\s/m.test(b.full_source));
if(x.partition==="measured_repair"){
partitions.measured_repair++;repairOld.push(x.original60_index);
const d=disposed.get(x.original60_index);
check("measured-rejected-parent:"+k,d?.classification==="CONSUMED_COMPLETE_REJECTED"&&eq(d.source,x.original_source)&&used.has(d.source.git_blob)&&x.source.git_blob!==d.source.git_blob);
check("closed-repair-peer:"+k,!!x.source_review_authority.independent_peer?.git_blob&&I.repair_peers.includes(x.source_review_authority.independent_peer.git_blob));
}else if(x.partition==="unchanged_uninvoked"){
partitions.original60_uninvoked++;oldUninvoked.push(x.original60_index);
const d=disposed.get(x.original60_index);
check("explicit-original60-uninvoked:"+k,d?.classification==="EXPLICIT_UNINVOKED"&&eq(d.source,x.source));
}else if(x.partition==="new_math"){
partitions.new_math++;const n=newMath.get(x.module);
check("closed-new-math-peer:"+k,!!n&&eq(n.source,x.source)&&eq(n.independent_peer,x.source_review_authority.independent_peer));
}else check("recognized-partition:"+k,false,x.partition);
for(const dep of x.imports)if(dep.startsWith("P196.")){
const s=selected.get(dep),r=accepted.get(dep);
check("direct-import-available:"+k+":"+dep,!!s||!!r);
if(s)check("direct-cohort-order:"+k+":"+dep,s.index<k);
}
}
check("seven-repair-count",partitions.measured_repair===7);
check("fifty-unchanged-count",partitions.original60_uninvoked===50);
check("nineteen-new-count",partitions.new_math===19);
check("exact-seven-rejected-indices",eq(repairOld.slice().sort((a,b)=>a-b),[2,11,18,21,38,45,49]));
const oldExpected=I.dispositions.dispositions.filter(x=>x.classification==="EXPLICIT_UNINVOKED").map(x=>x.index).sort((a,b)=>a-b);
check("all-original60-uninvoked-exactly-once",eq(oldUninvoked.slice().sort((a,b)=>a-b),oldExpected));
check("all-new-math-exactly-once",newMath.size===19&&[...newMath.keys()].every(m=>selected.has(m)));
const visit=new Set(),active=new Set(),cycles=[],missing=[],edges=[];
function walk(m){
if(active.has(m)){cycles.push(m);return;}
if(visit.has(m))return;
const x=selected.get(m)||accepted.get(m);if(!x){missing.push(m);return;}
active.add(m);
for(const dep of x.imports){edges.push({from:m,to:dep});if(dep.startsWith("P196."))walk(dep);}
active.delete(m);visit.add(m);
}
for(const x of sel)walk(x.module);
const graphMap=new Map(I.closure.graph.nodes.map(x=>[x.module,x]));
check("reachable699",visit.size===699);
check("accepted-reachable623",[...visit].filter(m=>!selected.has(m)).length===623);
check("no-missing-cycle",missing.length===0&&cycles.length===0,{missing,cycles});
check("full-recorded-closure-matches",visit.size===graphMap.size&&[...visit].every(m=>graphMap.has(m)));
for(const m of visit){
const x=selected.get(m)||accepted.get(m),g=graphMap.get(m);
check("closure-node-source:"+m,eq(x.source,g?.source));
check("closure-node-imports:"+m,eq(x.imports,g?.imports));
}
const auditCount=sel.reduce((n,x)=>n+x.audits.length,0),bytes=sel.reduce((n,x)=>n+x.source.bytes,0);
check("545-ordered-audits",auditCount===545);
check("1065051-source-bytes",bytes===1065051);
return {schema:"P196_NATIVE61_ROOT_SOURCE_REVIEW_CHECKS_V1",counts:{checks:checks.length,findings:checks.filter(x=>!x.ok).length,subjects:sel.length,partitions,audits:auditCount,bytes,closure:visit.size,accepted_reachable:visit.size-sel.length},checks,failures:checks.filter(x=>!x.ok),scope:"Static exact source selection/dependency review. No certificate evaluation, Lean invocation, accepted provider replay or whole-object kernel recheck."};
}
