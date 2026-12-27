(function deriveNative643(i,H,P){
const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
const plan=JSON.parse(i.files["target_plan.json"]),oldPlan=JSON.parse(i.old["target_plan.json"]),core=JSON.parse(i.files["core673.json"]),pairs=JSON.parse(i.files["accepted339_closure.json"]).pairs,selected=JSON.parse(i.providerFiles["selected339_pairs.json"]),prior=JSON.parse(i.old["accepted337_closure.json"]).pairs;
const authority=new Map(core.pairs.map((r,n)=>[r.module,{...r,ordinal:n+1}])),reached=new Set(),earlier=new Set(),walks=[];
function visit(m,from){
 if(!m.startsWith("P196.")){ck("standard_import:"+from+":"+m,/^(Init|Std|Lean)(\.|$)/.test(m));return;}
 if(reached.has(m))return;
 const r=authority.get(m);ck("accepted_import:"+from+":"+m,!!r);if(!r)return;
 reached.add(m);for(const child of r.imports)visit(child,m);
}
let bodies=0,audits=0,source_bytes=0;
for(const [n,t]of plan.targets.entries()){
 const facts=P.sourceFacts(i.files[t.source_file]),p=H.id(i.files[t.source_file]);bodies+=facts.bodies.length;audits+=facts.audits.length;source_bytes+=p.bytes;
 ck("target_order:"+t.module,t.module===oldPlan.targets[n+2].module);
 ck("target_source:"+t.module,p.sha256===t.source_sha256&&p.git_blob===t.source_git_blob&&p.bytes===t.source_bytes);
 ck("target_imports:"+t.module,eq(facts.imports,t.direct_imports));
 ck("target_unaccepted:"+t.module,!authority.has(t.module)&&!earlier.has(t.module));
 const before=reached.size;for(const m of facts.imports)if(!earlier.has(m))visit(m,t.module);earlier.add(t.module);walks.push({position:n+1,module:t.module,imports:facts.imports,new_accepted_dependencies:reached.size-before});
}
const computed=[...reached].map(m=>authority.get(m)).sort((a,b)=>a.ordinal-b.ordinal).map(({ordinal,module,imports,source_sha256,object_sha256})=>({ordinal,module,imports,source_sha256,object_sha256}));
ck("exact339_import_closure",computed.length===339&&eq(computed,pairs));
ck("literal_old337",eq(pairs.slice(0,337),prior));
ck("only_new672673",eq(pairs.slice(337).map(r=>r.ordinal),[672,673]));
ck("provider_same339",eq(selected.map(({ordinal,module,imports,source_sha256,object_sha256})=>({ordinal,module,imports,source_sha256,object_sha256})),pairs));
ck("exact20_204_128_409224",plan.targets.length===20&&bodies===204&&audits===128&&source_bytes===409224);
ck("accepted161_absent",!pairs.some(r=>r.ordinal===161));
let proof_bytes=0;const emitted=new Set();
for(const r of selected){proof_bytes+=r.source.bytes+r.object.bytes;ck("topological:"+r.module,r.imports.filter(x=>x.startsWith("P196.")).every(x=>emitted.has(x)));emitted.add(r.module);}
ck("proof265746537",proof_bytes===265746537);
ck("runtime_and_total",proof_bytes+560416578===826163115);
return{schema:"p196-native643-recursive-scope-derivation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,authority:H.id(i.files["core673.json"]),prior_target_plan:H.id(i.old["target_plan.json"]),totals:{targets:20,bodies,audits,source_bytes,accepted_pairs:computed.length,proof_bytes,runtime_bytes:560416578,total_selected_bytes:proof_bytes+560416578,selected_member_bodies:computed.length*2+1,archive_bytes:1117023216,min_transport_disk_free:1117023216+proof_bytes+560416578+67108864},pairs:computed,walks,execution:false};
})