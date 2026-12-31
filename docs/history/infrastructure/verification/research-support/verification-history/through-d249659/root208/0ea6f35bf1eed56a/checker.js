return function peer(I,get,H){
const checks=[],put=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),flat=s=>s.replace(/\s+/g,"");
for(const[n,v]of Object.entries(I.files))put("pin:"+n,same(H.pin(v.body),v.pin));
const old=JSON.parse(I.parentPlan.body),p=JSON.parse(I.files.plan.body),C=JSON.parse(I.files.contracts.body).contracts,rawV=JSON.parse(I.files.inverse.body),V={parent_name_map:[[rawV.old_parent,rawV.new_parent],[rawV.old_outer,rawV.new_outer]],appended_parent_suffix:rawV.appended_inside_same_older_existential},s=I.files.source.body,f=I.files.full.body,m=I.files.imported.body,t=p.targets[0];
for(const[k,v]of Object.entries(old.providers))put("original:"+k,same(v,p.providers[k]));
for(const[k,v]of Object.entries(old.pending_providers))put("pending:"+k,same(v,p.pending_providers[k]));
put("previous_target",same(old.targets[0],p.pending_providers[old.targets[0].module]));
put("153originals",Object.keys(p.providers).length===153);put("25pending",Object.keys(p.pending_providers).length===25);
for(const[n,k]of[["source","source"],["full","audit"],["imported","imported_audit"]])put("target:"+n,same(t[k],I.files[n].pin));
const rows=[...Object.values(p.providers),...Object.values(p.pending_providers),...p.targets],graph=Object.fromEntries(rows.map(r=>[r.module,r.imports])),seen=new Set();function walk(x){if(seen.has(x)||x==="Lean"||x==="Std")return;if(!graph[x])throw Error(x);seen.add(x);graph[x].forEach(walk);}walk(t.module);
put("literal_graph",same(graph,p.graph));put("179reachable",seen.size===179);put("279edges",rows.reduce((a,r)=>a+r.imports.filter(x=>x.startsWith("P196.")).length,0)===279);
const pos=new Map(p.topological_order.map((x,i)=>[x,i]));put("topology",pos.size===179&&rows.every(r=>r.imports.every(x=>!pos.has(x)||pos.get(x)<pos.get(r.module))));
for(const c of C){const n=c.name.split(".").pop(),d=get(s,n),cut=d.indexOf(":="),h=d.slice(d.indexOf(n)+n.length,cut).trim();put("header:"+n,flat(h)===flat(c.header));put("full:"+n,c.kind==="definition" ? flat(f).includes(flat(c.header.slice(0,c.header.lastIndexOf(":"))))&&flat(f).includes(flat(c.name+" "+c.arguments+" =")) : flat(f).includes(flat(c.header)));if(c.kind==="definition"){put("body:"+n,flat(d.slice(cut+2))===flat(c.body));put("fullbody:"+n,flat(f).includes(flat(c.body)));}put("query:"+n,m.includes("#print axioms "+c.name));}
for(const n of["source","full","imported"])put("prints:"+n,(I.files[n].body.match(/^#print axioms /gm)||[]).length===5);
for(let i=0;i<2;i++){let d=get(s,V.parent_name_map[i][1]);if(i===0){put("suffix_once",d.split(V.appended_parent_suffix).length===2);d=d.replace(V.appended_parent_suffix,"");}for(const[a,b]of V.parent_name_map)d=d.split(b).join(a);put("inverse:"+i,flat(d)===flat(get(I.parentSource.body,V.parent_name_map[i][0])));}
put("same_outer_fields",s.includes("refine_parent (t-1) n c e d earlier ad maps zero low6 far6"));
put("first_cell",s.includes("ad zero rNine rLow6 rFar6"));put("second_cell",s.includes("parentAd parentZero pNine"));
put("no_current_port_claim",!V.appended_parent_suffix.includes("carry (columnSum currentDigits"));
put("explicit_reflected_input",s.includes("(parentFar6 : carry (columnSum d n) (n-6)=0)"));
put("original_reverse",I.foundation.body.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
put("original_emission",I.foundation.body.includes("(q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10"));
put("no_escapes",!/\b(sorry|admit|native_decide)\b/.test(s)&&!/^axiom /m.test(s));
return{schema:"p196-root-cone-seventh-peer-v1",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,native_invocations:0,inverse_enumerations:0};
};