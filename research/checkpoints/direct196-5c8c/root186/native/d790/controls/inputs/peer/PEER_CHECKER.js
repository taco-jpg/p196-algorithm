return function check(I,E,B,H){
 const rows=[];const check=(name,ok,detail)=>rows.push({name,passed:!!ok,...(detail===undefined?{}:{detail})});
 const canon=x=>JSON.stringify(x);const norm=s=>s.replace(/\s+/g," ").trim();
 for(const k of ["cut","cut_full","cut_imported"]){const a=I[k],p=H.pin(a.body);check(k+" whole pin",canon(p)===canon(a.pin));}
 const p=I.plans.cut.data||JSON.parse(I.plans.cut.body), s=I.cut.body,f=I.cut_full.body,a=I.cut_imported.body;
 const old=JSON.parse(B);check("selected source",I.cut.pin.git_blob===E.selected.source);check("selected full",I.cut_full.pin.git_blob===E.selected.full);check("selected imported",I.cut_imported.pin.git_blob===E.selected.imported);
 check("selected plan",H.pin(I.plans.cut.body).git_blob===E.selected.plan);
 check("exact provider names",canon(Object.keys(p.providers).sort())===canon(Object.keys(old.providers).sort()));
 for(const k of Object.keys(old.providers))check("literal provider "+k,canon(p.providers[k])===canon(old.providers[k]));
 check("124 accepted providers",Object.keys(p.providers).length===124&&p.accepted_provider_count===124);
 check("zero pending suppliers",Object.keys(p.pending_providers).length===0&&p.pending_provider_count===0);
 check("one target",p.targets.length===1&&p.target_count===1&&p.targets[0].module===E.module);
 check("target no object",p.targets[0].object===null&&p.targets[0].status==="SOURCE_ONLY_UNCOMPILED");
 check("source target identity",p.targets[0].source.git_blob===E.selected.source);
 check("no target diagnostic import",canon([...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]))===canon(["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]));
 check("public names",canon([...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]))===canon(E.public_names));
 check("two complete examples",(f.match(/^example\b/gm)||[]).length===2);
 for(let i=0;i<E.public_names.length;i++){const n=E.public_names[i],start=s.indexOf("theorem "+n),end=s.indexOf(":= by",start);const header=s.slice(start+"theorem ".length+n.length,end);const ex=[...f.matchAll(/^example([\s\S]*?):=/gm)][i];check(n+" exact full type",ex&&norm(ex[1])===norm(header));check(n+" imported endpoint",a.includes("#print axioms Direct196Overflow.BFiveNineTenFifteenFourSixth."+n));}
 check("axiom query counts",[s,f,a].map(x=>(x.match(/^#print axioms/gm)||[]).length).join(",")==="0,2,2");
 check("no sorry admit native_decide axiom",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe\s+axiom)\s/m.test(s+"\n"+f+"\n"+a));
 const graph=p.graph,nodes=Object.keys(graph),pos=Object.fromEntries(p.topological_order.map((n,i)=>[n,i]));let edgeCount=0;
 for(const n of nodes){for(const dep of graph[n]){if(dep.startsWith("P196.")){edgeCount++;check("edge "+n+" -> "+dep,dep in graph&&pos[dep]<pos[n]);}}}
 check("graph node count",nodes.length===125&&p.node_count===125);
 check("graph project edge count",edgeCount===193&&p.project_import_edges===193);
 const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const d of graph[n]||[])if(d.startsWith("P196."))visit(d);}visit(E.module);
 check("all providers actually reachable",seen.size===125&&nodes.every(n=>seen.has(n)));
 for(const [k,r] of Object.entries(I.references)){if(k==="Neutral")continue;const pin=H.pin(r.body);check("API body pin "+k,canon(pin)===canon(r.pin));check("API belongs exact old124 "+k,Object.values(old.providers).some(v=>JSON.stringify(v).includes(pin.git_blob)));}
 check("actual canonical source premises",s.includes("(can : Canonical (orbit 196 t) d n)")&&s.includes("ZeroGapASecondActual.previous_columns t n d clock can"));
 check("clock derived at own row",s.includes("actual_width_four_positive t n d room can")&&!/theorem actual_[\s\S]{0,200}\(.*0\s*<\s*t/.test(s));
 check("all-column map retained",s.includes("(∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i)"));
 check("two NG9 branches kept",s.includes("reuse591015Ten[ng_zero_one_nine]")&&s.includes("rcases choices with ⟨q1,low2⟩ | ⟨q1,low2⟩"));
 check("NG inverse quotient supplier",s.includes("reuse591015Ten[ng_old_inverse]")&&s.includes("reuse591015Ten[ng_cell]"));
 check("G minus-one existing supplier",s.includes("reuse591015Last[growing_actual_minus_one_balance]"));
 check("final G head-one and interior balances",s.includes("actual_head_one_growing_predecessor")&&(s.match(/growing_actual_interior_balance/g)||[]).length>=10);
 return {schema:"p196-root972-terminal-cut-distinct-peer-result-v1",status:rows.every(x=>x.passed)?"STATIC_SOURCE_API_REVIEW_PASS":"FINDINGS",passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,rows,native_entries:0,lean_parser_runs:0,provider_replays:0,scope:E.review_scope};
}