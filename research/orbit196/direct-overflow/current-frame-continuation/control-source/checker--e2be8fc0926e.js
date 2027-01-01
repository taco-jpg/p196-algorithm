function review(I,H){
 const out=[];const ck=(name,pass)=>out.push({name,pass:!!pass}),p=I.plan,t=p.targets[0];
 for(const[role,raw,pin]of[["source",I.source,t.source],["full",I.full,t.audit],["imported",I.imported,t.imported_audit]])ck(role+" identity",JSON.stringify(H.pin(raw))===JSON.stringify(pin));
 ck("one public theorem",(I.source.match(/^theorem /gm)||[]).length===1);ck("two public definitions",(I.source.match(/^def /gm)||[]).length===2);ck("one private kernel check",(I.source.match(/decide \+kernel/g)||[]).length===1);
 ck("no proof escapes",!(/\b(sorry|admit|axiom|native_decide)\b/).test(I.source));
 const heads=t.contracts.find(c=>c.name.endsWith(".EightParentHeads")),filter=t.contracts.find(c=>c.name.endsWith(".filteredPredecessors")),th=t.contracts.find(c=>c.kind==="theorem");
 ck("exact eight head literal",JSON.stringify(JSON.parse(heads.body))===JSON.stringify(I.slice.live_heads)&&I.slice.live_heads.length===8);
 ck("accepted D kept in finite eight",I.slice.live_heads.some(w=>JSON.stringify(w)==="[9,16,12,4,12,4,16]"));
 ck("source head body exact",I.source.includes("def EightParentHeads : List (List Nat) :=\n  "+heads.body));
 ck("full head equality",I.full.includes(heads.name+" = "+heads.body+" := rfl"));
 ck("source filter body exact",I.source.includes("def filteredPredecessors "+filter.header+" :=\n  "+filter.body));
 ck("full filter equality",I.full.includes(filter.name+" w = "+filter.body+" := rfl"));
 ck("public theorem full source",I.source.includes("theorem eight_of_four_back\n    "+th.header+" := by"));
 ck("full typed theorem application",I.full.includes("example "+th.header+" :=\n  "+th.name+" "+th.arguments));
 ck("exact raw G17 root",I.source.includes("(filteredPredecessors [10,6,10,7,7,7,11]).all"));
 ck("eight short circuit",I.source.includes("if g ∈ EightParentHeads then true else"));
 ck("four further edges",I.source.includes("(filteredPredecessors g).all (fun a =>\n          (filteredPredecessors a).all (fun b =>\n            (filteredPredecessors b).all (fun c =>\n              (filteredPredecessors c).all (fun _ => false)))))"));
 ck("SAME first predecessor returned",th.header.includes("g ∈ EightParentHeads"));
 function proof(s,name){const a=s.indexOf("theorem "+name),b=s.indexOf("\n#print axioms",a);return s.slice(a,b);}
 const oldProof=proof(I.parentSource,"five_of_four_back").replaceAll("five_of_four_back","eight_of_four_back").replaceAll("FiveParentHeads","EightParentHeads").replaceAll("[1,7,7,8,14,14,9]","[10,6,10,7,7,7,11]");
 ck("public reasoning literal template",proof(I.source,"eight_of_four_back")===oldProof);
 ck("complete root33/32",I.slice.root_raw.all.length===33&&I.slice.root_raw.edges.length===32&&I.slice.root_raw.blocked.length===1);
 ck("sole original blocked root",JSON.stringify(I.slice.root_raw.blocked)==="[[5,3,5,3,13,13,5]]");
 ck("24 roots94rowsmaxrank3",I.slice.dead_scope.roots===24&&I.slice.records.length===94&&I.slice.dead_scope.max_root_rank===3&&I.slice.dead_scope.further_edges_after_H===4);
 const key=w=>JSON.stringify(w),records=new Map(I.slice.records.map(r=>[key(r.raw.word),r]));
 const live=new Set(I.slice.live_heads.map(key));
 ck("all32 alternatives accounted",I.slice.root_raw.edges.every(w=>live.has(key(w))||records.has(key(w))));
 ck("root dead ranks<=3",I.slice.root_raw.edges.filter(w=>!live.has(key(w))).every(w=>records.get(key(w)).rank<=3));
 for(const r of I.slice.records)ck("closed lower-rank original row "+r.index,r.raw.edges.every(w=>records.has(key(w))&&records.get(key(w)).rank<r.rank));
 ck("raw filtered/blocked completeness",I.slice.records.every(r=>r.raw.all.every(w=>[...r.raw.edges,...r.raw.blocked].some(v=>key(v)===key(w)))));
 for(const[n,row]of Object.entries(I.parent.providers))ck("literal original provider "+n,JSON.stringify(row)===JSON.stringify(p.providers[n]));
 ck("16original no pending",p.provider_count===16&&Object.keys(p.providers).length===16&&p.pending_provider_count===0&&Object.keys(p.pending_providers).length===0);
 const seen=new Set(p.standard_roots);let edges=0;for(const n of p.topological_order){ck("topological "+n,p.graph[n].every(x=>seen.has(x)));edges+=p.graph[n].filter(x=>x.startsWith("P196.")).length;seen.add(n);}
 ck("17nodes23edges",p.node_count===17&&p.topological_order.length===17&&p.project_import_edges===23&&edges===23);
 ck("imports exact",JSON.stringify([...I.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(t.imports));
 ck("3/0/6/3 queries",(I.source.match(/^#print axioms /gm)||[]).length===3&&(I.full.match(/^#print axioms /gm)||[]).length===3&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===6&&JSON.stringify(p.ordered_native_events)==="[3,0,6,3]");
 ck("source only no object",p.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
 return{schema:"P196_G17_PARENT_FINITE_AUTHOR_RESULT_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,native_calls:0,inverse_calls:0,pruning_calls:0,original_table_evaluations:0};
}