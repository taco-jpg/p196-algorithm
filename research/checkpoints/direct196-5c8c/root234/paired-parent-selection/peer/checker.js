function review(I,H){
 const rows=[],ck=(name,p)=>rows.push({name,pass:!!p}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const p=I.plan,t=p.targets[0],th=t.contracts[1],def=t.contracts[0],s=I.source;
 for(const[k,v]of Object.entries(I.files))ck("whole identity "+k,same(H.pin(v.body),v.pin));
 ck("one theorem and definition",(s.match(/^theorem /gm)||[]).length===1&&(s.match(/^def /gm)||[]).length===1);
 ck("whole public type",s.includes("theorem actual_c1a1_paired_parent_selection\n    "+th.header+" := by"));
 ck("full typed application",I.full.includes("example "+th.header+" :=\n  "+th.name+" "+th.arguments));
 ck("whole definition rfl",I.full.includes("example : FourPairedParentHeads =\n  "+def.body+" := rfl"));
 const old=I.actual.targets[0].contracts[0].header,from=old.indexOf("    14≤n ∧ 21≤t ∧"),tail=old.slice(from),pos=tail.indexOf("      Canonical");
 ck("entire old history literal",th.header.includes(tail.slice(0,pos)+tail.slice(pos).replace(/^      /,"      (")+") ∧"));
 const five=JSON.parse(I.finite.targets[0].contracts.find(c=>c.name.endsWith("FiveParentHeads")).body);
 ck("exact five minus G46",same(JSON.parse(def.body),five.filter((_,i)=>i!==3))&&same(five[3],[10,15,1,16,16,16,2]));
 ck("all G6 values",same(five.map(w=>w[6]),[11,2,11,2,11]));
 ck("sole actual history application",(s.match(/actual_c1a1_five_parents/g)||[]).length===1&&!s.includes("previous_columns"));
 ck("SAME canonical paired rows",s.includes("growing_paired_nine_advance A 7\n    (columnSum a A) (columnSum d n) p current"));
 for(const x of["adR","adP","zeroR","zeroP","mapA","mapR","mapP","cut"])ck("only verified width rewrite "+x,s.includes("by simpa only [widthA] using "+x));
 ck("five coefficient projections",(s.match(/congrArg \(fun w : List Nat => w.getD 6 0\)/g)||[]).length===5);
 ck("SAME G46 bound",s.includes("actual_g46_eighth_bound\n        (t-1) A a canA h46"));
 ck("SAME G42 bound",s.includes("actual_g42_eighth_lower\n          (t-1) A a canA h42"));
 ck("SAME G47 bound",s.includes("actual_g47_eighth_lower\n          (t-1) A a canA h47"));
 ck("entire original witness returned",s.includes("⟨room,clock,a,A,b,B,c,C,e,E,f,F,\n    ⟨canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF,\n      mapA,mapB,mapC,mapE,mapF,live,oneA,widthA⟩"));
 ck("caller no new clock or width",th.arguments==="t n d p current can head adP zeroR zeroP mapR mapP cut nine");
 ck("R8 P7 P8 cut9",th.header.includes("columnSum d n 8=9 ∧ p 7=9 ∧ p 8=9 ∧\n      OneZeroCut n 9 (columnSum d n) p"));
 ck("G7 G8 alternatives",th.header.includes("(columnSum a A 7=7 ∨ columnSum a A 7=16) ∧\n      (columnSum a A 8=2 ∨ columnSum a A 8=11)"));
 ck("no R9 or final exclusion",!th.header.includes("columnSum d n 9=9")&&!th.header.endsWith("False"));
 ck("no weaker independent consumer",!s.includes("COneAOneActualPairedNine")&&!s.includes("58f768"));
 ck("no inverse or orbit evaluation",!s.includes("fastPrefixPredecessors")&&!s.includes("lookupC")&&!s.includes("#eval"));
 ck("no proof escape",!(/\b(sorry|admit|axiom|native_decide)\b/).test(s));
 for(const n of["one_zero_cut_advance","growing_paired_nine_advance"]){const head=x=>{const a=x.indexOf("theorem "+n);return x.slice(a,x.indexOf(" := by",a));};ck("repaired public API unchanged "+n,head(I.oldPaired)===head(I.repairedPaired));}
 for(const[n,r]of Object.entries(I.qualified.providers))ck("literal qualified "+n,same(p.providers[n],r));
 ck("85 exact qualified rows",Object.keys(p.providers).length===85);
 for(const[n,sha]of Object.entries(I.pending))ck("exact pending "+n,p.pending_providers[n]?.source.git_blob===sha&&p.pending_providers[n]?.status==="SOURCE_ONLY_UNCOMPILED");
 ck("exact five pending",Object.keys(p.pending_providers).length===5&&p.pending_provider_count===5);
 const all={...p.providers,...p.pending_providers,[t.module]:t};let imports=true;
 for(const[n,r]of Object.entries(all))if(!same(p.graph[n].filter(x=>x.startsWith("P196.")),r.imports.filter(x=>x.startsWith("P196."))))imports=false;
 ck("all graph imports literal",imports);
 const seen=new Set(p.standard_roots);let topo=true,edges=0;
 for(const n of p.topological_order){if(!p.graph[n].every(x=>seen.has(x)))topo=false;seen.add(n);edges+=p.graph[n].filter(x=>x.startsWith("P196.")).length;}
 const reached=new Set();function walk(n){if(!p.graph[n]||reached.has(n))return;reached.add(n);p.graph[n].forEach(walk);}walk(t.module);
 ck("91 reachable162 edges",topo&&p.topological_order.length===91&&reached.size===91&&p.node_count===91&&edges===162&&p.project_import_edges===162);
 ck("target literal imports",same([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),t.imports));
 ck("definition audit counts",t.predicate_bodies===1&&t.full_theorem_count===1&&t.full_literal_declarations===2);
 ck("2/0/4/2 queries",(s.match(/^#print axioms /gm)||[]).length===2&&(I.full.match(/^#print axioms /gm)||[]).length===2&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===4&&same(p.ordered_native_events,[2,0,4,2]));
 ck("source-only status",p.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
 return{schema:"P196_PAIRED_PARENT_SELECTOR_DISTINCT_REVIEW_V1",status:rows.every(x=>x.pass)?"CLOSED_SOURCE_API_ONLY":"FINDING",checks:rows.length,failed:rows.filter(x=>!x.pass),comparisons:rows,native_calls:0,inverse_calls:0,provider_replays:0};
}