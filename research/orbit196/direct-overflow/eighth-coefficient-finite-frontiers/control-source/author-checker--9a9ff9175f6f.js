function review(I,H){
 const out=[];const ck=(name,pass)=>out.push({name,pass:!!pass});const p=I.plan,t=p.targets[0];
 for(const[role,raw,pin]of[["source",I.source,t.source],["full",I.full,t.audit],["imported",I.imported,t.imported_audit]])ck(role+" exact identity",JSON.stringify(H.pin(raw))===JSON.stringify(pin));
 ck("two public theorems",(I.source.match(/^theorem /gm)||[]).length===2);
 ck("eight private theorems",(I.source.match(/^private theorem /gm)||[]).length===8);
 ck("three private definitions",(I.source.match(/^private def /gm)||[]).length===3);
 ck("two finite kernel declarations",(I.source.match(/decide \+kernel/g)||[]).length===2);
 ck("no proof escapes",!(/\b(sorry|admit|axiom|native_decide)\b/).test(I.source));
 for(const c of t.contracts){const short=c.name.split(".").pop();ck("source type "+short,I.source.includes("theorem "+short+"\n    "+c.header+" := by"));ck("full application "+short,I.full.includes("example "+c.header+" :=\n  "+c.name+" "+c.arguments));ck("unconditional actual caller "+short,c.arguments==="t n d can head"&&!c.header.includes("room :")&&!c.header.includes("clock :"));ck("index7 lower bound "+short,c.header.endsWith("9≤columnSum d n 7"));}
 ck("false42 true47 private heads",I.source.includes("if which then [10,15,1,16,16,16,11] else [10,15,1,16,7,16,2]")&&I.source.includes("if which then [5,7,10,17,17,17,15] else [5,7,10,17,13,7,11]"));
 ck("G42 caller false",I.source.includes("exact actual_eighth_lower false t n d can head"));
 ck("G47 caller true",I.source.includes("exact actual_eighth_lower true t n d can head"));
 ck("both complete raw inverses",I.source.includes("fastPrefixPredecessors [10,15,1,16,7,16,2] =\n      [[5,7,10,17,13,7,11]] ∧\n    fastPrefixPredecessors [10,15,1,16,16,16,11] =\n      [[5,7,10,17,17,17,15]]"));
 ck("exact G42 ports checked",I.source.includes("decide (w.getD 0 0=14 ∧ (w.getD 6 0=8 ∨ w.getD 6 0=17))) = true"));
 ck("exact G47 ports checked",I.source.includes("decide (w.getD 0 0=14 ∧ (w.getD 6 0=6 ∨ w.getD 6 0=15))) = true"));
 ck("original filter unchanged",I.source.includes("(Agent124.CodeCert.lookupC Agent124.FwdW3.fset\n      (SevenColumn.Certificate.wordCode (v.take 3))).isSome"));
 for(const pair of I.slice.pairs){const is42=pair.gIndex===42,allowed=is42?[8,17]:[6,15];ck("saved raw G"+pair.gIndex,JSON.stringify(pair.g.all)==="["+JSON.stringify(pair.h.word)+"]");ck("complete saved H"+pair.hIndex,pair.h.all.length===(is42?41:27)&&pair.h.edges.length===(is42?40:26)&&pair.h.blocked.length===1);ck("all saved ports "+pair.gIndex,pair.h.edges.every(w=>w[0]===14&&allowed.includes(w[6])));ck("complete all/filtered/blocked "+pair.gIndex,pair.h.all.every(w=>[...pair.h.edges,...pair.h.blocked].some(v=>JSON.stringify(v)===JSON.stringify(w))));}
 ck("old previous helper literal",I.helper===I.oldHelper.replaceAll("reuseG46Original[","reuseG42G47Original["));
 const req=[
 ["both room>=13","(head : wordPrefix q 7=sourceHead which) : 13≤n"],
 ["n3through12 only","n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12"],
 ["head4 exact alternatives","have h4Cases : q 4=7 ∨ q 4=16"],
 ["head6 exact alternatives","have h6Cases : q 6=2 ∨ q 6=11"],
 ["numeric clock19","have clock : 19≤t := by omega"],
 ["first SAME actual predecessor","previous_filtered t n d (by omega) (by omega) can"],
 ["second SAME actual predecessor","previous_filtered (t-1) A a (by omega) (by omega) canA"],
 ["H nongrowing","outer_small_no_overflow (columnSum a A) A adA (by omega)"],
 ["H width","have exactA : A=n"],
 ["J growing","OverflowNormalizationNine.outer_large_overflow\n    (columnSum b B) B adB (by omega)"],
 ["J width","have exactB : B+1=A"],
 ["same J emission7","(columnSum b B) B 7 adB (by decide) (by omega) oneB"],
 ["mapped H output","rw [mapB 7 (by omega),show (7:Nat)-1=6 by decide] at emittedB"],
 ["physical J far bit","have farBitB := carry_bounded (columnSum b B) B adB.2.2.1 (B-7)"],
 ["explicit far bit alternatives","have farCasesB : carry (columnSum b B) (B-7)=0 ∨"],
 ["common H lower5","have lowerA : 5≤columnSum a A 7"],
 ["exact SAME cut","have cuts : carry (columnSum a A) 7=1 ∧\n      carry (columnSum a A) (A-7)=0"],
 ["false H low6zero","have low6A : carry (columnSum a A) 6=0"],
 ["true H low6one","have low6A : carry (columnSum a A) 6=1"],
 ["reflected7 from emission6","rw [a6,low6A,g6] at emitted6"],
 ["same physical reflected7","rw [cuts.2,show A-1-7=A-8 by omega] at reverse7"],
 ["same physical emission7","rw [mapA 7 (by omega),cuts.1,show A-1-7=A-8 by omega] at emitted7"],
 ["essential scalar reverse","(reverse : (h+b)/10=0)"],
 ["exact scalar emission","(emitted : g=(h+1)%10+(h+b)%10) : 9≤g"],
 ["finite scalar coefficient cases","h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9"],
 ["actual scalar bound attachment","(columnSum d n 7) lowerA bit8A reverse7.symm emitted7"]];
 for(const[name,text]of req)ck(name,I.source.includes(text));
 for(const[n,row]of Object.entries(I.parent.providers))ck("literal qualified "+n,JSON.stringify(row)===JSON.stringify(p.providers[n]));
 ck("85 qualified no pending",p.provider_count===85&&Object.keys(p.providers).length===85&&p.pending_provider_count===0&&Object.keys(p.pending_providers).length===0);
 const seen=new Set(p.standard_roots);let edges=0;for(const n of p.topological_order){ck("topological "+n,p.graph[n].every(x=>seen.has(x)));edges+=p.graph[n].filter(x=>x.startsWith("P196.")).length;seen.add(n);}
 const reached=new Set();function walk(n){if(!p.graph[n]||reached.has(n))return;reached.add(n);p.graph[n].forEach(walk);}walk(t.module);
 ck("86reachable149edges",p.node_count===86&&p.topological_order.length===86&&reached.size===86&&edges===149&&p.project_import_edges===149);
 ck("imports exact",JSON.stringify([...I.source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(t.imports));
 ck("events2/0/4/2",(I.source.match(/^#print axioms /gm)||[]).length===2&&(I.full.match(/^#print axioms /gm)||[]).length===2&&(I.imported.match(/^#(?:check|print axioms) /gm)||[]).length===4&&JSON.stringify(p.ordered_native_events)==="[2,0,4,2]");
 ck("source only",p.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
 return{schema:"P196_G42_G47_EIGHTH_LOWER_AUTHOR_RESULT_V1",status:out.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL",checks:out.length,failed:out.filter(x=>!x.pass),comparisons:out,native_calls:0,inverse_calls:0,pruning_calls:0,original_table_evaluations:0,scalar_enumerations:0};
}