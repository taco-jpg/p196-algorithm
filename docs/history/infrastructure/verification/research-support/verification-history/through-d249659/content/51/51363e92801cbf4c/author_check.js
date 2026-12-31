function review(I,H){
  const records=[], check=(name,ok)=>records.push({name,pass:!!ok}), same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), norm=s=>s.replace(/\s+/g," ").trim();
  const R=I.raw,D=I.descriptor,S=R.source,F=R.full,A=R.imported,P=JSON.parse(R.plan),RP=JSON.parse(R.rootPlan),BP=JSON.parse(R.basePlan),CP=JSON.parse(R.coupledPlan),T=D.target;
  for(const [k,p]of Object.entries(D.references)){const q=H.pin(R[k]);check("whole three-pin input "+k,q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob===p.git_blob);}
  function pred(s,n){const i=s.indexOf("def "+n),b=s.indexOf(": Prop :=",i)+9,m=s.slice(b).match(/\n\n(?:private theorem|theorem|def) /);if(i<0||!m)throw Error("predicate "+n);return s.slice(b,b+m.index).trim();}
  function head(s,n){const i=s.indexOf("theorem "+n+"\n"),j=s.indexOf(" := by",i);if(i<0||j<0)throw Error("endpoint "+n);return s.slice(i+8+n.length,j).trim();}
  const nn="NeutralSeventhResolvedAt",np="TwoFourteenFourteenSeventeenNineResolvedAt",nr="FiveNineTenFifteenNineNineSeventhAt",N=pred(S,nn),B=pred(S,np),G=pred(S,nr);
  const oldN=pred(R.coupledSource,"OneSevenSevenEightNineCoupledHistoryAt").replace(/\bv\b/g,"12"),oldB=pred(R.baseSource,"TwoFourteenFourteenSeventeenNineSixthEarlierAt");
  const ri=R.rootSource.indexOf("    12≤n ∧ ∃ e c,",R.rootSource.indexOf("theorem previous_five_nine_ten_fifteen_nine_nine_nongrowing_source")),oldG=R.rootSource.slice(ri,R.rootSource.indexOf(" := by",ri)).trim();
  const ne="\n      ∧ (columnSum d n 6≤4 ∨ columnSum d n 6=9)\n      ∧ columnSum e K 6≤14\n      ∧ (K=13 → columnSum e K 6=10 ∨ columnSum e K 6=12 ∨ columnSum e K 6=14)",be="\n    ∧ (c=0 → a=0 → NeutralSeventhResolvedAt (t-1) n e)",ge="\n      ∧ TwoFourteenFourteenSeventeenNineResolvedAt (t-1) n c e";
  for(const [name,old,now,extra]of [["neutral",oldN,N,ne],["baseline",oldB,B,be],["RootExact9",oldG,G,ge]]){check(name+" whole literal body plus exact additions",now===old+extra);check(name+" exact inverse",now.slice(0,-extra.length)===old);}
  check("both baseline alternatives retained",B.includes("((c=0 ∧")&&B.includes("(c=1 ∧")&&B.includes("a≤b ∧"));
  check("imports exact",same([...S.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),T.imports));
  check("two public endpoints only",same([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),T.theorem_endpoints.map(x=>x.split(".").at(-1))));
  check("three predicate definitions only",same([...S.matchAll(/^def (\w+)/gm)].map(x=>x[1]),T.definition_endpoints.map(x=>x.split(".").at(-1))));
  check("one private discharge helper",same([...S.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["resolved_neutral_history"]));
  check("no placeholder/custom axiom/native_decide",!/(^|\W)(sorry|admit|native_decide|axiom|unsafe)(\W|$)/.test(S));
  check("no Low11/diagonal/layer dependency",!/(Earlier000TenFifteenTen|SourceOrder|Diagonal|Low11|rootsInv|growInv|ngInv)/.test(S));
  const ex=[...F.matchAll(/^example ([\s\S]*?) :=/gm)].map(x=>x[1].trim());
  check("full audit2types+3bodies",ex.length===5);
  for(let j=0;j<2;j++){const n=T.theorem_endpoints[j].split(".").at(-1);check("literal full endpoint "+n,norm(head(S,n))===norm(ex[j]));}
  for(const [n,args,b]of [[nn,"t n d",N],[np,"t n c d",B],[nr,"t n d",G]])check("literal expanded audit "+n,F.includes(n+" "+args+" =\n    ("+b+") := rfl"));
  const queries=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
  check("zero source queries",queries(S).length===0);check("full exact2queries",same(queries(F),T.theorem_endpoints));check("imported exact2queries",same(queries(A),T.theorem_endpoints));
  for(const [n,s]of [["full",F],["imported",A]])check(n+" imports only target",same([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[T.module]));
  for(const [k,s]of [["source",S],["audit",F],["imported_audit",A]])check("candidate pin "+k,same(H.pin(s),T[k]));
  check("selected target literal",same(P.targets,[T]));check("four-stage queries0/0/2/2",same(P.stage_query_counts,[0,0,2,2]));
  const helper=S.slice(S.indexOf("private theorem resolved_neutral_history"),S.indexOf("\ntheorem two_fourteen")),pp=S.slice(S.indexOf("theorem two_fourteen"),S.indexOf("\ntheorem actual_five")),ap=S.slice(S.indexOf("theorem actual_five"),S.indexOf("\nend ")),strip=s=>s.replace(/\s+/g,"");
  const hn="lower,upper,wide,clock,e,K,p,a,r,s,z,k,canE,ad,width,roomK,next,maps,one,pbit,abit,rbit,sbit,zbit,kbit,source5,raw,low1,low2,low3,low4,low5,high1,high2,high3,high4,high5,high6,emitted,reverse,cut6,edge,seventh,coupled";
  const pn="cbit,can,head,wide,clock,e,a,b,canE,ad,abit,bbit,next,maps,zero,raw,source5,low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,cut1,cut2,cut3,cut4,cut5,branches",gn="wide,e,c,canE,ad,cbit,next,maps,zero,source6,low1,low2,low3,low4,low5,low6,far1,far2,far3,far4,far5,far6";
  check("S helper destructures every prior field",strip(helper).includes("obtain⟨"+hn+"⟩:=history"));check("S helper returns all old plus3",strip(helper).includes("exact⟨"+hn+",currentBound,sourceBound,centerBound⟩"));
  check("S helper applies exact conditional",helper.includes("coupled rfl zero low6 far6 nextFar6"));
  check("P helper destructures whole SAME R",strip(pp).includes("obtain⟨"+pn+"⟩:=history"));check("P helper retains all fields/alternatives",strip(pp).includes("refine⟨"+pn+",?_⟩"));
  for(const [n,s]of [["only c0/a0 arm","intro c0 a0"],["low6=b=1","low6.trans bOne"],["far6=a=0","high6.trans a0"],["R head from a0","simpa [a0] using prefix6"],["actual R same clock","(t-1) n 12 e (by omega) canE headE"],["actual derived ports","zero currentLow6 currentFar6 nextFar6"]])check(n,pp.includes(s));
  check("fourth condition via exact map and P far6",pp.includes("(carry_congr_upto (nextColumns (columnSum e n) n) (columnSum d n)\n      n maps (n-6) (Nat.sub_le n 6)).trans parentFar6"));
  check("congruence whole existing API",R.foundation.includes("theorem carry_congr_upto (q r : Nat → Nat) (L : Nat)\n    (h : ∀ i, i < L → q i = r i) :\n    ∀ i, i ≤ L → carry q i = carry r i := by"));
  check("Root P witness once",strip(ap).includes("obtain⟨"+gn+"⟩:="));check("Root P full return plus append",strip(ap).includes("exact⟨"+gn+",resolved⟩"));
  check("one RootExact9 call",ap.split("previous_five_nine_ten_fifteen_nine_nine_nongrowing_source").length===2);
  check("one baseline call SAME P",ap.includes("previous_two_fourteen_fourteen_seventeen_nine_sixth\n      (t-1) n c e (by omega) cbit canE source6"));
  check("Root P far6 passed directly",ap.includes("(t-1) n c e earlier far6"));
  check("actual caller no added inputs",norm(head(S,"actual_five_nine_ten_fifteen_nine_nine_seventh_history"))===norm("(t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) : FiveNineTenFifteenNineNineSeventhAt t n d"));
  check("whole153 Root table literal",same(P.providers,RP.providers));
  for(const [label,p]of [["Root",RP],["baseline",BP],["coupled",CP]]){
    for(const [m,row]of Object.entries(p.providers))check(label+" qualified whole row "+m,same(P.providers[m],row));
    for(const [m,row]of Object.entries(p.pending_providers||{}))check(label+" inherited pending whole row "+m,same(P.pending_providers[m],row));
    for(const [m,g]of Object.entries(p.graph))check(label+" inherited graph "+m,same(P.graph[m],g));
    const old=p.targets[0],selected=P.pending_providers[old.module];check(label+" old target remains pending",selected.status==="SOURCE_ONLY_UNCOMPILED"&&selected.object===null);
    for(const k of Object.keys(old))check(label+" old target field "+k,same(selected[k],old[k]));
  }
  const all=new Set([...Object.keys(P.providers),...Object.keys(P.pending_providers),T.module]);
  check("exact165 node partition",all.size===165&&Object.keys(P.graph).length===165&&Object.keys(P.graph).every(m=>all.has(m)));
  check("all11pending null objects",Object.keys(P.pending_providers).length===11&&Object.values(P.pending_providers).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
  check("exact03ece NG selection",P.pending_providers["P196.Direct196Overflow.BFiveNineTenFifteenNineNongrowing"].source.git_blob==="03ece2084b055552628abd7775e3a709c951b8da");
  check("new graph imports exact",same(P.graph[T.module],T.imports));
  const seen=new Set(),active=new Set(),order=[];let ok=true;
  function walk(m){if(seen.has(m))return;if(active.has(m)||!P.graph[m]){ok=false;return;}active.add(m);for(const q of P.graph[m])if(q.startsWith("P196."))walk(q);active.delete(m);seen.add(m);order.push(m);}for(const m of Object.keys(P.graph))walk(m);
  check("no cycle/dangling edge",ok);check("topological order exact",same(order,P.topological_order));
  const edges=Object.values(P.graph).reduce((n,d)=>n+d.filter(q=>q.startsWith("P196.")).length,0);check("whole165/251",P.node_count===165&&edges===251&&P.project_import_edges===251);
  const reach=new Set();function visit(m){if(reach.has(m))return;reach.add(m);for(const d of P.graph[m])if(d.startsWith("P196."))visit(d);}visit(T.module);
  const re=[...reach].reduce((n,m)=>n+P.graph[m].filter(q=>q.startsWith("P196.")).length,0);check("reachable164/250",reach.size===164&&re===250&&P.reachable_node_count===164);
  check("reachable152qualified",Object.keys(P.providers).filter(m=>reach.has(m)).length===152);check("only FinalFReuse unreachable",same(Object.keys(P.providers).filter(m=>!reach.has(m)),["P196.Actual196FiveFamilyFinalFReuse"]));
  check("minimal closure exact",same(P.minimal_target_closures[T.module],order.filter(m=>reach.has(m))));
  check("native/provider/object actions zero",P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
  check("source-only status",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
  const failures=records.filter(x=>!x.pass);return {schema:"p196-root59101599-seventh-author-checks-v1",status:failures.length?"FAIL_SOURCE_METADATA_CHECKS":"PASS_SOURCE_METADATA_CHECKS_NATIVE_PENDING",checks:records.length,passed:records.length-failures.length,failed:failures.length,failures,records,native_actions:0,provider_replays:0,old_scalar_or_layer_execution:0,lean_typecheck:"NOT_RUN_HOST_OFFLINE"};
}
