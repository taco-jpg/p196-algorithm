function compareForward(I,H){
const checks=[],N=s=>s.replace(/\s+/g," ").trim(),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pins=(a,b)=>a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes,add=(id,p)=>checks.push({id,pass:!!p});
const C=JSON.parse(I.contracts),P=JSON.parse(I.plan),O=JSON.parse(I.parentPlan),T=P.targets[0],s=I.source.replace(/\/-[\s\S]*?-\//g,""),ms=[...s.matchAll(/^(def|theorem) (\w+)\b/gm)],D={};
for(let i=0;i<ms.length;i++){const m=ms[i],v=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length).split(/\n(?:#|end )/)[0].trim(),j=m[1]==="theorem"?v.indexOf(" := by"):v.indexOf(":=");if(j<0)throw Error("proof boundary");D[m[2]]={header:v.slice(m[0].length,j).trim(),body:v.slice(j+(m[1]==="theorem"?4:2)).trim()};}
add("three-publics",ms.length===3&&ms.filter(x=>x[1]==="theorem").length===2&&C.contracts.length===3);
for(const [k,p]of [["source",T.source],["full",T.audit],["imported",T.imported_audit]])add(k+"-pin",pins(H.pin(I[k]),p));
for(const c of C.contracts){const d=D[c.name.split(".").at(-1)];add("header:"+c.name,N(d.header)===N(c.header));if(c.kind==="definition"){add("body:"+c.name,N(d.body)===N(c.body));add("audit-body",N(I.full).includes(N("example (n : Nat) (q : Nat → Nat) : "+c.name+" n q = ("+c.body+") := rfl")));}else add("audit-type:"+c.name,N(I.full).includes(N("example "+c.header+" := "+c.name+" "+c.arguments)));}
const q=(text,short)=>[...text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>short?C.module.slice(5)+"."+x[1]:x[1]);
add("source-query-order",same(q(I.source,true),C.query_names));add("full-query-order",same(q(I.full,false),C.query_names));add("import-query-order",same(q(I.imported,false),C.query_names));add("import-check-order",same([...I.imported.matchAll(/^#check (\S+)$/gm)].map(x=>x[1]),C.query_names));
add("complete-target-contracts",same(T.contracts,C.contracts));add("query-contract",same(T.source_stage_query_contract,[3,0,3,3])&&same(C.source_stage_query_contract,[3,0,3,3]));
add("original-only-import",same(T.imports,["P196.Agent104P620Witness.ActualPrefix"])&&same([...I.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),T.imports));
add("no-placeholder-or-inverse",!/\b(?:sorry|admit|axiom|unsafe|native_decide|decide|fastPrefixPredecessors)\b/.test(s));
add("uncompiled",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null&&P.native_actions===0);
const g=D.current_forward_collar,a=D.actual_current_forward_collar,d=D.CurrentForwardCollarAt;
add("complete-actual-let-header",a.header.includes("let q := columnSum d n")&&a.header.includes("let e := output q")&&a.header.includes("let beta := carry q (n-6)")&&a.header.endsWith("[11,9,1,11+beta,9*(1-beta),9*(1-beta),9*(1-beta)])"));
add("six-original-caller-inputs",N(a.header).startsWith("(t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) :"));
add("beta-is-actual",g.body.includes("let beta := carry q (n-6)")&&!g.header.includes("beta"));
add("beta-unfixed",!d.body.includes("carry q (n-6)=0")&&!d.body.includes("carry q (n-7)=0"));
add("seventh-conditional",d.body.includes("(q 6=9 →")&&d.body.includes("carry q 7=1 ∧ carry q (n-7)=carry q (n-6)"));
add("original-forward-API-used",(g.body.match(/actual_forwardPrefix /g)||[]).length===1&&g.body.includes("actual_forwardPrefix q n 6 ad room"));
add("actual-next-canonical-used",a.body.includes("canonical_next_no_overflow (orbit 196 t) d n can zero"));
add("original-seven-recurrences",(g.body.match(/folded_carry_transition /g)||[]).length===7);
add("one-new-seventh-emission",(g.body.match(/folded_emission_no_overflow /g)||[]).length===1);
add("low6-actual-head",g.body.includes("simp [carry,q0,q1,q2,q3,q4,q5]"));
add("width7-derived",g.body.includes("show n-1-0=5 by omega")&&!g.header.includes("7≤n"));
add("both-beta-values",(g.body.match(/show beta=0 ∨ beta=1/g)||[]).length===2);
add("actual-clock",a.header.includes("Canonical (orbit 196 (t+1)) e n")&&a.body.includes("change Canonical (step (orbit 196 t)) (output (columnSum d n)) n"));
add("same-forward-map",a.header.includes("(∀ i,i<n → nextColumns q n i=columnSum e n i)"));
add("same-seventh-prefix",a.body.includes("xs ++ [nextColumns q n 6]")&&a.body.includes("rw [(seven nine).2.2] at appended"));
add("no-predecessor-replacement",!a.body.includes("previous_")&&!a.body.includes("∃"));
for(const[n,r]of Object.entries(P.providers))add("literal-provider:"+n,same(r,O.providers[n]));
add("original-prefix-pin",pins(H.pin(I.actualPrefix),P.providers["P196.Agent104P620Witness.ActualPrefix"].source));
add("original-foundation-pin",pins(H.pin(I.foundation),P.providers["P196.Foundations.LychrelDigitSums"].source));
add("original-forward-signature",I.actualPrefix.includes("theorem actual_forwardPrefix (q : Nat → Nat) (L k : Nat)")&&I.actualPrefix.includes("forwardPrefix (wordPrefix q k) (DecimalDigits.carry q (L - k)) ="));
add("original-canonical-signature",I.foundation.includes("Canonical (Lychrel196.step n) (output (columnSum d L)) L"));
const nodes=Object.keys(P.graph),records={...P.providers,[T.module]:T},edges=Object.entries(P.graph).flatMap(([n,ds])=>ds.filter(x=>x.startsWith("P196.")).map(x=>[n,x])),ix=new Map(P.topological_order.map((n,i)=>[n,i]));
add("minimal-counts",Object.keys(P.providers).length===3&&Object.keys(P.pending_providers).length===0&&nodes.length===4&&edges.length===3);
add("literal-graph",nodes.every(n=>same(P.graph[n],records[n].imports)));
add("topology",ix.size===4&&edges.every(([a,b])=>ix.get(b)<ix.get(a)));
const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const x of P.graph[n]||[])if(x.startsWith("P196."))visit(x);}visit(T.module);add("all-reachable",seen.size===4&&P.reachable_node_count===4);
add("audit-let-correction",P.audit_correction.finding==="AUDIT-LET-01");
const cases=[];for(const beta of [0,1]){const w=[5,9,10,15,9,9],low=[0],ld=[],far=Array(7),hd=Array(6);for(const x of w){ld.push((x+low.at(-1))%10);low.push(Math.floor((x+low.at(-1))/10));}far[6]=beta;for(let i=5;i>=0;i--){hd[i]=(w[i]+far[i+1])%10;far[i]=Math.floor((w[i]+far[i+1])/10);}const out=ld.map((x,i)=>x+hd[i]),last=(9+1)%10+(9+beta)%10;add("local-image:"+beta,same(out,[11,9,1,11+beta,9*(1-beta),9*(1-beta)]));add("local-ports:"+beta,low[6]===1&&same(far,[0,1,1,1,beta,beta,beta]));add("local-seven:"+beta,Math.floor((9+1)/10)===1&&Math.floor((9+beta)/10)===beta&&last===9*(1-beta));cases.push({beta,low_carries:low,reflected_carries:far,next_prefix:out,conditional_next_seventh:last});}
return{schema:"P196_CURRENT_FORWARD_COLLAR_AUTHOR_COMPARISON_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass).length,checks,new_local_two_bit_cases:cases,qualification:"Source/API/closure checks and two new fixed-head scalar diagnostics only. No Lean execution, old inverse table, invariant/orbit calculation or realization claim."};
}
return compareForward;