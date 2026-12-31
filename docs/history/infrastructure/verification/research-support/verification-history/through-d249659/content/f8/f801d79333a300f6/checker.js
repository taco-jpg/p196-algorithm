function checkForwardNext(I,H){
const P=JSON.parse(I.plan),Q=JSON.parse(I.parentPlan),T=P.targets[0],C=JSON.parse(I.contracts).contracts,s=I.source.replace(/\/-[\s\S]*?-\//g,""),ms=[...s.matchAll(/^(def|theorem) (\w+)\b/gm)],D={},checks=[],add=(id,p)=>checks.push({id,pass:!!p}),N=x=>x.replace(/\s+/g," ").trim(),same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pins=(x,y)=>x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
for(let i=0;i<ms.length;i++){const m=ms[i],v=s.slice(m.index,i+1<ms.length?ms[i+1].index:s.indexOf("#print axioms")).trim(),j=m[1]==="theorem"?v.indexOf(" := by"):v.indexOf(":=");if(j<0)throw Error("proof boundary");D[m[2]]={header:v.slice(m[0].length,j).trim(),body:v.slice(j+(m[1]==="theorem"?4:2)).trim()};}
add("four-publics",ms.length===4&&ms.filter(x=>x[1]==="theorem").length===2&&C.length===4);
for(const [k,p]of [["source",T.source],["full",T.audit],["imported",T.imported_audit]])add(k+"-pin",pins(H.pin(I[k]),p));
for(const c of C){const d=D[c.name.split(".").at(-1)];add("header:"+c.name,N(d.header)===N(c.header));if(c.kind==="definition"){add("body:"+c.name,N(d.body)===N(c.body));add("full-body:"+c.name,N(I.full).includes(N(c.name+" "+c.arguments+" = ("+c.body+") := by rfl")));}else add("full-type:"+c.name,N(I.full).includes(N("example "+c.header+" := by exact "+c.name+" "+c.arguments)));}
const queries=x=>[...x.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]),checked=x=>[...x.matchAll(/^#check (\S+)/gm)].map(m=>m[1]);
add("query-order-source",same(queries(I.source).map(x=>"Direct196Overflow.BFiveNineTenFifteenNineNineForwardNext."+x),T.query_names));
add("query-order-full",same(queries(I.full),T.query_names));
add("query-order-imported",same(queries(I.imported),T.query_names)&&same(checked(I.imported),T.query_names));
add("native-query-counts",same(T.source_stage_query_contract,[4,0,8,4])&&queries(I.imported).length+checked(I.imported).length===8);
add("axiom-only-counts",same(T.axiom_query_counts,[4,0,4,4]));
add("complete-contracts",same(C,T.contracts));
add("original-six-caller-inputs",N(D.actual_current_forward_two.header).startsWith(N("(t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) :")));
add("six-complete-let-binders",["let q := columnSum d n","let e := output q","let r := columnSum e n","let f := extended r n","let beta := carry q (n-6)","let gamma := carry r (n-6)"].every(x=>D.actual_current_forward_two.header.includes(x)));
add("original-row-property-retained",D.actual_current_forward_two.header.includes("CurrentForwardCollarAt n q"));
add("same-first-map",D.actual_current_forward_two.header.includes("∀ i,i<n → nextColumns q n i=r i"));
add("same-second-map",D.actual_current_forward_two.header.includes("∀ i,i<n+1 → nextColumns r n i=columnSum f (n+1) i"));
add("both-canonical-clocks",D.actual_current_forward_two.header.includes("Canonical (orbit 196 (t+1)) e n")&&D.actual_current_forward_two.header.includes("Canonical (orbit 196 (t+2)) f (n+1)"));
add("conditional-original-sixth",D.actual_current_forward_two.header.includes("(q 6=9 →"));
add("conditional-beta-one-gamma-zero",D.actual_current_forward_two.header.includes("(beta=1 → gamma=0)"));
add("same-second-seventh-product",D.actual_current_forward_two.header.includes("SecondHead beta gamma ++ [9*(1-beta)*(1-gamma)]"));
add("no-unconditional-beta-fixing",!D.actual_current_forward_two.header.includes("∧ beta=0")&&!D.actual_current_forward_two.header.includes("∧ beta=1"));
add("no-placeholder-or-native-decision",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s));
add("no-inverse-replay",!s.includes("fastPrefixPredecessors")&&!s.includes("Finset")&&!s.includes("lookup"));
add("no-reserved-prefix-binder",!/\bprefix\b/.test(s));
add("parent-exact-api-call",s.includes("actual_current_forward_collar t n d room can head"));
add("parent-bit-projects-actual-carry",s.includes("have betaBit : beta<2 := firstFacts.2.2.2.1"));
add("generic-row-from-actual-canE",s.includes("(canonical_admissible _ _ _ canE) betaBit firstSix"));
add("old-original-mode-API",s.includes("OverflowNormalizationNine.outer_large_overflow r n ad"));
add("old-original-forward-API",s.includes("actual_forwardPrefix r n 6 ad room"));
add("old-original-carry-API",s.includes("folded_carry_transition r n 6"));
add("old-original-delay-and-emission",s.includes("folded_delay_update r n 5")&&s.includes("folded_emission_overflow r n 6"));
add("actual-growing-canonical-API",s.includes("canonical_next_overflow (orbit 196 (t+1)) e n canE growing"));
add("conditional-r6-from-parent-seven",s.includes("(firstSeven nine)")&&s.includes("have sixth : r 6=9*(1-beta)"));
add("literal-three-providers",same(P.providers,Q.providers)&&Object.keys(P.providers).length===3);
add("literal-one-pending",Object.keys(P.pending_providers).length===1&&same(P.pending_providers[Q.targets[0].module],Q.targets[0]));
add("only-parent-import",same([...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]),[Q.targets[0].module]));
add("pending-source-pin",pins(H.pin(I.parentSource),Q.targets[0].source));
add("source-status-uncompiled",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
const edges=Object.values(P.graph).flat().filter(x=>x.startsWith("P196.")).length,order=P.topological_order;
add("minimal-five-four",P.node_count===5&&P.reachable_node_count===5&&P.project_import_edges===4&&edges===4&&order.length===5);
add("literal-parent-graph",Object.entries(Q.graph).every(([k,v])=>same(P.graph[k],v)));
add("topology",Object.entries(P.graph).every(([k,v])=>v.every(x=>!x.startsWith("P196.")||order.indexOf(x)<order.indexOf(k))));
const needed=new Set(),visit=x=>{if(needed.has(x))return;needed.add(x);for(const y of P.graph[x]||[])if(y.startsWith("P196."))visit(y);};visit(T.module);
add("all-reachable",needed.size===5);
add("legacy-import-count-qualified",same(P.pending_legacy_audit_count_qualification[0].native_ordered_audit_counts,[3,0,6,3]));
add("original-mode-signature-present",I.foundation.includes("theorem outer_large_overflow (q : Nat → Nat) (L : Nat)"));
add("original-forward-signature-present",I.actualPrefix.includes("theorem actual_forwardPrefix (q : Nat → Nat) (L k : Nat)"));
add("original-overflow-canonical-present",I.foundation.includes("theorem canonical_next_overflow (n : Nat) (d : Nat → Nat) (L : Nat)"));
function image(xs,highIn){let low=0;const lowCuts=[0],lo=[];for(const x of xs){lo.push((x+low)%10);low=Math.floor((x+low)/10);lowCuts.push(low);}let high=highIn;const hi=Array(xs.length);for(let i=xs.length-1;i>=0;i--){hi[i]=(xs[i]+high)%10;high=Math.floor((xs[i]+high)/10);}return{outer:high,lowCuts,value:lo.map((x,i)=>x+(high===0?hi[i]:i===0?1:hi[i-1]))};}
const expected=(b,g)=>b===0?[2,1,11,3,1+g,9*(1-g)]:[2,1,11,4,3,0],six=[],seven=[];
for(let b=0;b<2;b++)for(let g=0;g<2;g++){const xs=[11,9,1,11+b,9*(1-b),9*(1-b)],a=image(xs,g);add("new-six-case:"+b+"/"+g,a.outer===1&&a.lowCuts[6]===1-b&&same(a.value,expected(b,g)));six.push({beta:b,gamma:g,head:xs,result:a.value,mode:a.outer,low6:a.lowCuts[6]});}
for(let b=0;b<2;b++)for(let h=0;h<2;h++){const x6=9*(1-b),g=Math.floor((x6+h)/10),xs=[11,9,1,11+b,9*(1-b),9*(1-b),x6],a=image(xs,h),target=[...expected(b,g),9*(1-b)*(1-g)];add("conditional-seven-case:"+b+"/"+h,a.outer===1&&a.lowCuts[7]===1-b&&same(a.value,target)&&(b!==0||h===g)&&(b!==1||g===0));seven.push({beta:b,far7:h,gamma:g,source_seventh:x6,next_prefix7:a.value,low7:a.lowCuts[7]});}
return{schema:"P196_FORWARD_NEXT_AUTHOR_COMPARISON_V1",comparisons:checks.length,failed:checks.filter(x=>!x.pass).length,checks,new_six_prefix_cases:six,new_conditional_seventh_cases:seven,qualification:"Source/API/closure comparisons plus four new two-bit head evaluations and four conditional single-cell carry evaluations. No full physical-row realization, old inverse/orbit/invariant replay or Lean execution is claimed."};
}
return checkForwardNext;