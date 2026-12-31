function reviewStrictSmallSixth(I) {
 const H=new Function(I.hash_utility.body)(),D=new Function("return "+I.declaration_utility.body)(),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim();
 const pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.blob});
 function need(id,pass,detail=null){checks.push({id,pass:!!pass,detail:pass?null:detail});}
 function exact(id,x){need("identity:"+id,eq(H.pin(x.body),pin(x.pin)));}
 for(const[k,x]of Object.entries(I.selected))exact("selected:"+k,x);
 for(let i=0;i<I.parent_plans.length;i++)exact("parent-plan:"+i,I.parent_plans[i]);
 for(const k of ["plan","peer_map","peer_report"])exact("reused153:"+k,I.reused_qualified153[k]);
 exact("hash-utility",I.hash_utility);exact("declaration-utility",I.declaration_utility);
 exact("prior-exact-sixth-peer-map",I.prior_exact_sixth_peer.map);exact("prior-exact-sixth-peer-report",I.prior_exact_sixth_peer.report);
 const S=I.selected.source.body,F=I.selected.full.body,A=I.selected.imported.body,P=JSON.parse(I.selected.plan.body),B=JSON.parse(I.reused_qualified153.plan.body);
 const oldReport=JSON.parse(I.prior_exact_sixth_peer.report.body);
 need("prior-peer-closed-at-original-source",oldReport.failed===0&&oldReport.passed===592&&oldReport.selected.source.git_blob==="d8078ebab3bf814a1587f8b88053fb543d2924b3");
 const M="P196.Direct196Overflow.BFiveNineTenFifteenNineSmallSixth",N="previous_five_nine_ten_fifteen_nine_small_sixth_source",ns=M.slice(5),E=ns+"."+N;
 const imports=[...S.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 need("exact-three-imports",eq(imports,["Lean",I.parents[0].module,I.parents[1].module]));
 need("only-one-public-theorem",eq([...S.matchAll(/^(private )?theorem (\w+)/gm)].map(x=>[!!x[1],x[2]]),[[false,N]]));
 need("namespace-and-end",S.includes("namespace "+ns+"\n")&&S.trimEnd().endsWith("end "+ns));
 need("no-placeholder-reserved-binder-or-unsupported-tactic",!/\b(?:sorry|admit|native_decide|by_contra)\b|^axiom\s/m.test(S)&&!/\b(?:have|let|intro)\s+prefix\b/.test(S));
 need("proof-only-classical-contradictions",(S.match(/apply Classical\.byContradiction/g)||[]).length===2);
 for(const x of I.parents){
  exact("parent-source:"+x.module,x.source);exact("parent-full:"+x.module,x.full);exact("parent-api:"+x.endpoint,x.api);
  need("complete-parent-declaration:"+x.endpoint,D(x.source.body,x.endpoint)===x.api.body);
  const row=P.pending_providers[x.module];
  need("parent-selected-identities:"+x.module,eq(row.source,x.source.pin)&&eq(row.audit,x.full.pin));
  need("parent-remains-pending:"+x.module,row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===null);
  need("root-qualified-selective-open:"+x.module,S.includes("open _root_."+x.module.slice(5)+"\n  ("+x.endpoint+")"));
 }
 const ph=I.parents[0].api.body.split(" := by")[0],sh=I.parents[1].api.body.split(" := by")[0];
 need("parent-own-width-seven",ph.includes("7≤n ∧ ∃ e b, Canonical (orbit 196 (t-1)) e n"));
 need("parent-source-and-fifth-ports",ph.includes("5=[2,14,14,17,4+5*b]")&&ph.includes("carry (columnSum e n) 5=b")&&ph.includes("carry (columnSum e n) (n-5)=0"));
 need("small-sixth-parent-exact-own-guard",norm(sh).includes("(room : 7≤n) (small : v≤4)")&&sh.includes("6=[2,14,14,17,4,v]) : False"));
 exact("accepted-cell-supplier",I.accepted_cell_supplier);
 need("accepted-cell-source-selected",eq(pin(P.providers[I.accepted_cell_supplier.module].source),I.accepted_cell_supplier.pin));
 for(const x of I.accepted_cell_apis){exact("accepted-cell-api:"+x.name,x);need("complete-accepted-api:"+x.name,D(I.accepted_cell_supplier.body,x.name)===x.body);}
 need("private-cell-owner",S.includes("let supplier := \x60P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("let space := \x60Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 need("one-new-cell-application",eq([...S.matchAll(/reuse5910159SmallTen\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]),["ng_cell"]));
 need("cell-12-argument-binding",norm(S).includes("reuse5910159SmallTen[ng_cell] q n 5 b 0 v ad (by omega) zero low5 far5 out5"));
 need("same-parent-called-once",(S.match(/\n    previous_five_nine_ten_fifteen_nine_nongrowing_source\n/g)||[]).length===1);
 need("same-parent-six-arguments",norm(S).includes("previous_five_nine_ten_fifteen_nine_nongrowing_source t n d (by omega) can head5"));
 need("head-five-projection",S.includes("congrArg (fun xs : List Nat => xs.take 5) head"));
 const parentFields=["large","e","b","canE","ad","bbit","next","maps","zero","sourcePrefix","low1","low2","low3","low4","low5","far1","far2","far3","far4","far5"];
 const got=S.match(/obtain ⟨([\s\S]*?)⟩ :=\n    previous_five_nine_ten_fifteen_nine_nongrowing_source/);
 need("all20-parent-fields",!!got&&eq(got[1].split(",").map(x=>x.trim()),parentFields));
 need("same-column-function",S.includes("let q := columnSum e n"));
 need("same-sixth-forward-equation",S.includes("(maps 5 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 5 0) head)"));
 need("all-six-cell-components",S.includes("obtain ⟨bound5,lowbit5,farbit5,local5,reverse5,emitted5⟩"));
 for(let i=0;i<5;i++)need("parent-coordinate:"+i,S.includes("congrArg (fun xs : List Nat => xs.getD "+i+" 0) sourcePrefix"));
 need("source-six-retains-free-actual-coordinate",S.includes("wordPrefix q 6=[2,14,14,17,4+5*b,q 5]")&&S.includes("rw [q0,q1,q2,q3,q4]"));
 need("b-zero-small-value",S.includes("have b0 : b=0 := by omega")&&S.includes("have small5 : q 5≤4 := by omega"));
 need("b-zero-forbidden-prefix",S.includes("wordPrefix q 6=[2,14,14,17,4,q 5]")&&S.includes("simpa [b0] using prefix6"));
 need("forbidden-call-same-e-width-clock",norm(S).includes("actual_two_fourteen_fourteen_seventeen_four_small_sixth_impossible (t-1) n (q 5) e large small5 canE forbiddenPrefix"));
 for(const c of ["have positive : 1≤v := by omega","have low6 : carry q 6=0 := by omega","have value5 : q 5=(v-1)/2 := by omega","have far6 : carry q (n-6)=(v-1)%2 := by omega"])
  need("new-small-cell-conclusion:"+c,S.includes(c));
 need("same-selected-prefix",S.includes("wordPrefix q 6=[2,14,14,17,9,(v-1)/2]")&&S.includes("simpa [bone,value5] using prefix6"));
 const collisions=[["n7","n-4=3","far4q","low3q",3],["n8","n-4=4","far4q","low4q",4],["n9","n-4=5","far4q","low5q",5],["n10","n-5=5","far5q","low5q",5]];
 need("exact-four-small-width-cases",S.includes("show n=7 ∨ n=8 ∨ n=9 ∨ n=10 by omega"));
 for(const[k,index,far,low,i]of collisions){
  need("collision-index:"+k,S.includes("rw [show "+index+" by omega] at "+far));
  need("collision-low:"+k,S.includes("have "+low+" : carry q "+i+"=1"));
 }
 need("two-reflected-zero-ports",S.includes("have far4q : carry q (n-4)=0 := far4")&&S.includes("have far5q : carry q (n-5)=0 := far5"));
 const theorem=D(S,N),header=theorem.split(" := by")[0],args=header.split(" :\n")[0];
 need("public-caller-exact",norm(args)==="theorem "+N+" (t n v : Nat) (d : Nat → Nat) (room : 6≤n) (small : v≤8) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,v])");
 need("positive-current-sixth",header.includes("1≤v ∧ 11≤n ∧ ∃ e, Canonical (orbit 196 (t-1)) e n"));
 need("same-full-map-and-width",header.includes("nextWidth (columnSum e n) n=n")&&header.includes("∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i"));
 need("same-nongrowing-mode",header.includes("carry (columnSum e n) n=0"));
 need("exact-integer-fifth-source",header.includes("wordPrefix (columnSum e n) 6=[2,14,14,17,9,(v-1)/2]"));
 const lows=["0","1","1","1","1","0"],fars=["1","1","1","0","0","(v-1)%2"];
 for(let i=1;i<=6;i++){need("full-type-low:"+i,header.includes("carry (columnSum e n) "+i+"="+lows[i-1]));need("full-type-reflected:"+i,header.includes("carry (columnSum e n) (n-"+i+")="+fars[i-1]));}
 const finalFields=["positive","wide","e","canE","ad","next","maps","zero","selectedPrefix","low1","low2","low3","low4","low5q","low6","far1","far2","far3","far4","far5","far6"];
 const final=theorem.match(/exact ⟨positive,wide,e,([\s\S]*?)⟩\s*$/);
 need("all21-selected-constructor-components",!!final&&eq(["positive","wide","e",...final[1].split(",").map(x=>x.trim())],finalFields));
 const ah=F.match(/^example([\s\S]*?) :=/m);
 need("literal-full-audit-header",!!ah&&norm("theorem "+N+" "+ah[1])===norm(header));
 need("full-audit-argument-order",F.includes(E+" t n v d room small can head"));
 need("one-full-example",(F.match(/^example\b/gm)||[]).length===1);
 need("source-zero-print-queries",(S.match(/^#print axioms\b/gm)||[]).length===0);
 for(const[k,b]of [["full",F],["imported",A]]){need(k+"-exact-import",eq([...b.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),[M]));need(k+"-one-exact-print",eq([...b.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),[E]));}
 need("full-audit-opens",F.includes("open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge")&&F.includes("open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization"));
 need("153-same-provider-set",Object.keys(P.providers).length===153&&eq(Object.keys(P.providers).sort(),Object.keys(B.providers).sort()));
 for(const[m,r]of Object.entries(B.providers))need("literal-qualified-provider:"+m,eq(P.providers[m],r));
 for(let i=0;i<I.parent_plans.length;i++){
  const Q=JSON.parse(I.parent_plans[i].body);
  need("origin-plan-pin:"+i,eq(P.parent_plans[i],I.parent_plans[i].pin));
  need("origin-provider-rows:"+i,Object.entries(Q.providers).every(([m,r])=>eq(P.providers[m],r)));
  for(const[m,r]of Object.entries(Q.pending_providers??{}))need("literal-origin-pending:"+m,eq(P.pending_providers[m],r));
  const T=Q.targets[0];need("literal-moved-parent:"+T.module,eq(P.pending_providers[T.module],T));
 }
 need("five-source-only-pending",Object.keys(P.pending_providers).length===5&&Object.values(P.pending_providers).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
 const T=P.targets[0];need("one-selected-target",P.targets.length===1&&T.module===M&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 need("target-selected-pins",eq(T.source,I.selected.source.pin)&&eq(T.audit,I.selected.full.pin)&&eq(T.imported_audit,I.selected.imported.pin));
 need("target-complete-contract-metadata",T.full_theorem_count===1&&T.predicate_bodies===0&&eq(T.theorem_endpoints,[E])&&eq(T.definition_endpoints,[]));
 const all={...P.providers,...P.pending_providers,[M]:T},G=P.graph,std=new Set(["Lean","Std"]),nodes=Object.keys(G);
 need("graph-node-set",nodes.length===159&&P.node_count===159&&eq(nodes.toSorted(),Object.keys(all).sort()));
 let edges=0;for(const m of nodes){need("graph-imports:"+m,eq(G[m],all[m].imports));need("graph-closed:"+m,G[m].every(d=>std.has(d)||Object.hasOwn(all,d)));edges+=G[m].filter(d=>!std.has(d)).length;}
 need("243-project-edges",edges===243&&P.project_import_edges===243);
 const order=P.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
 need("topological-node-set",order.length===159&&pos.size===159&&nodes.every(m=>pos.has(m)));
 need("topological-dependency-order",nodes.every(m=>G[m].every(d=>std.has(d)||pos.get(d)<pos.get(m))));
 const seen=new Set();function walk(m){if(seen.has(m))return;seen.add(m);for(const d of G[m])if(!std.has(d))walk(d);}walk(M);
 need("minimal-closure158",seen.size===158&&eq(P.minimal_target_closures[M],order.filter(m=>seen.has(m))));
 need("all-qualified-graph-edges-literal",Object.keys(P.providers).every(m=>eq(G[m],B.graph[m])));
 need("no-execution-or-object-acquisition",Object.values(I.limits).every(v=>v===0)&&P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
 return{schema:"p196-strict-small-sixth-focused-checks-v1",selected:Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,v.pin])),passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,counts:{providers:153,pending:5,targets:1,nodes:159,project_edges:243,minimal_nodes:158,parent_components:20,result_components:21,physical_ports:12,new_cells:1,small_width_collisions:4,query_counts:[0,0,1,1]},limits:I.limits};
}
