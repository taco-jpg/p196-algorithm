function reviewExactSixthNine(I) {
 const H=new Function(I.hash_utility.body)(),decl=new Function("return "+I.declaration_utility.body)(),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob??p.blob});
 function need(id,pass,detail=null){checks.push({id,pass:!!pass,detail:pass?null:detail});}
 function exact(id,x){need("identity:"+id,eq(H.pin(x.body),pin(x.pin)));}
 for(const [k,v]of Object.entries(I.selected))exact("selected:"+k,v);
 for(let i=0;i<I.parent_plans.length;i++)exact("parent-plan:"+i,I.parent_plans[i]);
 for(const k of ["plan","peer_map","peer_report"])exact("reused153:"+k,I.reused_qualified153[k]);
 exact("hash-utility",I.hash_utility);exact("declaration-utility",I.declaration_utility);
 const S=I.selected.source.body,F=I.selected.full.body,A=I.selected.imported.body,P=JSON.parse(I.selected.plan.body),B=JSON.parse(I.reused_qualified153.plan.body);
 const Q=I.parent_plans.map(x=>JSON.parse(x.body)),module="P196.Direct196Overflow.BFiveNineTenFifteenNineNineNongrowing";
 const space="Direct196Overflow.BFiveNineTenFifteenNineNineNongrowing",name="previous_five_nine_ten_fifteen_nine_nine_nongrowing_source",endpoint=space+"."+name;
 need("one-public-declaration",eq([...S.matchAll(/^(private )?theorem (\w+)/gm)].map(x=>[!!x[1],x[2]]),[[false,name]]));
 need("source-no-placeholder-or-parser-hazard",!/\b(?:sorry|admit|native_decide|by_contra)\b|^axiom\s/m.test(S)&&!/\b(?:have|let|intro)\s+prefix\b/.test(S));
 need("target-namespace",S.includes("namespace "+space+"\n")&&S.trimEnd().endsWith("end "+space));
 const imports=[...S.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
 need("exact-source-imports",eq(imports,["Lean",I.parents[0].module,I.parents[1].module]));
 for(const x of I.parents){
  exact("parent-source:"+x.module,x.source);exact("parent-full:"+x.module,x.full);exact("parent-api:"+x.endpoint,x.api);
  need("whole-api-extraction:"+x.endpoint,decl(x.source.body,x.endpoint)===x.api.body);
  const row=P.pending_providers[x.module];
  need("parent-selected-pins:"+x.module,eq(row.source,x.source.pin)&&eq(row.audit,x.full.pin));
  need("parent-status-remains-pending:"+x.module,row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===null);
  need("root-qualified-parent-open:"+x.module,S.includes("open _root_."+x.module.replace(/^P196\./,"")+"\n  ("+x.endpoint+")"));
  const h=x.api.body.split(" := by")[0],auditHeaders=[...x.full.body.matchAll(/^example([\s\S]*?) :=/gm)].map(m=>norm(m[1]));
  need("parent-full-header-bound:"+x.endpoint,auditHeaders.includes(norm(h.replace(/^theorem\s+\w+\s*/,""))));
 }
 const parentHeader=I.parents[0].api.body.split(" := by")[0],smallHeader=I.parents[1].api.body.split(" := by")[0];
 need("parent-own-width-seven-output",parentHeader.includes("7≤n ∧ ∃ e b, Canonical (orbit 196 (t-1)) e n"));
 need("parent-exact-source-five",parentHeader.includes("5=[2,14,14,17,4+5*b]"));
 need("parent-fifth-low-and-reflected",parentHeader.includes("carry (columnSum e n) 5=b")&&parentHeader.includes("carry (columnSum e n) (n-5)=0"));
 need("small-sixth-exact-own-guard",norm(smallHeader).includes("(room : 7≤n) (small : v≤4)")&&smallHeader.includes("6=[2,14,14,17,4,v]) : False"));
 exact("accepted-cell-supplier",I.accepted_cell_supplier);
 need("accepted-cell-supplier-row",eq(pin(P.providers[I.accepted_cell_supplier.module].source),I.accepted_cell_supplier.pin));
 for(const x of I.accepted_cell_apis){exact("accepted-api:"+x.name,x);need("accepted-api-full-definition:"+x.name,decl(I.accepted_cell_supplier.body,x.name)===x.body);}
 need("private-cell-owner",S.includes("let supplier := \x60P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("let space := \x60Direct196Overflow.BTenEighteenZeroNineReturn")&&S.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));
 need("one-cell-call",eq([...S.matchAll(/reuse59101599NGTen\[([A-Za-z0-9_]+)\]/g)].map(x=>x[1]),["ng_cell"]));
 need("cell-exact-12-argument-binding",S.includes("reuse59101599NGTen[ng_cell] q n 5 b 0 9 ad (by omega) zero low5 far5 out5"));
 need("same-parent-once",(S.match(/\n    previous_five_nine_ten_fifteen_nine_nongrowing_source\n/g)||[]).length===1);
 need("parent-six-public-arguments",norm(S).includes("previous_five_nine_ten_fifteen_nine_nongrowing_source t n d (by omega) can head5"));
 need("head-five-projection",S.includes("congrArg (fun xs : List Nat => xs.take 5) head"));
 const binders=S.match(/obtain ⟨([\s\S]*?)⟩ :=\n    previous_five_nine_ten_fifteen_nine_nongrowing_source/);
 const parentFields=["large","e","b","canE","ad","bbit","next","maps","zero","sourcePrefix","low1","low2","low3","low4","low5","far1","far2","far3","far4","far5"];
 need("all20-parent-constructor-components",!!binders&&eq(binders[1].split(",").map(x=>x.trim()),parentFields));
 need("same-local-source",S.includes("let q := columnSum e n"));
 need("same-actual-sixth-emission",S.includes("(maps 5 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 5 0) head)"));
 need("actual-sixth-carry-witness",S.includes("let c := carry q 6"));
 need("new-cell-conclusions",["have cbit : c<2 := by omega","have cb : c≤b := by omega","have q5 : q 5=4+5*c := by omega","have far6 : carry q (n-6)=1-b := by omega"].every(x=>S.includes(x)));
 for(let i=0;i<5;i++)need("retained-source-coordinate:"+i,S.includes("congrArg (fun xs : List Nat => xs.getD "+i+" 0) sourcePrefix"));
 need("prefix-six-assembly",S.includes("wordPrefix q 6=[2,14,14,17,4+5*b,4+5*c]")&&S.includes("rw [q0,q1,q2,q3,q4,q5]"));
 need("excluded-b-zero-keeps-c-zero",S.includes("have b0 : b=0 := by omega")&&S.includes("have c0 : c=0 := by omega")&&S.includes("simpa [b0,c0] using prefix6"));
 need("small-sixth-same-8-argument-call",norm(S).includes("actual_two_fourteen_fourteen_seventeen_four_small_sixth_impossible (t-1) n 4 e large (by decide) canE forbiddenPrefix"));
 need("selected-same-prefix",S.includes("have selectedPrefix : wordPrefix q 6=[2,14,14,17,9,4+5*c] := by\n    simpa [bone] using prefix6"));
 const collisionSpecs=[
  ["n7","n-4=3","far4q","low3q"],["n8","n-4=4","far4q","low4q"],["n9","n-4=5","far4q","low5q"],
  ["n10","n-5=5","far5q","low5q"],["n11","n-6=5","far6q","low5q"]
 ];
 need("five-exact-width-cases",S.includes("show n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 by omega"));
 for(const [branch,eqn,far,low]of collisionSpecs){
  need("collision-index:"+branch,S.includes("rw [show "+eqn+" by omega] at "+far));
  need("collision-low-port:"+branch,S.includes("have "+low+" : carry q "+(low==="low3q"?"3":low==="low4q"?"4":"5")+"=1"));
 }
 need("reflected-zero-ports",S.includes("have far4q : carry q (n-4)=0 := far4")&&S.includes("have far5q : carry q (n-5)=0 := far5")&&S.includes("have far6q : carry q (n-6)=0 := by simpa [bone] using far6"));
 const theorem=decl(S,name),header=theorem.split(" := by")[0];
 const headPart=header.split(" :\n")[0];
 need("only-original-caller-premises",norm(headPart)==="theorem "+name+" (t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9])");
 need("same-canonical-and-width",header.includes("12≤n ∧ ∃ e c, Canonical (orbit 196 (t-1)) e n")&&header.includes("nextWidth (columnSum e n) n=n"));
 need("whole-column-map",header.includes("∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i"));
 need("same-nongrowing-mode",header.includes("carry (columnSum e n) n=0"));
 need("selected-prefix-six",header.includes("wordPrefix (columnSum e n) 6=[2,14,14,17,9,4+5*c]"));
 const lows=["0","1","1","1","1","c"],fars=["1","1","1","0","0","0"];
 for(let i=1;i<=6;i++){need("public-low:"+i,header.includes("carry (columnSum e n) "+i+"="+lows[i-1]));need("public-reflected:"+i,header.includes("carry (columnSum e n) (n-"+i+")="+fars[i-1]));}
 const final=theorem.match(/exact ⟨wide,e,c,([\s\S]*?)⟩\s*$/);
 const finalFields=["wide","e","c","canE","ad","cbit","next","maps","zero","selectedPrefix","low1","low2","low3","low4","low5q","rfl","far1","far2","far3","far4","far5","far6q"];
 need("all22-selected-constructor-components",!!final&&eq(["wide","e","c",...final[1].split(",").map(x=>x.trim())],finalFields));
 const auditHeader=F.match(/^example([\s\S]*?) :=/m);
 need("full-audit-literal-type",!!auditHeader&&norm("theorem "+name+" "+auditHeader[1])===norm(header));
 need("full-audit-call-order",F.includes(endpoint+" t n d room can head"));
 need("full-one-example",(F.match(/^example\b/gm)||[]).length===1);
 for(const [key,text]of [["full",F],["imported",A]]){need(key+"-import",eq([...text.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),[module]));need(key+"-one-print",eq([...text.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),[endpoint]));}
 need("source-zero-queries",(S.match(/^#print axioms\b/gm)||[]).length===0);
 need("full-audit-opens",F.includes("open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge")&&F.includes("open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization"));
 need("153-provider-set",Object.keys(P.providers).length===153&&eq(Object.keys(P.providers).sort(),Object.keys(B.providers).sort()));
 for(const [m,r]of Object.entries(B.providers))need("literal-qualified-row:"+m,eq(P.providers[m],r));
 for(let i=0;i<Q.length;i++){
  need("origin-plan-binding:"+i,eq(P.parent_plans[i],I.parent_plans[i].pin));
  need("origin-provider-rows:"+i,Object.entries(Q[i].providers).every(([m,r])=>eq(P.providers[m],r)));
  for(const [m,r]of Object.entries(Q[i].pending_providers??{}))need("literal-origin-pending:"+m,eq(P.pending_providers[m],r));
  const target=Q[i].targets[0];need("moved-origin-target:"+target.module,eq(P.pending_providers[target.module],target));
 }
 need("five-pending-only",Object.keys(P.pending_providers).length===5&&Object.values(P.pending_providers).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
 const T=P.targets[0];need("one-target",P.targets.length===1&&T.module===module&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 need("target-pins",eq(T.source,I.selected.source.pin)&&eq(T.audit,I.selected.full.pin)&&eq(T.imported_audit,I.selected.imported.pin));
 need("target-contract-metadata",T.full_theorem_count===1&&T.predicate_bodies===0&&eq(T.theorem_endpoints,[endpoint])&&eq(T.definition_endpoints,[]));
 const all={...P.providers,...P.pending_providers,[module]:T},G=P.graph,std=new Set(["Lean","Std"]),nodes=Object.keys(G);
 need("graph-node-set",nodes.length===159&&P.node_count===159&&eq(nodes.toSorted(),Object.keys(all).sort()));
 let edges=0;
 for(const m of nodes){need("graph-source-imports:"+m,eq(G[m],all[m].imports));need("graph-closure:"+m,G[m].every(d=>std.has(d)||Object.hasOwn(all,d)));edges+=G[m].filter(d=>!std.has(d)).length;}
 need("project-edges",edges===243&&P.project_import_edges===243);
 const order=P.topological_order,pos=new Map(order.map((m,i)=>[m,i]));
 need("topology-node-set",order.length===159&&pos.size===159&&nodes.every(m=>pos.has(m)));
 need("topology-dependencies",nodes.every(m=>G[m].every(d=>std.has(d)||pos.get(d)<pos.get(m))));
 const reached=new Set();function walk(m){if(reached.has(m))return;reached.add(m);for(const d of G[m])if(!std.has(d))walk(d);}walk(module);
 need("minimal-target-closure",reached.size===158&&eq(P.minimal_target_closures[module],order.filter(m=>reached.has(m))));
 need("all-original-qualified-edges",Object.keys(P.providers).every(m=>eq(G[m],B.graph[m])));
 need("no-execution-or-acquisition",Object.values(I.limits).every(v=>v===0)&&P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
 return {schema:"p196-exact-sixth-nine-focused-source-api-checks-v1",selected:Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,v.pin])),passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,counts:{providers:153,pending:5,targets:1,nodes:159,project_edges:243,minimal_nodes:158,parent_components:20,result_components:22,physical_ports:12,new_cells:1,small_width_collisions:5,query_counts:[0,0,1,1]},limits:I.limits};
}