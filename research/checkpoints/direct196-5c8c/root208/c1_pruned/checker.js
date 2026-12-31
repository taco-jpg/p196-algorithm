function authorCheckCOnePruned(I,H){
 const P=JSON.parse(I.plan),O=JSON.parse(I.parentPlan),J=JSON.parse(I.helperPlan),C=JSON.parse(I.contracts),V=JSON.parse(I.inverse),T=P.targets[0],checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),core=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),eq=(a,b)=>same(core(a),core(b)),add=(id,pass)=>checks.push({id,pass:!!pass});
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 function parse(raw){const s=strip(raw),m=[...s.matchAll(/^(private )?(def|theorem) (\w+)\b/gm)],d={};for(let i=0;i<m.length;i++){const x=s.slice(m[i].index,i+1<m.length?m[i+1].index:s.length).split(/\n(?:#|end )/)[0].trim(),j=x.indexOf(":=");if(j<0)throw Error("Unsupported owned declaration");d[m[i][3]]={kind:m[i][2],private:!!m[i][1],header:x.slice(m[i][0].length,j).trim(),body:x.slice(j+2).trim()};}return d;}
 function binders(h){let depth=0;for(let i=0;i<h.length;i++){if("({[".includes(h[i]))depth++;if(")}]".includes(h[i]))depth--;if(h[i]===":"&&depth===0)return h.slice(0,i).trim();}throw Error("No result type");}
 const d=parse(I.source),od=parse(I.parentSource),pub=Object.entries(d).filter(([n,x])=>!x.private),sp=V.new_parent,so=V.new_outer,op=V.old_parent,oo=V.old_outer;
 add("source-pin",eq(H.pin(I.source),T.source));add("full-pin",eq(H.pin(I.full),T.audit));add("imported-pin",eq(H.pin(I.imported),T.imported_audit));
 add("public-counts",pub.filter(([n,x])=>x.kind==="def").length===2&&pub.filter(([n,x])=>x.kind==="theorem").length===3&&C.contracts.length===5);
 add("predicate-parent-retained",d[sp].body.endsWith(V.appended_inside_same_older_existential.trim())&&d[sp].body.slice(0,-V.appended_inside_same_older_existential.length).trim()===od[op].body.trim());
 add("predicate-outer-retained",d[so].body.replaceAll(sp,op)===od[oo].body);
 add("inverse-status",V.checks.parent_inverse_exact===true&&V.checks.outer_inverse_exact===true&&eq(V.old_source,H.pin(I.parentSource))&&eq(V.new_source,H.pin(I.source)));
 for(const c of C.contracts){const name=c.name.split(".").at(-1),v=d[name];add("public-header:"+name,!!v&&!v.private&&norm(v.header)===norm(c.header));if(c.kind==="definition"){add("predicate-contract-body:"+name,norm(v.body)===norm(c.body));add("full-definition:"+name,norm(I.full).includes(norm("example "+binders(c.header)+" : "+c.name+" "+c.arguments+" = ("+c.body+") := rfl")));}else add("full-theorem:"+name,norm(I.full).includes(norm("example "+c.header+" := "+c.name+" "+c.arguments)));}
 const names=C.query_names;const qs=(s,short)=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>short?"Direct196Overflow.BFiveNineTenFifteenNineNineNeutralCOnePruned."+x[1]:x[1]);
 add("source-queries",same(qs(I.source,true),names));add("full-queries",same(qs(I.full,false),names));add("imported-queries",same(qs(I.imported,false),names));add("imported-checks",same([...I.imported.matchAll(/^#check (\S+)$/gm)].map(x=>x[1]),names));
 add("query-contract",same(T.source_stage_query_contract,[5,0,5,5])&&same(C.source_stage_query_contract,[5,0,5,5]));
 add("three-project-imports",same([...I.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),T.imports)&&T.imports.length===3);
 add("no-placeholder-or-axiom",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(strip(I.source)));
 add("no-finite-table-proof",!/\bdecide\b|\bfastPrefixPredecessors\b/.test(strip(I.source)));
 add("private-refinement-only-history",norm(d.refine_parent.header)==="(t n c : Nat) (d currentDigits : Nat → Nat) (history : "+op+" t n c d currentDigits) : "+sp+" t n c d currentDigits");
 add("actual-original-inputs",norm(d.actual_five_nine_ten_fifteen_nine_nine_neutral_cone_pruned.header)==="(t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) : "+so+" t n d");
 add("old-actual-call-same-inputs",norm(d.actual_five_nine_ten_fifteen_nine_nine_neutral_cone_pruned.body).includes("(actual_five_nine_ten_fifteen_nine_nine_neutral_cone_seventh t n d room can head)"));
 add("old-cap-one-use",I.source.split("BOneSevenSevenEightNineSixthBound.actual_one_seven_seven_eight_nine_sixth_le_twelve").length===2&&norm(d.refine_parent.body).includes("(t-1) n (9+5*b) e (by omega) canE headNine"));
 add("new-helper-one-use",I.source.split("BOneSevenSevenEightFourteenFourteenLow.actual_one_seven_seven_eight_fourteen_fourteen_low_impossible").length===2&&norm(d.refine_parent.body).includes("(t-1) n (columnSum e n 6) e (by omega) (by omega) canE small lowHead"));
 add("old-cap-provider-source",eq(H.pin(I.oldCapSource),P.pending_providers["P196.Direct196Overflow.BOneSevenSevenEightNineSixthBound"].source));
 add("helper-provider-source",eq(H.pin(I.helperSource),J.targets[0].source));
 for(const[n,r]of Object.entries(O.providers))add("literal-original:"+n,same(P.providers[n],r));
 for(const[n,r]of Object.entries(O.pending_providers))add("literal-pending:"+n,same(P.pending_providers[n],r));
 add("parent-target-literal",same(P.pending_providers[O.targets[0].module],O.targets[0]));
 add("helper-target-literal",same(P.pending_providers[J.targets[0].module],J.targets[0]));
 add("helper83-original-overlap",Object.keys(J.providers).length===83&&Object.entries(J.providers).every(([n,r])=>same(P.providers[n],r)));
 add("helper-one-pending-overlap",Object.keys(J.pending_providers).length===1&&Object.entries(J.pending_providers).every(([n,r])=>same(P.pending_providers[n],r)));
 const records={...P.providers,...P.pending_providers,[T.module]:T},nodes=Object.keys(records),index=new Map(P.topological_order.map((n,i)=>[n,i]));
 add("closure-counts",Object.keys(P.providers).length===153&&Object.keys(P.pending_providers).length===24&&nodes.length===178&&P.node_count===178&&P.reachable_node_count===178);
 add("literal-graph-imports",nodes.every(n=>same(P.graph[n],records[n].imports))&&Object.keys(P.graph).length===178);
 const edges=Object.entries(P.graph).flatMap(([n,ds])=>ds.filter(x=>x.startsWith("P196.")).map(x=>[n,x]));
 add("edge-count",edges.length===278&&P.project_import_edges===278);
 add("topological-order",index.size===178&&nodes.every(n=>index.has(n))&&edges.every(([n,x])=>index.has(x)&&index.get(x)<index.get(n)));
 const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const x of P.graph[n]??[])if(x.startsWith("P196."))visit(x);}visit(T.module);add("all-reachable",seen.size===178&&nodes.every(n=>seen.has(n)));
 add("source-only-status",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
 add("zero-native",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0&&P.ref_actions===0);
 return{schema:"P196_SAME_C1_PRUNED_AUTHOR_COMPARISON_V1",comparisons:checks.length,failed:checks.filter(x=>!x.pass).length,checks,lean:0,original_table_or_inverse_evaluation:0,qualification:"Author source/API/retention/dependency consistency only; no native acceptance."};
}
return authorCheckCOnePruned;
