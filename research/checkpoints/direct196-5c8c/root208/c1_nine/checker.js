function authorCheckCOneNine(I,H){
const P=JSON.parse(I.plan),O=JSON.parse(I.parentPlan),C=JSON.parse(I.contracts),V=JSON.parse(I.inverse),T=P.targets[0],checks=[];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),eq=(a,b)=>same(pin(a),pin(b)),add=(id,pass)=>checks.push({id,pass:!!pass});
const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
function parse(raw){const s=strip(raw),m=[...s.matchAll(/^(private )?(def|theorem) (\w+)\b/gm)],out={};for(let i=0;i<m.length;i++){const x=s.slice(m[i].index,i+1<m.length?m[i+1].index:s.length).split(/\n(?:#|end )/)[0].trim(),j=x.indexOf(":=");if(j<0)throw Error("Owned declaration form");out[m[i][3]]={kind:m[i][2],private:!!m[i][1],header:x.slice(m[i][0].length,j).trim(),body:x.slice(j+2).trim()};}return out;}
function binders(h){let depth=0;for(let i=0;i<h.length;i++){if("({[".includes(h[i]))depth++;if(")}]".includes(h[i]))depth--;if(h[i]===":"&&depth===0)return h.slice(0,i).trim();}throw Error("Missing result type");}
const D=parse(I.source),Old=parse(I.parentSource),pub=Object.entries(D).filter(([n,x])=>!x.private),ns="Direct196Overflow.BFiveNineTenFifteenNineNineNeutralCOneNine",np=V.new_parent,no=V.new_outer,op=V.old_parent,oo=V.old_outer;
add("source-pin",eq(H.pin(I.source),T.source));add("full-pin",eq(H.pin(I.full),T.audit));add("imported-pin",eq(H.pin(I.imported),T.imported_audit));add("parent-pin",eq(H.pin(I.parentSource),O.targets[0].source));
add("public-counts",pub.filter(([n,x])=>x.kind==="def").length===2&&pub.filter(([n,x])=>x.kind==="theorem").length===3&&C.contracts.length===5);
add("parent-body-entire-retained",D[np].body.endsWith(V.appended_inside_same_older_existential.trim())&&D[np].body.slice(0,-V.appended_inside_same_older_existential.length).trim()===Old[op].body.trim());
add("outer-body-entire-retained",D[no].body.replaceAll(np,op)===Old[oo].body);
add("inverse-pins-and-truths",eq(V.old_source,H.pin(I.parentSource))&&eq(V.new_source,H.pin(I.source))&&V.checks.parent_inverse_exact&&V.checks.outer_inverse_exact);
for(const c of C.contracts){const name=c.name.split(".").at(-1),d=D[name];add("contract-header:"+name,!!d&&!d.private&&norm(d.header)===norm(c.header));if(c.kind==="definition"){add("contract-body:"+name,norm(d.body)===norm(c.body));add("full-definition:"+name,norm(I.full).includes(norm("example "+binders(c.header)+" : "+c.name+" "+c.arguments+" = ("+c.body+") := rfl")));}else add("full-theorem:"+name,norm(I.full).includes(norm("example "+c.header+" := "+c.name+" "+c.arguments)));}
add("five-full-examples",(I.full.match(/^example /gm)||[]).length===5);
const qs=(s,short)=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>short?ns+"."+x[1]:x[1]);add("source-five-queries",same(qs(I.source,true),C.query_names));add("full-five-queries",same(qs(I.full,false),C.query_names));add("imported-five-queries",same(qs(I.imported,false),C.query_names));add("imported-five-checks",same([...I.imported.matchAll(/^#check (\S+)$/gm)].map(x=>x[1]),C.query_names));add("stage-contract",same(T.source_stage_query_contract,[5,0,5,5])&&same(C.source_stage_query_contract,[5,0,5,5]));
add("single-exact-parent-import",same([...I.source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[O.targets[0].module])&&same(T.imports,[O.targets[0].module]));
add("no-proof-placeholder-or-evaluation",!/\b(?:sorry|admit|axiom|unsafe|native_decide|decide|fastPrefixPredecessors)\b/.test(strip(I.source)));
add("guard-c1-a1-only",V.appended_inside_same_older_existential.startsWith("\n    ∧ (c=1 → a=1 →"));
add("no-current-carry-assumption",!D.refine_parent.header.includes("carry (columnSum currentDigits"));
add("no-current-carry-or-state-assertion",!V.appended_inside_same_older_existential.includes("carry (columnSum currentDigits")&&!V.appended_inside_same_older_existential.includes("actualState n (columnSum currentDigits"));
add("original-core-carry-bound",D.nongrowing_nine_cell.body.includes("carry_bounded q n ad.2.2.1 (n-7)"));
add("original-core-reflected-recurrence",D.nongrowing_nine_cell.body.includes("folded_carry_transition q n 6")&&D.nongrowing_nine_cell.body.includes("ad.2.2.2.1).2"));
add("original-core-emission",D.nongrowing_nine_cell.body.includes("folded_emission_no_overflow q n 6")&&D.nongrowing_nine_cell.body.includes("ad.2.2.2.1 zero"));
add("low-carry-exact-recursion",norm(D.nongrowing_nine_cell.body).includes("change (q 6+carry q 6)/10=1 simp only [nine,low6]"));
add("same-old-diagonal-and-nine",D.refine_parent.body.includes("have diagonal : a=b := (pruned cOne).1")&&D.refine_parent.body.includes("have rNine : columnSum e n 6=9 := (pruned cOne).2 aOne"));
add("same-R-helper-call",norm(D.refine_parent.body).includes("nongrowing_nine_cell (columnSum e n) n (by omega) ad zero rNine rLow6 rFar6"));
add("same-P-helper-call",norm(D.refine_parent.body).includes("nongrowing_nine_cell (columnSum d n) n (by omega) parentAd parentZero pNine (parentLow6.trans cOne) parentFar6"));
add("same-forward-map-directions",D.refine_parent.body.includes("(maps 6 (by omega)).symm.trans rEmission")&&D.refine_parent.body.includes("(parentMaps 6 (by omega)).symm.trans pEmission"));
add("outer-supplies-original-fields",norm(D.five_nine_ten_fifteen_nine_nine_neutral_cone_nine_of_history.body).includes("refine_parent (t-1) n c e d earlier ad maps zero low6 far6"));
add("actual-six-inputs",norm(D.actual_five_nine_ten_fifteen_nine_nine_neutral_cone_nine.header)==="(t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) : "+no+" t n d");
add("actual-reuses-pruned-same-inputs",D.actual_five_nine_ten_fifteen_nine_nine_neutral_cone_nine.body.includes("(actual_five_nine_ten_fifteen_nine_nine_neutral_cone_pruned t n d room can head)"));
for(const[n,r]of Object.entries(O.providers))add("literal-original:"+n,same(P.providers[n],r));
for(const[n,r]of Object.entries(O.pending_providers))add("literal-pending:"+n,same(P.pending_providers[n],r));
add("literal-parent-target",same(P.pending_providers[O.targets[0].module],O.targets[0]));
const records={...P.providers,...P.pending_providers,[T.module]:T},nodes=Object.keys(records),index=new Map(P.topological_order.map((n,i)=>[n,i])),edges=Object.entries(P.graph).flatMap(([n,ds])=>ds.filter(x=>x.startsWith("P196.")).map(x=>[n,x]));
add("closure-counts",Object.keys(P.providers).length===153&&Object.keys(P.pending_providers).length===25&&nodes.length===179&&P.node_count===179&&P.reachable_node_count===179);
add("literal-graph",Object.keys(P.graph).length===179&&nodes.every(n=>same(P.graph[n],records[n].imports)));
add("project-edge-count",edges.length===279&&P.project_import_edges===279);
add("topology",index.size===179&&nodes.every(n=>index.has(n))&&edges.every(([a,b])=>index.get(b)<index.get(a)));
const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const d of P.graph[n]??[])if(d.startsWith("P196."))visit(d);}visit(T.module);add("whole-reachability",seen.size===179&&nodes.every(n=>seen.has(n)));
add("source-only-no-object",P.status==="SOURCE_ONLY_UNCOMPILED"&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null);
add("no-execution",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0&&P.ref_actions===0);
return {schema:"P196_SAME_C1_A1_SEVENTH_NINE_AUTHOR_COMPARISON_V1",comparisons:checks.length,failed:checks.filter(x=>!x.pass).length,checks,lean:0,inverse_or_orbit_evaluations:0,qualification:"Source/API/retention/dependency consistency only. No native theorem acceptance."};
}
return authorCheckCOneNine;
