"use strict";
const checks=[],check=(id,p)=>checks.push({id,pass:Boolean(p)});
const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
const ok=x=>eq(H.pin(x.body),{bytes:x.pin.bytes,sha256:x.pin.sha256,git_blob:x.pin.git_blob});
for(const k of ["source","original_source","full","imported","plan","original_plan","correction","foundation","scalar_checker","scalar_result"])check("whole:"+k,ok(I[k]));
for(let i=0;i<I.parents.length;i++)check("whole-parent-plan:"+i,ok(I.parents[i]));
for(const [m,x]of Object.entries(I.api_sources))check("whole-API:"+m,ok(x));
const source=I.source.body,old=I.original_source.body,P=JSON.parse(I.plan.body),O=JSON.parse(I.original_plan.body),Q=I.parents.map(x=>JSON.parse(x.body)),target=P.targets[0],module=target.module;
const fixed=old.replace(/^(\s*)by_contra (nz|notOne)$/gm,(_,s,n)=>s+"apply Classical.byContradiction\n"+s+"intro "+n);
check("exact-two-tactic-corrections",(old.match(/\bby_contra\b/g)||[]).length===2&&fixed===source);
const inv=source.replace(/^(\s*)apply Classical\.byContradiction\n\1intro (nz|notOne)$/gm,(_,s,n)=>s+"by_contra "+n);
check("exact-source-inverse",inv===old);
check("no-selected-bare-by_contra",!/\bby_contra\b/.test(source));
const revert=JSON.parse(JSON.stringify(P));revert.targets[0].source=O.targets[0].source;check("only-target-source-plan-change",eq(revert,O));
for(const [k,p]of [["source",I.source.pin],["audit",I.full.pin],["imported_audit",I.imported.pin]])check("target-pin:"+k,eq(target[k],p));
check("source-imports",eq([...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),target.imports));
check("public-count2",target.full_theorem_count===2&&target.predicate_bodies===0&&(source.match(/^theorem /gm)||[]).length===2);
const names=target.theorem_endpoints,ns="Direct196Overflow.BFiveNineTenFifteenNineNongrowing.";
check("exact-namespace",source.includes("namespace "+ns.slice(0,-1))&&source.includes("end "+ns.slice(0,-1)));
const squash=s=>s.replace(/\s+/g," ").trim();
const declarations=[...source.matchAll(/^theorem\s+([A-Za-z0-9_]+)([\s\S]*?) := by/gm)];
const audits=[...I.full.body.matchAll(/^example([\s\S]*?) :=\s*\n\s*(\S+)[^\n]*\n/gm)];
check("full2-audits-found",audits.length===2&&declarations.length===2);
for(let i=0;i<2;i++){check("full-type-literal:"+i,squash(declarations[i][2])===squash(audits[i][1]));check("full-audit-calls-own-endpoint:"+i,audits[i][2]===ns+declarations[i][1]&&names[i]===ns+declarations[i][1]);}
const queries=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
check("no-source-query",queries(source).length===0);
check("full-query2",eq(queries(I.full.body),names));
check("separate-imported-query2",eq(queries(I.imported.body),names)&&I.imported.body.startsWith("import "+module+"\n"));
check("strict-headers-no-options-removed",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&!/\b(sorry|admit|native_decide|axiom)\b/.test(source));
check("same-current-public-entrance",declarations.every(d=>d[2].includes("(room : 5≤n)")&&d[2].includes("(can : Canonical (orbit 196 t) d n)")&&d[2].includes("[5,9,10,15,9]")));
check("width5-and6-reflections",source.includes("show n=5 ∨ n=6 by omega")&&source.includes("show n-1-0=4 by omega,q0,q4")&&source.includes("show n-1-2=3 by omega,q2,q3"));
check("growing-same-witness",source.includes("⟨e,K,canE,ad,next,maps,_upper,restriction⟩")&&source.includes("restriction one")&&source.includes("(t-1) K c z e roomK cbit zbit zc canE sourcePrefix"));
check("two-growing-cases-exhausted",source.includes("show c=0 ∨ c=1 by omega")&&source.includes("have z0 : z=0 := by omega")&&source.includes("[14,13,6,9,0]")&&source.includes("[14,13,6,18]"));
check("mode-width-no-localq-alias",source.includes("have zero : carry (columnSum e K) K=0")&&source.includes("have width : K=n := by simpa [nextWidth,zero] using next"));
check("only-one-earlier-witness-used",source.includes("⟨large,e,canE,ad,next,maps,zero⟩")&&source.includes("let q := columnSum e n")&&source.includes("⟨large,e,b,canE,ad,bbit,next,maps,zero,sourcePrefix,"));
check("neutral-nine-raw-cell-uses",source.includes("reuse5910159NGTen[ng_cell] q n 1 0 1 9")&&source.includes("reuse5910159NGTen[ng_cell] q n 4 a 0 9"));
check("non-nine-inverse-uses",source.includes("reuse5910159NGParent[ng_step] q n 0 0 0 5")&&source.includes("reuse5910159NGParent[ng_step] q n 2 a 1 10")&&source.includes("reuse5910159NGParent[ng_step] q n 3 1 a 15"));
check("second-neutral-correlation",source.includes("have ba : b≤a := by omega")&&source.includes("have far5 : carry q (n-5)=1-a := by omega"));
check("a0-original-small-cut",source.includes("[2,9,15,7,4]")&&source.includes("(t-1) n 4 e large (by decide) canE forbiddenPrefix"));
check("both-b-bits-retained",declarations[1][2].includes("∃ e b")&&declarations[1][2].includes("b<2")&&declarations[1][2].includes("[2,14,14,17,4+5*b]"));


check("qualified153-pending3-target1",Object.keys(P.providers).length===153&&Object.keys(P.pending_providers).length===3&&P.targets.length===1);
for(const [m,r]of Object.entries(P.providers)){
 const present=Q.filter(q=>Object.prototype.hasOwnProperty.call(q.providers,m));
 check("literal-provider:"+m,present.length>0&&present.every(q=>eq(q.providers[m],r)));
 check("literal-provider-graph:"+m,present.every(q=>eq(q.graph[m],P.graph[m])));
}
for(const q of Q){
 const t=q.targets[0],r=P.pending_providers[t.module];
 check("literal-pending-target:"+t.module,eq(t,r)&&r.object===null&&r.status==="SOURCE_ONLY_UNCOMPILED");
 check("literal-pending-graph:"+t.module,eq(q.graph[t.module],P.graph[t.module]));
 const b=I.api_sources[t.module].body;
 check("pending-header-imports:"+t.module,eq([...b.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]),r.imports));
}
check("qualified-parent0-subset148",Object.keys(Q[0].providers).length===148);
check("qualified-parent1-and2-each153",Object.keys(Q[1].providers).length===153&&Object.keys(Q[2].providers).length===153);
const nodes=Object.keys(P.graph),pos=new Map(P.topological_order.map((m,i)=>[m,i])),standard=new Set(P.standard_roots);
check("graph157-and-order",nodes.length===157&&P.node_count===157&&pos.size===157&&nodes.every(m=>pos.has(m)));
let edges=0,orderOK=true,missing=[];
for(const [m,deps]of Object.entries(P.graph))for(const d of deps){if(standard.has(d))continue;edges++;if(!pos.has(d))missing.push({m,d});else if(pos.get(d)>=pos.get(m))orderOK=false;}
check("project-edges240",edges===240&&P.project_import_edges===240);
check("topology-no-missing",orderOK&&missing.length===0);
check("target-graph-full-imports",eq(P.graph[module],target.imports));
const reachable=new Set();function walk(m){if(!P.graph[m]||reachable.has(m))return;reachable.add(m);for(const d of P.graph[m])walk(d);}walk(module);
const unused=nodes.filter(m=>!reachable.has(m));
check("reachable156-explicit",reachable.size===156&&P.reachable_node_count===156);
check("one-qualified-inherited-unused-row",eq(unused,["P196.Actual196FiveFamilyFinalFReuse"])&&Boolean(P.providers[unused[0]]));
check("minimum-closure-literal-reach",eq([...P.minimal_target_closures[module]].sort(),[...reachable].sort()));
for(const h of I.called_headers){
 const b=I.api_sources[h.module].body;
 check("exact-called-header:"+h.name,b.includes(h.header));
 check("called-source-pin:"+h.name,eq(h.source,I.api_sources[h.module].pin));
}
const parent=I.api_sources["P196.Direct196Overflow.BFiveNineTenFifteenFourSixth"].body,ten=I.api_sources["P196.Direct196Overflow.BTenEighteenZeroNineReturn"].body;
check("parent-private-namespace",parent.includes("namespace Direct196Overflow.BFiveNineTenFifteenFourSixth")&&parent.includes("private theorem ng_step"));
check("ten-private-namespace",ten.includes("namespace Direct196Overflow.BTenEighteenZeroNineReturn")&&ten.includes("private theorem ng_cell"));
check("NgCell-exact-original-equations",ten.includes("x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧")&&ten.includes("a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧")&&ten.includes("y + 10 * (a + hi) = 2 * x + lo + b"));
check("carry-bound-supplier",I.foundation.body.includes("theorem carry_bounded (q : Nat → Nat) (L : Nat)")&&I.foundation.body.includes("∀ i, i ≤ L → carry q i ≤ 1"));
check("width-definition-supplier",I.foundation.body.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
check("reflection-supplier",I.foundation.body.includes("(∀ i, i < L → q i = q (L - 1 - i))"));
check("small-cut-exact-own-width",parent.includes("(room : 7≤n) (small : v≤4)"));
const scalar=JSON.parse(I.scalar_result.body);
check("actual-new-local-cell-check5",scalar.passed===5&&scalar.failed===0&&scalar.profiles.length===3);
const portExpected="low1,aone,low3,by simpa [aone] using low4,rfl,\n    far1,far2,by simpa [aone] using far3,far4,by simpa [aone] using far5";
check("all10-exact-carry-port-bindings",source.includes(portExpected));
const correctedRecord=JSON.parse(I.correction.body).changes.find(r=>r.key==="Terminal5910159NGSource");
check("correction-selected-exact",eq(correctedRecord.original,I.original_source.pin)&&eq(correctedRecord.selected,I.source.pin)&&correctedRecord.substitutions===2);
check("native-unentered-provenance",P.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0&&I.qualifications.native===0);
const passed=checks.filter(c=>c.pass).length,failed=checks.length-passed;
return {schema:"p196.ng5910159.independent-peer-checks.v1",status:failed?"CHECKS_WITH_FINDINGS":"PASS_SOURCE_API_METADATA_CHECKS",passed,failed,checks,selected:{source:I.source.pin,full:I.full.pin,imported:I.imported.pin,plan:I.plan.pin},scalar_checks:{passed:scalar.passed,failed:scalar.failed,checker:I.scalar_checker.pin,result:I.scalar_result.pin},graph:{qualified153:true,pending:3,nodes:157,project_edges:240,reachable_nodes:156,qualified_retained_unused:unused},source_readiness_finding:{id:"NG5910159-TACTIC-01",status:"RESOLVED_EXACT_TWO_SITE_CORRECTION",native_failure:false},qualifications:{uncompiled:true,accepted_parent_proof_replay:0,old_graph_or_certificate_evaluation:0,native:0,reviewer_authored_F894:true,parent_component_independence_not_claimed:true}};
