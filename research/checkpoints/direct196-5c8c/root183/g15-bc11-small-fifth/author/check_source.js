const checks=[];
function check(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
for(const k of ["source","full","imported","plan","contract","parent_plan"]){check("pin/"+k,eq(PIN(I[k].body),I[k].pin));}
for(const [m,v]of Object.entries(I.references)){check("reference-pin/"+m,eq(PIN(v.body),v.pin));}
const P=JSON.parse(I.plan.body),B=JSON.parse(I.parent_plan.body),C=JSON.parse(I.contract.body);
const source=I.source.body,full=I.full.body,imported=I.imported.body,T=P.targets[0],M=T.module,NS="Direct196Overflow.BTwoOneElevenThreeSmallFifth";
check("source-only-status",P.status==="SOURCE_ONLY_UNCOMPILED"&&C.status==="SOURCE_ONLY_UNCOMPILED"&&!C.native_enabled&&C.target_object===null);
check("literal-provider-count",Object.keys(P.providers).length===124&&Object.keys(B.providers).length===124);
for(const [m,v]of Object.entries(B.providers))check("literal-provider/"+m,eq(P.providers[m],v));
for(const [m,v]of Object.entries(B.pending_providers))check("literal-pending/"+m,eq(P.pending_providers[m],v));
for(const v of B.targets)check("literal-parent-now-pending/"+v.module,eq(P.pending_providers[v.module],v));
check("pending-count",Object.keys(P.pending_providers).length===2&&P.pending_provider_count===2);
check("pending-uncompiled",Object.values(P.pending_providers).every(x=>x.object===null&&x.status==="SOURCE_ONLY_UNCOMPILED"));
for(const [m,ds]of Object.entries(B.graph))check("literal-old-edges/"+m,eq(P.graph[m],ds));
const imports=[...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
check("target-imports",eq(imports,T.imports)&&eq(P.graph[M],imports));
check("target-three-pins",eq(T.source,I.source.pin)&&eq(T.audit,I.full.pin)&&eq(T.imported_audit,I.imported.pin));
check("target-declarations",T.full_theorems===2&&T.predicate_bodies===1&&T.theorem_endpoints.length===2&&T.definition_endpoints.length===1);
check("contract-pins",eq(C.source,I.source.pin)&&eq(C.full,I.full.pin)&&eq(C.imported,I.imported.pin)&&eq(C.plan,I.plan.pin));
const roots=new Set(P.standard_roots),seen=new Set(),active=new Set(),order=[],missing=[],cycles=[];
function visit(m){if(roots.has(m)||seen.has(m))return;if(active.has(m)){cycles.push(m);return;}if(!P.graph[m]){missing.push(m);return;}active.add(m);for(const d of P.graph[m])visit(d);active.delete(m);seen.add(m);order.push(m);}
visit(M);check("graph-closed-acyclic",missing.length===0&&cycles.length===0);
check("graph-counts",Object.keys(P.graph).length===127&&seen.size===127&&P.node_count===127&&P.reachable_node_count===127);
check("graph-order",eq(P.topological_order,order)&&eq(P.minimal_target_closures[M],order));
const edges=Object.values(P.graph).reduce((n,ds)=>n+ds.filter(d=>!roots.has(d)).length,0);check("graph-edges",edges===196&&P.project_import_edges===196);
const qs=b=>[...b.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
const endpoints=[...T.theorem_endpoints,...T.definition_endpoints];
check("exact-queries",eq(qs(source),[])&&eq(qs(imported),endpoints)&&eq(qs(full),endpoints)&&eq(C.query_counts,[0,0,3,3]));
const noComments=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no-proof-escape",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(noComments));
check("explicit-elaboration-options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
check("literal-history-predicate",source.includes(I.definition.body)&&full.includes(I.definition.body+" := Iff.rfl"));
check("actual-context-consumed",source.includes("reuse2113History[previous_context] t n d (by omega) can"));
check("actual-head-one-consumed",source.includes("actual_head_one_growing_predecessor\n      t n d positive (by omega) can first"));
check("neutral-nine-not-inverted",source.includes("have notNine : q 4≠9")&&source.includes("q K 4 1 0 v ad"));
check("explicit-zero-quotient",source.includes("carry q 5=(q 4+1)/10 := lowEq")&&source.includes("Nat.div_eq_of_lt strict4"));
check("ng-lower-actual-predecessor",source.includes("(t-1) K (q 4) e roomK canE source"));
check("growing-minus-one-final-port",source.includes("q K 4 2 (carry q (K-3)) ad")&&source.includes("one,source,low4one,low5,far4,far5"));
check("source-small-premise",source.includes("(room : 6≤n) (small : v≤1)")&&source.includes("wordPrefix (columnSum d n) 5=[2,1,11,3,v]"));
check("same-actual-clock-and-map",I.definition.body.includes("Canonical (orbit 196 (t-1)) e K")&&I.definition.body.includes("∀ i,i<n → nextColumns (columnSum e K) K i=columnSum d n i"));
check("derived-width-six",I.definition.body.includes("6≤K ∧ K+1=n")&&source.includes("have notFive : K≠5"));
check("forced-one-and-head",I.definition.body.startsWith("v=1 ∧")&&I.definition.body.includes("5=[11,9,1,11,9]"));
for(const h of I.called_headers){check("whole-call-header/"+h.name,I.references[h.module].body.includes(h.header)&&eq(PIN(h.header),h.pin));const row=P.providers[h.module]||P.pending_providers[h.module];check("call-source-authority/"+h.name,!!row&&row.source.git_blob===I.references[h.module].pin.git_blob);}
return {schema:"p196-two-one-eleven-three-small-fifth-actual-source-checks-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scope:"Actual V8 source/custody/graph observations only. Lean, official replay, imported audit and full audit NOT_RUN; no source theorem is established.",native_actions:0,accepted_provider_replays:0,object_acquisitions:0};