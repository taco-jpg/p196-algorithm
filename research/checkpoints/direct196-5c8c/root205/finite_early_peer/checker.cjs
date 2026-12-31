module.exports = function review(I) {
"use strict";
const H = new Function(I.utilities.hash.body)();
const checks=[];
const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const norm=s=>s.replace(/\s+/g," ").trim();
const imports=s=>Array.from(s.matchAll(/^import ([^\s]+)$/gm),m=>m[1]);
const queries=s=>Array.from(s.matchAll(/^#print axioms ([^\s]+)$/gm),m=>m[1]);
const s=I.selected.source.body,f=I.selected.full.body,a=I.selected.imported.body;
const P=JSON.parse(I.selected.plan.body),C=JSON.parse(I.parents.closure.plan.body),E=JSON.parse(I.parents.early.plan.body);
const target=P.targets[0],name="Direct196Overflow.BActualFiniteEarlyExclusion.actual_finite_early_backward_closed_exclusion";
const namespace="Direct196Overflow.BActualFiniteEarlyExclusion";
for(const [label,record] of Object.entries(I.selected))check("whole selected "+label,eq(H.pin(record.body),record.pin));
for(const [label,parent] of Object.entries(I.parents))for(const [key,value] of Object.entries(parent))
 check("whole retained "+label+"/"+key,eq(H.pin(value.body),value.pin));
check("exact selected module",target.module==="P196."+namespace);
check("exact imports",eq(imports(s),["Lean","P196.Direct196Overflow.BActualBackwardClosedExclusion","P196.Direct196Overflow.BActualEarlyPrefix"])&&eq(target.imports,imports(s)));
check("one public theorem",Array.from(s.matchAll(/^theorem /gm)).length===1);
check("no new finite certificate or private proof",!/^private |:= by decide|native_decide|sorry|axiom /m.test(s));
check("source status",s.includes("SOURCE_ONLY_UNCOMPILED")&&target.status==="SOURCE_ONLY_UNCOMPILED"&&target.object===null);
for(const [label,body] of [["source",s],["full",f],["imported",a]])
 check("exact one query "+label,eq(queries(body),[name]));
check("stage query contract",eq(target.source_stage_query_contract,[1,0,1,1]));
check("declared full/predicate counts",target.full_theorem_count===1&&target.predicate_bodies===0);
const start=s.indexOf("theorem actual_finite_early_backward_closed_exclusion");
const header=s.slice(start+"theorem actual_finite_early_backward_closed_exclusion".length,s.indexOf(" := by",start)).trim();
check("entire source header matches selected contract",header===target.contracts[0].header);
const example=f.slice(f.indexOf("example ")+"example ".length,f.indexOf(" :=\n")).trim();
check("entire literal full audit header",header===example);
check("audit exact argument order",f.includes(name+" bad excluded k atLeastThree atMostTwentyEight selected closed early t n d can room member"));
check("full and imported audit modules",eq(imports(f),[target.module])&&eq(imports(a),[target.module]));
for(const opened of ["BActualBackwardClosedExclusion","BActualEarlyPrefix"])
 check("audit/source namespace "+opened,s.includes("open _root_.Direct196Overflow."+opened)&&f.includes("open _root_.Direct196Overflow."+opened));
check("source/full/imported target pins",eq(target.source,I.selected.source.pin)&&eq(target.audit,I.selected.full.pin)&&eq(target.imported_audit,I.selected.imported.pin));
check("finite early premise retains exact width guard",header.includes("(early : ∀ ix : Fin 100, k≤earlyPrefixWidth ix →\n      selected (earlyPrefix k ix) → False)"));
check("arbitrary selected predicate retained",header.includes("(selected : List Nat → Prop)"));
check("all-clock excluded premise retained",header.includes("(excluded : ∀ (s W : Nat) (e : Nat → Nat),\n      Canonical (orbit 196 s) e W →"));
check("closed relation keeps same p/q orientation",header.includes("(closed : ∀ p q, selected p → LongCompatible p q →\n      q.take 3∉bad → selected q)"));
check("same original k range",header.includes("(k : Nat) (atLeastThree : 3≤k) (atMostTwentyEight : k≤28)"));
check("same current canonical/room/member",header.endsWith("(can : Canonical (orbit 196 t) d n)\n    (room : k≤n)\n    (member : selected (wordPrefix (columnSum d n) k)) : False"));
const expectedProof="apply actual_backward_closed_exclusion bad excluded k atLeastThree\n    atMostTwentyEight selected closed ?_ t n d can room member\n  intro s W e before canE roomE selectedE\n  obtain ⟨width,same⟩ := actual_early_prefix_data k s W e before canE roomE\n  rw [same] at selectedE\n  exact early ⟨s,before⟩ (by omega) selectedE";
const proof=s.slice(s.indexOf(" := by",start)+7,s.indexOf("\nend "+namespace)).trim();
check("complete composition proof is the six-step expected bridge",norm(proof)===norm(expectedProof));
check("retained closure API exact early arity",I.parents.closure.source.body.includes("(early : ∀ (s W : Nat) (e : Nat → Nat), s<100 →\n      Canonical (orbit 196 s) e W → k≤W →"));
check("retained early bridge returns width and same prefix",I.parents.early.source.body.includes("W=earlyPrefixWidth ⟨t,earlier⟩ ∧\n      wordPrefix (columnSum d W) k=earlyPrefix k ⟨t,earlier⟩"));
const merged={...C.providers};
let overlaps=0,conflicts=[];
for(const [m,row] of Object.entries(E.providers)){if(m in merged){overlaps++;if(!eq(row,merged[m]))conflicts.push(m);}else merged[m]=row;}
check("exact parent counts 83 and 27",Object.keys(C.providers).length===83&&Object.keys(E.providers).length===27);
check("26 shared rows no conflicts",overlaps===26&&conflicts.length===0,conflicts);
check("exact84 union key set",eq(Object.keys(P.providers).sort(),Object.keys(merged).sort()));
for(const [m,row] of Object.entries(merged))check("literal inherited row "+m,eq(P.providers[m],row));
check("two pending target rows retain all parent fields",Object.keys(P.pending_providers).length===2&&eq(P.pending_providers[C.targets[0].module],C.targets[0])&&eq(P.pending_providers[E.targets[0].module],E.targets[0]));
check("counts 84+2+1",P.provider_count===84&&P.pending_provider_count===2&&P.target_count===1&&P.node_count===87);
const rows={...P.providers,...P.pending_providers,[target.module]:target},standards=new Set(P.standard_roots);
check("standard roots unchanged",eq(P.standard_roots,["Lean","Std"]));
check("graph exact node keys",eq(Object.keys(P.graph).sort(),Object.keys(rows).sort()));
let edges=0,missing=[];
for(const [m,row] of Object.entries(rows)){const exact=row.imports||[];if(!eq(P.graph[m],exact))missing.push(m);for(const x of P.graph[m]||[])if(!standards.has(x)){edges++;if(!(x in rows))missing.push(m+" -> "+x);}}
check("all literal import edges/no missing project source",missing.length===0,missing);
check("150 project edges",edges===150&&P.project_import_edges===150);
const seen=new Set(),active=new Set();let cycle=false;
function visit(m){if(standards.has(m))return;if(active.has(m)){cycle=true;return;}if(seen.has(m))return;active.add(m);for(const x of P.graph[m]||[])visit(x);active.delete(m);seen.add(m);}
visit(target.module);
check("all87 reachable and acyclic",!cycle&&seen.size===87&&P.reachable_node_count===87);
check("topological exact node set",eq(P.topological_order.slice().sort(),Object.keys(rows).sort()));
const position=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));
check("topological dependency order",Object.entries(P.graph).every(([m,es])=>es.every(x=>standards.has(x)||position[x]<position[m])));
check("no native/provider/object action metadata",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0);
return {schema:"p196-finite-early-closure-distinct-review-result-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Static whole-source/API/literal metadata checks only. No Lean, kernel certificate, orbit, predecessor enumeration, provider proof or native replay performed."};
};
