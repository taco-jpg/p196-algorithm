// Author source/metadata checks only; no Lean, tree or orbit computation.
const checks=[];const need=(name,p)=>checks.push({name,pass:p===true});
const S=F["BFwdW3LateEightExclusions.lean.txt"],A=F["BFwdW3LateEightExclusions.full1.audit.lean.txt"];
const P=JSON.parse(F["dependency_plan.json"]),O=JSON.parse(F["reference/parent_provider_plan.json"]),API=JSON.parse(F["API.json"]),Q=JSON.parse(F["reference/original_static_lookup.json"]);
need("source pin",H.pin(S).git_blob===P.target.source.git_blob);need("audit pin",H.pin(A).git_blob===P.target.audit.git_blob);
need("one direct accepted import",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Direct196Overflow.ForwardPrefix"]));
need("complete public theorem type",S.includes(API.public_theorems[0].complete_type_verbatim+" := by"));
need("single public theorem",S.split("\n").filter(x=>/^theorem /.test(x)).length===1);
need("no public predicate definition",!/^def /m.test(S));
need("no unsafe proof construct",!/\b(sorry|admit|axiom|native_decide)\b/.test(S));
need("qualified existing coverage call",S.includes("(_root_.Direct196Overflow.ForwardPrefix.late_prefix_mem t L d hcan ht).2"));
need("same-row Mem contradiction",S.includes("have hm' := hm\n    unfold Agent124.Forward.Mem at hm'\n    rw [h, hn] at hm'\n    exact Bool.false_ne_true hm'"));
need("explicit100 guard",S.includes("(ht : 100 ≤ t)")&&A.includes("100 ≤ t →"));
need("same canonical row",S.includes("(hcan : Canonical (orbit 196 t) d L)")&&A.includes("Canonical (orbit 196 t) d L →"));
const heads=[[11,14,2],[11,14,11],[5,17,0],[5,17,5],[2,18,10],[2,18,12],[1,9,5],[1,9,6]];
need("static report exact8",JSON.stringify(Q.queries.map(x=>x.head))===JSON.stringify(heads));need("original reports absent",Q.queries.every(x=>x.present===false));
for(const h of heads){const l="["+h.join(",")+"]";need("lookup "+l,S.includes("(wordCode "+l+") = none"));need("source conclusion "+l,S.includes("wordPrefix (columnSum d L) 3 ≠ "+l));need("audit conclusion "+l,A.includes("wordPrefix (columnSum d L) 3 ≠ "+l));}
need("only8 finite lookups",S.includes("refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel")&&(S.match(/decide \+kernel/g)||[]).length===1);
need("one full audit",A.split("\n").filter(x=>x.startsWith("#check ")).length===1);
need("one source endpoint",S.split("\n").filter(x=>x.startsWith("#print axioms ")).length===1);
need("one audit endpoint",A.includes("#print axioms "+API.axiom_endpoints[0]));
need("26 whole provider records literal",JSON.stringify(P.providers)===JSON.stringify(O.providers));
need("26accepted zero pending",P.accepted_provider_count===26&&P.pending_provider_count===0&&Object.keys(P.providers).length===26);
need("no old consumer dependency",!Object.hasOwn(P.graph,O.target.module));
let edges=0;for(const [m,ds]of Object.entries(P.graph))for(const d of ds)if(d.startsWith("P196.")){edges++;need("closed "+m+" -> "+d,Object.hasOwn(P.graph,d));}
const seen=new Set();function walk(m){if(seen.has(m))return;seen.add(m);for(const d of P.graph[m])if(d.startsWith("P196."))walk(d);}walk(P.target.module);
need("minimal27 nodes",seen.size===27&&Object.keys(P.graph).length===27&&P.node_count===27);need("42 project import edges",edges===42&&P.project_import_edges===42);
const pos=Object.fromEntries(P.topological_order.map((m,i)=>[m,i]));for(const [m,ds]of Object.entries(P.graph))for(const d of ds)if(d.startsWith("P196."))need("topology "+d+" -> "+m,pos[d]<pos[m]);
need("source-only status",P.status==="SOURCE_ONLY_UNCOMPILED"&&API.status==="SOURCE_ONLY_UNCOMPILED");need("raw receipt gap preserved",P.provenance_packet.raw_original_receipt_bodies_obtained===false);
return{schema:"p196.late8-author-checks.v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,native_actions:0,lookup_evaluations:0,table_recomputation:0,orbit_recomputation:0,object_reads:0,proof_replay:0,ref_mutations:0};