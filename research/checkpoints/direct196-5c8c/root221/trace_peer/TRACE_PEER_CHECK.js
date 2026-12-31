return (function(I,H){
const P=JSON.parse(I.plan),B=JSON.parse(I.original_three_plan),Q=JSON.parse(I.parent_peer),out=[],ns="Direct196Overflow.EighthBoundaryTrace.",t=P.targets[0],parent=P.pending_providers["P196.Direct196Overflow.EighthBoundaryLift"];
const norm=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"").replace(/\s+/g,"").trim(),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),check=(n,p)=>out.push({name:n,pass:!!p});
const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
const declarations=[...I.source.matchAll(/^(def|theorem)\s+([A-Za-z0-9_]+)/gm)].map((m,i,a)=>({kind:m[1],name:m[2],body:I.source.slice(m.index,a[i+1]?.index??I.source.indexOf("\n#print axioms",m.index))}));
const examples=[...I.full.matchAll(/^example\b/gm)].map((m,i,a)=>I.full.slice(m.index,a[i+1]?.index??I.full.indexOf("\n#print axioms",m.index)));
check("exact source e446",H.pin(I.source).git_blob==="e44680771ef84e9ac21ff60c273bb7a34bcef429");check("exact fullac16",H.pin(I.full).git_blob==="ac16a16ee372784ec39787fe0d48220575709d1d");check("exact imported3834",H.pin(I.imported).git_blob==="38341b36fe93c1d41621a6515bbf46951deafd8d");check("exact plan737a",H.pin(I.plan).git_blob==="737a4d8df5f9af1d7c46d9c1709b53e079cc5d8b");
check("target source tuple",eq(t.source,H.pin(I.source))&&eq(t.audit,H.pin(I.full))&&eq(t.imported_audit,H.pin(I.imported)));
check("target exact module/imports",t.module==="P196.Direct196Overflow.EighthBoundaryTrace"&&eq(imports(I.source),t.imports)&&eq(t.imports,["P196.Direct196Overflow.EighthBoundaryLift"]));
check("full imports onlytarget",eq(imports(I.full),[t.module]));check("imported imports onlytarget",eq(imports(I.imported),[t.module]));
check("four publictheorems two definitions",declarations.filter(x=>x.kind==="theorem").length===4&&declarations.filter(x=>x.kind==="def").length===2&&declarations.length===6);
check("six literal audits",examples.length===6&&t.full_literal_declarations===6&&t.full_theorem_count===4&&t.predicate_bodies===2);
check("literal declaration order",eq(declarations.map(x=>ns+x.name),t.query_names));
check("theorem endpoints exact",eq(declarations.filter(x=>x.kind==="theorem").map(x=>ns+x.name),t.theorem_endpoints));check("definition endpoints exact",eq(declarations.filter(x=>x.kind==="def").map(x=>ns+x.name),t.definition_endpoints));
const applies=[
"physical_trace_survives n q words z trace allowed permitted",
"physical_trace_empty_impossible n q words z trace allowed permitted empty",
"physical_trace_unrestricted_empty_impossible n q words z trace lastBound empty",
"three_step_empty_impossible n0 n1 n2 n3 q0 q1 q2 q3 room0 ad0 width0 maps0 room1 ad1 width1 maps1 room2 ad2 width2 maps2 lastBound empty"];
for(let i=0;i<4;i++){const d=declarations[i+2],e=examples[i+2],dh=d.body.slice(("theorem "+d.name).length,d.body.indexOf(":=")),eh=e.slice("example".length,e.indexOf(":="));check("complete literal public type "+d.name,norm(dh)===norm(eh));check("complete positional application "+d.name,norm(e.slice(e.indexOf(":=")+2))===norm(applies[i]));}
const expectedProp=`def propagate : List (List Nat) → List Nat → List Nat | [], allowed => allowed | [_], allowed => allowed | w :: v :: rest, allowed => (liftCandidates w v (propagate (v :: rest) allowed)).map Prod.fst`;
const expectedTrace=`def PhysicalTrace : Nat → (Nat → Nat) → List (List Nat) → (Nat → Nat) → Prop | _, q, [], z => q = z | n, q, w :: rest, z => 8 ≤ n ∧ Admissible n q ∧ ∃ (m : Nat) (r : Nat → Nat), nextWidth q n = m ∧ (∀ i, i < m → nextColumns q n i = r i) ∧ wordPrefix r 7 = w ∧ PhysicalTrace m r rest z`;
check("exact propagate recursion",norm(declarations[0].body)===norm(expectedProp));check("exact SAME physicaltrace definition",norm(declarations[1].body)===norm(expectedTrace));
const propAudit=`example : propagate = (fun words allowed => match words with | [] => allowed | [_] => allowed | w :: v :: rest => (liftCandidates w v (propagate (v :: rest) allowed)).map Prod.fst)`;
const traceAudit=`example : PhysicalTrace = (fun n q words z => match words with | [] => q = z | w :: rest => 8 ≤ n ∧ Admissible n q ∧ ∃ (m : Nat) (r : Nat → Nat), nextWidth q n = m ∧ (∀ i, i < m → nextColumns q n i = r i) ∧ wordPrefix r 7 = w ∧ PhysicalTrace m r rest z)`;
check("propagate literal audit RHS",norm(examples[0].slice(0,examples[0].indexOf(":=")))===norm(propAudit));check("PhysicalTrace literal audit RHS",norm(examples[1].slice(0,examples[1].indexOf(":=")))===norm(traceAudit));
const sourceQueries=[...I.source.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1].includes(".")?m[1]:ns+m[1]),fullQueries=[...I.full.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),importedQueries=[...I.imported.matchAll(/^#(check|print axioms) ([A-Za-z0-9_.]+)$/gm)].map(m=>[m[1],m[2]]);
check("source six exact axiom queries",eq(sourceQueries,t.query_names));check("full six exact axiom queries",eq(fullQueries,t.query_names));check("imported twelve exact ordered events",eq(importedQueries,t.query_names.flatMap(n=>[["check",n],["print axioms",n]])));check("plan6/0/12/6",eq(P.ordered_native_events,[6,0,12,6]));
check("no holes/unjustified axioms",![I.source,I.full,I.imported].some(s=>/\b(sorry|admit)\b|^\s*(?:axiom|constant)\b/m.test(s)));check("no known unsupported by_contra",!/\bby_contra\b/.test(I.source));
check("parent source exact",eq(parent.source,H.pin(I.parent_source))&&parent.source.git_blob==="24c2d96d2f94ab7010a120ce8f84b99c00ba695d");check("parent peer exact",eq(P.parents.step_peer,H.pin(I.parent_peer))&&Q.failed===0&&Q.status==="PASS_SOURCE_API_IDENTITY_REVIEW_ONLY");
for(const [k,v] of Object.entries({source:parent.source.git_blob,full:parent.audit.git_blob,imported:parent.imported_audit.git_blob,plan:P.parents.step_plan.git_blob}))check("parent peer binds "+k,Q.selected[k]===v);
check("parent and target remain uncompiled",parent.status==="SOURCE_ONLY_UNCOMPILED"&&parent.object===null&&t.status==="SOURCE_ONLY_UNCOMPILED"&&t.object===null);
const api=I.parent_source.slice(I.parent_source.indexOf("theorem actual_eighth_lift"),I.parent_source.indexOf(":= by",I.parent_source.indexOf("theorem actual_eighth_lift")));
check("parent application API exact",norm(api)===norm(`theorem actual_eighth_lift (n m : Nat) (q r : Nat → Nat) (allowed : List Nat) (room : 8≤n) (ad : Admissible n q) (width : nextWidth q n=m) (maps : ∀ i,i<m → nextColumns q n i=r i) (permitted : r 7 ∈ allowed) : (q 7,carry q (n-7)) ∈ liftCandidates (wordPrefix q 7) (wordPrefix r 7) allowed`));
check("induction generalizes same source row/width",I.source.includes("induction words generalizing n q with")&&I.source.includes("have next := ih m r tail"));
check("head substitution retained",I.source.includes("rw [← head]")&&I.source.includes("⟨(q 7, carry q (n-7)), lifted, rfl⟩"));
check("terminal explicitbound",I.source.includes("(lastBound : z 7 ≤ 18)")&&I.source.includes("(lastBound : q3 7 ≤ 18)"));
check("three exact full-step witnesses retained",["⟨room0, ad0, n1, q1, width0, maps0, rfl, ?_⟩","⟨room1, ad1, n2, q2, width1, maps1, rfl, ?_⟩","⟨room2, ad2, n3, q3, width2, maps2, rfl, ?_⟩"].every(x=>I.source.includes(x)));
check("standard not_mem_nil implicit element",I.lean_list.includes("@[simp] theorem not_mem_nil {a : α} : ¬ a ∈ [] := nofun"));check("standard mem_map witness API",I.lean_list.includes("b ∈ l.map f ↔ ∃ a, a ∈ l ∧ f a = b"));
check("minimal3 original1 pending1target",P.provider_count===3&&P.pending_provider_count===1&&P.target_count===1&&P.node_count===5&&P.reachable_node_count===5&&P.project_import_edges===4);
for(const [m,row] of Object.entries(P.providers))check("original provider literal "+m,eq(row,B.providers[m]));
const nodes=Object.keys(P.graph),top=P.topological_order;check("topological unique all5",top.length===5&&new Set(top).size===5&&eq([...top].sort(),[...nodes].sort()));
for(const [m,imps] of Object.entries(P.graph)){check("imports exact "+m,eq(imps,m===t.module?t.imports:m===parent.module?parent.imports:P.providers[m].imports));check("dependencies precede "+m,imps.every(i=>P.standard_roots.includes(i)||top.indexOf(i)<top.indexOf(m)&&top.includes(i)));}
check("project edge count recomputed",Object.values(P.graph).flat().filter(x=>!P.standard_roots.includes(x)).length===4);
check("no source inverse or orbit evaluation",!/\b(fastPrefixPredecessors|slowPrefixPredecessors|orbit196|native_decide)\b/.test(I.source));check("plan no native/provider actions",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0);
return {schema:"p196.eighth-boundary-trace-independent-source-api-peer.v1",status:out.every(x=>x.pass)?"PASS_SOURCE_API_IDENTITY_REVIEW_ONLY":"FAIL",checks:out.length,failed:out.filter(x=>!x.pass).length,comparisons:out,native_calls:0,provider_replays:0,inverse_evaluations:0,kernel_qualification:"Source/API peer only. Both target and exact EighthBoundaryLift parent remain SOURCE_ONLY_UNCOMPILED; no executable result is claimed."};})(I,H);
