function(I,H){
const out=[],check=(name,pass)=>out.push({name,pass:!!pass}),normal=x=>Array.isArray(x)?x.map(normal):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,normal(x[k])])):x,eq=(a,b)=>JSON.stringify(normal(a))===JSON.stringify(normal(b)),ws=s=>s.replace(/\s+/g," ").trim();
const F=I.files,j=k=>JSON.parse(F[k].body),S=F.Source.body,A=F.Full.body,M=F.Imported.body,P=j("Plan"),T=P.targets[0],D=j("Data"),B=j("Basis"),Raw=j("Raw"),ns="Direct196Overflow.COneAOnePhysicalCompletions",mod="P196."+ns;
for(const[k,v]of Object.entries(F))check("whole_pin:"+k,eq(H.pin(v.body),v.pin));
check("literal_selected_source_pin",eq(T.source,F.Source.pin));check("literal_full_pin",eq(T.audit,F.Full.pin));check("literal_imported_pin",eq(T.imported_audit,F.Imported.pin));
check("single_target_and_status",P.targets.length===1&&T.module===mod&&T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null&&P.status==="SOURCE_ONLY_UNCOMPILED");
const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
check("source_import_exact",eq(imports(S),T.imports)&&eq(T.imports,["P196.Agent104P620Witness.ActualPrefix"]));
check("audit_imports",eq(imports(A),[mod])&&eq(imports(M),[mod]));
check("zero_pending_providers",P.pending_provider_count===0&&Object.keys(P.pending_providers).length===0);
check("original_three_provider_keys",P.provider_count===3&&eq(Object.keys(P.providers).sort(),Object.keys(B.providers).sort()));
for(const[k,v]of Object.entries(P.providers)){check("literal_original_provider_row:"+k,eq(v,B.providers[k]));check("provider_graph:"+k,eq(P.graph[k],v.imports));}
check("target_graph",eq(P.graph[mod],T.imports));check("four_nodes_three_project_edges",P.node_count===4&&P.reachable_node_count===4&&Object.keys(P.graph).length===4&&Object.values(P.graph).reduce((n,x)=>n+x.filter(k=>P.graph[k]).length,0)===3&&P.project_import_edges===3);
const seen=new Set();let topo=true;for(const k of P.topological_order){for(const v of P.graph[k]||[])if(P.graph[v]&&!seen.has(v))topo=false;seen.add(k);}check("topological_order_and_reachability",topo&&seen.size===4&&seen.has(mod));
check("source_no_holes_unsafe_or_assumed_axioms",!(/\b(sorry|admit|native_decide|unsafe|axiom|by_contra)\b/.test(S.replace(/\/\-[\s\S]*?\-\//g,""))));
check("original_admissible_next_type",F.Foundation.body.includes("theorem admissible_next (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :\n    Admissible (nextWidth q L) (nextColumns q L)"));
check("original_admissible_conditions",F.Foundation.body.includes("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
check("original_carry_equation",F.Foundation.body.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
check("original_prefix_definition",F.ActualPrefix.body.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
const defs=T.contracts.filter(x=>x.kind==="definition"),thms=T.contracts.filter(x=>x.kind==="theorem");
check("six_defs_two_theorems",defs.length===6&&thms.length===2&&T.full_theorem_count===2&&T.predicate_bodies===6&&T.full_literal_declarations===8);
check("eight_full_examples",(A.match(/^example\b/gm)||[]).length===8);
for(const c of defs){const short=c.name.split(".").at(-1),binder=c.header.slice(0,c.header.lastIndexOf(":")).trim();check("literal_definition_source:"+short,ws(S).includes(ws("def "+short+" "+c.header+" := "+c.body)));check("literal_definition_full:"+short,ws(A).includes(ws("example "+binder+" : "+c.name+" "+c.arguments+" = "+c.body+" := rfl")));}
for(const c of thms){const short=c.name.split(".").at(-1);check("literal_public_statement_source:"+short,ws(S).includes(ws("theorem "+short+" "+c.header+" := by")));check("literal_public_statement_full:"+short,ws(A).includes(ws("example "+c.header+" := "+c.name+" "+c.arguments)));check("no_actual196_claim:"+short,!/orbit196|Canonical|Lychrel196\.orbit/.test(c.header));}
const queries=T.query_names;check("contracts_match_query_order",eq(T.contracts.map(x=>x.name),queries));check("source_axioms_order",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(m=>ns+"."+m[1]),queries));check("full_axioms_order",eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),queries));check("imported_checks_order",eq([...M.matchAll(/^#check (.+)$/gm)].map(m=>m[1]),queries));check("imported_axioms_order",eq([...M.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),queries));check("exact_events",eq(P.ordered_native_events,[8,0,16,8])&&queries.length===8);
check("finite_universal_domains",S.includes("have checked : ∀ v : Fin 5,")&&S.includes("(∀ i : Fin 28,gRow v i.val≤18)")&&S.includes("(∀ i : Fin 28,gRow v i.val=gRow v (28-1-i.val))")&&S.includes("exact checked variant"));
check("ordinary_kernel_finite_obligations",(S.match(/decide \+kernel/g)||[]).length===2&&!S.includes("native_decide"));
check("finite_center_reduction",S.includes("· intro i hi center\n      omega")&&S.includes("refine ⟨by decide,positive,?_,?_,?_⟩"));
check("successive_original_admissible_next",(S.match(/have ad[RPC] := admissible_next/g)||[]).length===3&&S.includes("rw [gWidth] at adR")&&S.includes("rw [rWidth] at adP")&&S.includes("rw [pWidth] at adC"));
check("full_maps_definitionally_equal",S.includes("(fun _ _ => rfl),(fun _ _ => rfl),(fun _ _ => rfl)")&&thms[0].header.includes("(∀ i,i<29 → nextColumns (gRow variant) 28 i=rRow variant i)")&&thms[0].header.includes("(∀ i,i<29 → nextColumns (rRow variant) 29 i=pRow variant i)")&&thms[0].header.includes("(∀ i,i<29 → nextColumns (pRow variant) 29 i=currentRow variant i)"));
const literal=defs.find(x=>x.name.endsWith(".growWord")).body.match(/\[[0-9,]+\]/g).map(x=>JSON.parse(x));
check("five_literal_G_rows",literal.length===5&&D.results.length===5);check("five_eighth_values",eq(D.results.map(x=>x.value),[1,2,3,4,9])&&defs.find(x=>x.name.endsWith(".eighthValue")).body==="[1,2,3,4,9].getD variant.val 0");
check("saved_raw_slice_source",D.saved_raw_slice===F.Raw.pin.git_blob&&P.parents.saved_raw_slice===F.Raw.pin.git_blob&&D.inverse_rows_regenerated===0&&eq(Raw.row.word,[1,7,7,8,14,14,9]));
/* Only the five supplied literal witnesses are evaluated by the original carry/output
equations. No completion DP, state expansion, inverse row, orbit or old proof is run. */
function step(q){const n=q.length,c=[0],d=[];for(let i=0;i<n;i++){const u=q[i]+c[i];d.push(u%10);c.push(Math.floor(u/10));}if(c[n]!==0)d.push(c[n]);const r=d.map((v,i)=>v+d[d.length-1-i]);return{row:r,carry:c,width:d.length};}
for(let i=0;i<5;i++){
 const d=D.results[i],g=literal[i];check("literal_data_G:"+i,eq(g,d.G)&&d.K===28);check("G_full_admissibility_data:"+i,g.length===28&&g[0]>0&&g.every((x,k)=>x<=18&&x===g[27-k]));
 check("original_raw_seed_identity:"+i,eq(g.slice(0,7),Raw.row.all[d.raw_index]));
 const r=step(g),p=step(r.row),cur=step(p.row);
 check("three_actual_widths:"+i,r.width===29&&p.width===29&&cur.width===29);
 check("whole_R_map:"+i,eq(r.row,d.R));check("whole_P_map:"+i,eq(p.row,d.P));check("whole_current_map:"+i,eq(cur.row,d.C));
 check("same_three_heads:"+i,eq(r.row.slice(0,7),[1,7,7,8,14,14,9])&&eq(p.row.slice(0,7),[2,14,14,17,9,9,9])&&eq(cur.row.slice(0,7),[5,9,10,15,9,9,9]));
 check("same_R_cut7:"+i,p.carry[7]===1&&p.carry[22]===0);check("same_P_cut7:"+i,cur.carry[7]===1&&cur.carry[22]===0);
 check("actual_eighth_value:"+i,r.row[7]===d.value);
 for(const[name,row]of [["R",r.row],["P",p.row],["current",cur.row]])check("derived_whole_admissible_data:"+i+":"+name,row.length===29&&row[0]>0&&row.every((x,k)=>x<=18&&x===row[28-k])&&row[14]%2===0);
}
check("case9_pair_then_exit",eq(D.results[4].R.slice(7,10),[9,9,1])&&ws(thms[1].header)===ws(": rRow ⟨4,by decide⟩ 7=9 ∧ rRow ⟨4,by decide⟩ 8=9 ∧ rRow ⟨4,by decide⟩ 9=1"));
check("explicit_scope_no_orbit_membership",S.includes("They do NOT assert membership in the actual196 orbit.")&&P.scope.includes("No actual196 orbit-membership")&&j("AuthorPacket").qualification.includes("not actual196 orbit membership"));
return{schema:"p196.physical-completions-distinct-source-api-checks.v1",status:out.every(x=>x.pass)?"PASS_SOURCE_API_ONLY_UNCOMPILED":"FAIL",passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,checks:out,verification_scope:{literal_supplied_G_witnesses:5,primitive_successor_evaluations:15,completion_searches:0,inverse_evaluations:0,orbit_evaluations:0,Lean_or_checker_calls:0,provider_replays:0}};
}