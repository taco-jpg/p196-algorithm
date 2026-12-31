return function Checker(I,R,H){
 const out=[],ck=(name,pass)=>out.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),J=JSON.parse;
 for(const[k,p]of Object.entries(R.files))ck("exact_input:"+k,eq(H.pin(I[k]),p));
 const S=I.Source,F=I.Full,A=I.Imported,P=J(I.Plan),Q=J(I.HistoryPlan),U=J(I.UniformPlan),T=P.targets[0],ct=T.contracts[0],name="Direct196Overflow.COneAOneActualFourNines.actual_live_parent_four_nines";
 const header=S.match(/^theorem actual_live_parent_four_nines([\s\S]*?) := by/m);
 const old=I.History.match(/^theorem actual_ten_fifteen_one_live_parents([\s\S]*?) := by/m);
 ck("selected_source_and_audits",eq(T.source,H.pin(S))&&eq(T.audit,H.pin(F))&&eq(T.imported_audit,H.pin(A)));
 ck("one_public_theorem",eq([...S.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),["actual_live_parent_four_nines"])&&!/^def /m.test(S));
 ck("whole_public_type_literal",header&&norm(header[1])===norm(ct.header));
 ck("whole_full_audit_literal",norm(F.slice(F.indexOf("example "),F.indexOf("#print axioms")))===norm("example "+ct.header+" := "+ct.name+" "+ct.arguments));
 ck("full_axiom_query",F.endsWith("#print axioms "+name+"\n"));
 ck("imported_exact_check_axiom",A==="import P196.Direct196Overflow.COneAOneActualFourNines\n#check "+name+"\n#print axioms "+name+"\n");
 ck("exact_endpoint_metadata",ct.name===name&&ct.kind==="theorem"&&eq(T.query_names,[name])&&eq(T.theorem_endpoints,[name])&&eq(T.definition_endpoints,[])&&T.full_theorem_count===1&&T.predicate_bodies===0&&T.full_literal_declarations===1);
 ck("events_one_zero_two_one",eq(P.ordered_native_events,[1,0,2,1])&&(S.match(/^#print axioms /gm)||[]).length===1&&(A.match(/^#(check|print axioms) /gm)||[]).length===2);
 ck("exact_imports",eq([...S.matchAll(/^import (\S+)/gm)].map(x=>x[1]),T.imports)&&eq(T.imports,["P196.Direct196Overflow.COneAOneLiveParentActual","P196.Direct196Overflow.COneAOneTwoGrowthFourNines"]));
 ck("no_holes_or_extra_axioms",!/\b(sorry|admit|native_decide|by_contra)\b/.test(S)&&!/^axiom\s/m.test(S));
 const HN=norm(header[1]),ON=norm(old[1]),oldTail=ON.slice(ON.indexOf("∃ ")),newTail=HN.slice(HN.indexOf("∃ "));
 ck("complete_prior_existential_retained",newTail.startsWith(oldTail+" ∧ "));
 ck("original_actual_G_premise_retained",HN.includes("(can : Canonical (orbit 196 t) d n)")&&HN.includes("(head : wordPrefix (columnSum d n) 7=[10,15,1,16,16,7,11])"));
 ck("derived_width_clock_retained",HN.includes(": 14≤n ∧ 21≤t ∧"));
 ck("five_canonical_rows_retained",(newTail.match(/Canonical \(orbit 196 \(t-[1-5]\)\)/g)||[]).length===5);
 ck("five_nextWidth_maps_retained",(newTail.match(/nextWidth /g)||[]).length===5&&(newTail.match(/∀ i,i</g)||[]).length===5);
 ck("same_supplied_future_functions",HN.startsWith("(t n : Nat) (d r p current : Nat → Nat)")&&HN.includes("(adR : Admissible (n+1) r) (adP : Admissible (n+1) p)"));
 ck("same_three_future_maps",HN.includes("(mapG : ∀ i,i<n+1 → nextColumns (columnSum d n) n i=r i)")&&HN.includes("(mapR : ∀ i,i<n+1 → nextColumns r (n+1) i=p i)")&&HN.includes("(mapP : ∀ i,i<n+1 → nextColumns p (n+1) i=current i)"));
 ck("same_NG_modes_and_cut",HN.includes("(zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)")&&HN.includes("(cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9)"));
 ck("exact_three_new_R_and_four_P_nines",HN.includes("r 8=9 ∧ r 9=9 ∧ r 10=9 ∧ p 7=9 ∧ p 8=9 ∧ p 9=9 ∧ p 10=9 ∧ OneZeroCut (n+1) 11 r p"));
 ck("exact_new_history_cells",newTail.includes("columnSum a A 7=3 ∧ columnSum a A 8=11 ∧ 7≤columnSum a A 9 ∧ columnSum a A 9≤9 ∧ carry (columnSum a A) 9=1 ∧ carry (columnSum a A) (A-9)=0 ∧ columnSum d n 7=7 ∧ columnSum d n 8=2 ∧ (columnSum b B 7=3 ∨ columnSum b B 7=12) ∧ (columnSum b B 8=8 ∨ columnSum b B 8=17)"));
 ck("no_fifth_or_global_claim",!HN.includes("r 11=9")&&!HN.includes("p 11=9")&&!HN.includes(": False")&&!HN.includes("∀ t"));
 ck("old_history_called_once",(S.match(/actual_ten_fifteen_one_live_parents t n d can head/g)||[]).length===1);
 const witnessNames="canA,canB,canC,canE,canF,nextA,nextB,nextC,nextE,nextF, mapA,mapB,mapC,mapE,mapF,headA,live,zeroA,exactA,oneB,exactB,lowA,farA";
 ck("obtain_full_old_witness_order",norm(S).includes("obtain ⟨room,clock,a,A,b,B,c,C,e,E,f,F, "+witnessNames+"⟩ := actual_ten_fifteen_one_live_parents t n d can head"));
 ck("final_refine_same_witness_order",norm(S).includes("a,A,b,B,c,C,e,E,f,F, "+witnessNames+", hSeven,hEight,hLower,hUpper,hLowNine,?_,gSeven,gEight,jSeven,jEight⟩"));
 ck("width_reconciliation_from_existing_equalities",S.includes("have widthG : B+1=n := by omega")&&S.includes("have widthR : B+2=n+1 := by omega"));
 ck("previous_J_derived_from_all_three_live_heads",S.includes("simp only [LiveParentHeads,List.mem_cons,List.mem_singleton] at alternatives")&&S.includes("rcases alternatives with choice | choice | choice")&&S.includes("all_goals exact congrArg (fun w : List Nat => w.getD 6 0) choice"));
 ck("finite_live_heads_exact",norm(I.Finite).includes("def LiveParentHeads : List (List Nat) := [[14,2,8,9,8,5,0], [14,11,17,18,8,14,0], [14,11,17,18,17,5,0]]"));
 ck("G_outer_and_previous_from_same_head",S.includes("have firstG : columnSum d n 0=10 :=")&&S.includes("have previousG : columnSum d n 6=11 :=")&&S.includes("congrArg (fun w : List Nat => w.getD 0 0) head")&&S.includes("congrArg (fun w : List Nat => w.getD 6 0) head"));
 ck("same_three_canonical_admissibility_instances",S.includes("have adG := canonical_admissible _ _ _ can")&&S.includes("have adA := canonical_admissible _ _ _ canA")&&S.includes("have adB := canonical_admissible _ _ _ canB"));
 ck("original_admissibility_API",I.Foundation.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L) := by"));
 ck("original_overflow_API",I.Foundation.includes("theorem outer_large_overflow (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1 := by"));
 ck("G_growth_derived_not_assumed",S.includes("have growingG := OverflowNormalizationNine.outer_large_overflow\n    (columnSum d n) n adG (by omega)")&&!HN.includes("(growingG"));
 for(const [label,body]of Object.entries({
  mapsB:"have mapsB : ∀ i,i<B+1 → nextColumns (columnSum b B) B i=columnSum a A i := by intro i inside exact mapB i (by omega)",
  mapsA:"have mapsA : ∀ i,i<B+1 → nextColumns (columnSum a A) (B+1) i=columnSum d n i := by intro i inside simpa only [exactB] using mapA i (by omega)",
  mapsG:"have mapsG : ∀ i,i<B+2 → nextColumns (columnSum d n) (B+1) i=r i := by intro i inside simpa only [widthG] using mapG i (by omega)",
  mapsR:"have mapsR : ∀ i,i<B+2 → nextColumns r (B+2) i=p i := by intro i inside simpa only [widthR] using mapR i (by omega)",
  mapsP:"have mapsP : ∀ i,i<B+2 → nextColumns p (B+2) i=current i := by intro i inside simpa only [widthR] using mapP i (by omega)"
 }))ck("same_full_map_transport:"+label,norm(S).includes(body));
 ck("uniform_exact_SAME_instantiation",norm(S).includes("have four := two_growth_four_nines B 7 (columnSum b B) (columnSum a A) (columnSum d n) r p current"));
 ck("uniform_exact_all_arguments",norm(S).includes("(by decide) (by omega) adB (by simpa only [exactB] using adA) (by simpa only [widthG] using adG) (by simpa only [widthR] using adR) (by simpa only [widthR] using adP) oneB (by simpa only [exactB] using zeroA) (by simpa only [widthG] using growingG) (by simpa only [widthR] using zeroR) (by simpa only [widthR] using zeroP) mapsB mapsA mapsG mapsR mapsP previousB lowA (by simpa only [exactB] using farA) previousG (by simpa only [widthR] using cut) nine"));
 ck("uniform_output_exact_order",norm(S).includes("⟨rEight,rNine,rTen,pSeven,pEight,pNine,pTen,cutEleven, hSeven,hEight,gSeven,gEight,hLower,hUpper,hLowNine,hFarNine,jSeven,jEight⟩"));
 ck("last_cut_and_far_width_rewrites",S.includes("simpa only [widthR] using cutEleven")&&S.includes("simpa only [exactB] using hFarNine"));
 for(const[m,row]of Object.entries(Q.providers))ck("literal_history_qualified:"+m,eq(P.providers[m],row));
 for(const[m,row]of Object.entries(U.providers))ck("literal_uniform_qualified:"+m,eq(P.providers[m],row));
 const merged=new Set([...Object.keys(Q.providers),...Object.keys(U.providers)]);
 ck("qualified_exact_union85",merged.size===85&&Object.keys(P.providers).length===85&&Object.keys(P.providers).every(m=>merged.has(m)));
 const expectedPending={...Q.pending_providers,...U.pending_providers,[Q.targets[0].module]:Q.targets[0],[U.targets[0].module]:U.targets[0]};
 ck("pending_exact_union5",Object.keys(expectedPending).length===5&&eq(Object.keys(expectedPending).sort(),Object.keys(P.pending_providers).sort()));
 const coreKeys=["module","imports","source","audit","imported_audit","theorem_endpoints","definition_endpoints","query_names","full_theorem_count","predicate_bodies","full_literal_declarations","contracts","status","object"];
 for(const[m,row]of Object.entries(expectedPending))for(const k of coreKeys)ck("pending_literal:"+m+":"+k,eq(P.pending_providers[m][k],row[k]));
 const rows={...P.providers,...P.pending_providers,...Object.fromEntries(P.targets.map(x=>[x.module,x]))},roots=new Set(P.standard_roots);
 ck("row_node_counts91",Object.keys(rows).length===91&&P.node_count===91&&P.target_count===1&&P.provider_count===85&&P.pending_provider_count===5&&P.original_provider_count===83&&P.accepted_new_provider_count===2);
 ck("graph_matches_all_project_imports",Object.keys(P.graph).length===91&&Object.entries(rows).every(([m,r])=>eq(P.graph[m],r.imports)));
 ck("all_import_nodes_present",Object.values(rows).every(r=>r.imports.every(m=>roots.has(m)||rows[m])));
 const edges=Object.values(P.graph).reduce((n,a)=>n+a.filter(m=>!roots.has(m)).length,0);
 ck("edge_count157",edges===157&&P.project_import_edges===157);
 const reached=new Set(),visit=m=>{if(roots.has(m)||reached.has(m))return;reached.add(m);for(const p of P.graph[m]||[])visit(p);};visit(T.module);
 ck("all91_reachable",reached.size===91&&P.reachable_node_count===91);
 const ord=new Map(P.topological_order.map((m,i)=>[m,i]));
 ck("complete_acyclic_order",ord.size===91&&Object.keys(rows).every(m=>ord.has(m))&&Object.entries(P.graph).every(([m,ps])=>ps.every(x=>roots.has(x)||ord.get(x)<ord.get(m))));
 ck("no_unrelated_paired_actual_parent",!Object.keys(rows).some(m=>m.includes("ActualPairedNine"))&&!T.imports.some(m=>m.includes("ActualPaired")));
 ck("exact_parent_source_bindings",eq(P.parents.actual_G,H.pin(I.History))&&eq(P.parents.uniform_physical,H.pin(I.Uniform)));
 ck("closed_history_peer_reused",J(I.HistoryPeer).source.git_blob===H.pin(I.History).git_blob&&J(I.HistoryPeer).failed===0);
 ck("closed_uniform_peer_reused",J(I.UniformPeer).selected.source.git_blob===H.pin(I.Uniform).git_blob&&J(I.UniformPeer).failed===0);
 ck("all_pending_objects_absent",Object.values(P.pending_providers).every(r=>r.object===null&&r.status==="SOURCE_ONLY_UNCOMPILED"));
 ck("target_source_only",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null&&P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0);
 return {schema:"p196.actual-four-nines-distinct-peer-result.v1",status:out.every(x=>x.pass)?"PASS_SOURCE_API_REVIEW_ONLY":"FAIL_REVIEW_CHECKS",passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass).length,checks:out,native_calls:0,provider_replays:0,inverse_evaluations:0,scalar_enumerations:0,qualification:"Static text/API/identity checks only; full SAME history and uniform attachment manually reviewed. No compiler/checker acceptance inferred."};
};