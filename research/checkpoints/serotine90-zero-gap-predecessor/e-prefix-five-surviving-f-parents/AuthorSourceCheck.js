"use strict";
function observeEFiveParents436(input,U) {
 const body=r=>input.pool[input.roles[r]].body,data=r=>JSON.parse(body(r));
 const s=body("source"),a=body("audit"),p=body("parent_source"),r=body("rank_source"),m=data("map");
 const observations=[];
 function check(id,topic,f){try{observations.push({id,topic,pass:!!f()});}catch(e){observations.push({id,topic,pass:false,error:String(e&&e.message||e)});}}
 check("01","Selected identities and exact imports",()=>["source","audit"].every(k=>{
  const v=input.pool[input.roles[k]],z=U.rawIdentity(U.utf8Encode(v.body,33554432));
  return z.computed_git_blob===input.roles[k]&&z.bytes===v.bytes&&z.sha256===v.sha256;
 })&&s.startsWith("import P196.Direct196Nongrowth.EPrefixForcedGrowing\nimport P196.Direct196Nongrowth.FSixteenHighTailRankCertificate\n")&&
 a.startsWith("import "+m.module+"\n")&&!/\b(sorry|admit|native_decide)\b/.test(s));
 check("02","Literal full12 public and imported types",()=>m.arity===12&&m.ordered_binders.length===12&&
 s.includes("theorem "+m.endpoint+"\n    "+m.header+" :\n    "+m.result+" := by")&&
 a.includes("example\n    "+m.header+" :\n    "+m.result+" :=\n  "+m.endpoint+" "+m.ordered_binders.join(" "))&&
 a.includes("#print axioms "+m.module+"."+m.endpoint)&&
 (a.match(/^example\b/gm)||[]).length===1);
 check("03","Whole parent first and exact single full12 call",()=>p.includes(m.original_public.declaration)&&
 m.header===m.original_public.header.replace("(ht : 2 ≤ t)","(ht : 11 ≤ t)")&&
 m.result.startsWith("("+m.original_public.result+") ∧\n")&&
 s.includes("      "+m.parent_call.ordered_arguments.join(" "))&&
 (s.match(/EPrefixForcedGrowing\.e_prefix_forces_growing_predecessor/g)||[]).length===1&&
 s.includes("  refine ⟨hParent, ?_⟩")&&
 s.includes("⟨hM8, _, _, _, hF0, hF2, hF3, _, _, _, _, _, _, _, hFirst, hFourth⟩"));
 check("04","Exact SAME F-age full8 certificate application",()=>m.rank_call.arity===8&&
 s.includes("        "+m.rank_call.ordered_arguments.join(" "))&&
 (s.match(/FSixteenHighTailRankCertificate\.numeric_after_ten_no_high_tail/g)||[]).length===1&&
 r.includes("theorem numeric_after_ten_no_high_tail (n t : Nat) (hn : 0 < n) (ht : 10 ≤ t)")&&
 !/\b(canonical_exists|representation_next|fastPrefixPredecessors|prefixPredecessors)\b/.test(s));
 check("05","Both correlated phases and all five surviving rows",()=>m.surviving_cases.length===5&&
 m.result.includes(m.phases.seven+" ∧\n      "+m.phases.four_fifths)&&
 m.result.includes(m.phases.sixteen+" ∧\n      "+m.phases.nine_fifth)&&
 s.includes("  · exact Or.inl ⟨hSeven, hFourth⟩")&&
 s.includes("  · refine Or.inr ⟨hSixteen, ?_⟩")&&s.includes("    · exact hNine")&&
 m.surviving_cases.filter(x=>x.F1===7).length===4&&
 m.surviving_cases.filter(x=>x.F1===16&&x.E4===9&&x.F4===9&&x.lowF2===1&&x.backF1===1&&x.lowF5===0&&x.backF5===1).length===1);
 check("06","Three exact word memberships without inverse work",()=>body("prefix_provider").includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")&&
 r.includes("[[12,16,4,9,18], [12,16,4,9,14], [12,16,4,9,16]]")&&
 (s.match(/exact False\.elim \(hNo \(by/g)||[]).length===3&&
 m.forbidden_memberships.every(x=>s.includes("rw [hF0, hSixteen.1, hF2, hF3, "+x.source_projection+"]"))&&
 (s.match(/List\.mem_cons\.mpr/g)||[]).length===6);
 check("07","Single one-Nat age helper and inherited width",()=>s.includes("private theorem preceding_age (t : Nat) (ht : 11 ≤ t) :\n    2 ≤ t ∧ 10 ≤ t - 1 := by\n  omega")&&
 (s.match(/^private theorem /gm)||[]).length===1&&
 (s.match(/^  omega$/gm)||[]).length===1&&
 s.includes("have hM5 : 5 ≤ M := Nat.le_trans (by decide : 5 ≤ 8) hM8")&&
 !m.header.includes("Guard"));
 check("08","Complete construction and honest late closure",()=>{
  const v=data("inverse"),h=data("history"),b=data("bindings");
  return v.pairs.length===2&&Object.keys(v.pool).length===3&&v.pairs.every(x=>{
   const st=x.stages[0],z=v.pool[x.initial].body,y=v.pool[x.final].body;
   return x.stages.length===1&&z===""&&st.before===x.initial&&st.after===x.final&&
    st.forward[0].position===0&&st.forward[0].delete_text===""&&st.forward[0].insert_text===y&&
    st.reverse[0].position===0&&st.reverse[0].delete_text===y&&st.reverse[0].insert_text===""&&(y===s||y===a);
  })&&h.selected_changes_after_first.length===0&&h.source_comparison_invocations_before_intent===0&&
   h.operations.native===0&&h.operations.inverse===0&&h.operations.rank_computation===0&&
   b.late_parent_peer.source_unchanged===true&&b.late_parent_peer.groups===21&&
   input.roles.parent_peer_review===b.late_parent_peer.review&&input.source_comparison_invocations===0;
 });
 return {schema:"P196_E_FIVE_PARENTS_AUTHOR_SOURCE_OBSERVATIONS_V1",status:observations.every(x=>x.pass)?"PASS_SOURCE_API_ONLY":"SOURCE_OBSERVATION_FAILURE",observations,
 summary:{total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass).length},
 operations:{native:0,lean:0,inverse:0,rank_computation:0,ancestor_replay:0},
 qualification:"New source/interface composition observations only; no dependency proof or algorithm is invoked."};
}
