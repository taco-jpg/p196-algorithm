function reviewTwoPrefixesForcedGrowing(I,U) {
  const observations=[];
  const record=(id,ok,detail)=>observations.push({id,pass:!!ok,detail});
  const get=r=>I.pool[I.roles[r]].body;
  const source=get("source"),audit=get("audit"),map=JSON.parse(get("operand_map"));
  let byteError=null;try { for(const [sha,v] of Object.entries(I.pool)) {
    const got=U.rawIdentity(U.utf8Encode(v.body));U.assertIdentity(got,v.record,sha);
    if(got.computed_git_blob!==sha)throw Error("pool key mismatch "+sha);
  }} catch(e){byteError=String(e);}
  record("whole-direct-input",byteError===null,{whole_bodies:Object.keys(I.pool).length,error:byteError});
  record("selected-fixed-pair",I.selected.source.computed_git_blob==="4fd935c178b93b202c543ae17c65ea1bd73014d8"&&I.selected.audit.computed_git_blob==="61c73dcf24ba19f3eb6e74afe594f1cebe31923a",{source:I.selected.source,audit:I.selected.audit});
  const signature="theorem "+map.endpoint+"\n"+map.literal_header+" :\n"+map.literal_result+" := by";
  const auditSignature="example\n"+map.literal_header+" :\n"+map.literal_result+" :=";
  record("full12-type-and-audit",source.includes(signature)&&audit.includes(auditSignature)&&map.full_arguments===12&&map.ordered_arguments.join(",")==="n,t,hn,ht,c,b,M,K,hc,hb,hM,hWord",map.ordered_arguments);
  record("full12-application-and-queries",audit.includes(map.module+"."+map.endpoint+"\n    n t hn ht c b M K hc hb hM hWord")&&audit.includes("#print axioms "+map.module+"."+map.endpoint)&&source.includes("#print axioms "+map.endpoint),"One complete imported application and both axiom queries.");
  const pub=source.slice(source.indexOf(signature)+signature.length,source.indexOf("#print axioms "+map.endpoint));
  record("bounded-new-proof-scope",!(/\b(?:omega|induction|native_decide|sorry|admit)\b/.test(pub))&&(source.match(/private theorem /g)||[]).length===5,"Public solver/induction zero; five private helpers; no generated finite row proof.");
  record("same-canonical-clock-and-map",source.includes("rw [clock_succ t ht]")&&source.includes("have hbStep : Canonical (step (orbit n (t - 1))) b K := hbBefore")&&source.includes("(hrep i (by rw [hw]; exact hi)).symm.trans")&&source.includes("(hcols i (by rw [hw]; exact hi))")&&source.includes("representation_next (orbit n (t - 1)) c q M hc"),"Exact supplied canonical c,b; no canonical_exists or alternate realization.");
  record("saved-rows-and-rank1-exits",source.includes("FourthEarlierPrefixPhaseExitCertificate.exact_root_predecessors")&&source.includes("FiveEarlierCyclePhaseExitCertificate.exact_root_predecessors")&&source.includes("have hr0 := (List.cons.inj hRanks).1")&&source.includes("have hr1 := (List.cons.inj (List.cons.inj hRanks).2).1")&&(source.match(/False\.elim \(rank_one_impossible/g)||[]).length===3&&source.includes("n hn (t - 1) c M 1 hc hM hr"),"Three exact imported rank1 branches, actual age t-1, no inverse/rank recomputation.");
  record("bounded-prefix-and-growth",source.includes("actual_mem_prefixPredecessors q M 5 hq (by decide) hM5")&&source.includes("OverflowNormalizationNine.outer_large_overflow q M hq")&&source.includes("have hK : K = M + 1 := hw.symm.trans")&&source.includes("hMap i (Nat.lt_of_lt_of_le hi hMK)"),"M>=6 supports five-index actual prefix; C0=14 supplies growth; full map is restricted only for the reused phase theorem.");
  record("correlated-growing-rows",source.includes("wordPrefix q 5 = [14,2,9,9,14] ∧ wordPrefix k 5 = [5,7,12,9,4]")&&source.includes("wordPrefix q 5 = [14,2,9,9,9] ∧ wordPrefix k 5 = [5,7,12,9,9]")&&source.includes("Or.inl ⟨hb4,hc4⟩")&&source.includes("Or.inr ⟨hb4,hc4⟩"),"The child and predecessor alternatives remain correlated on the same functions.");
  record("exact-phase-and-seam-applications",source.includes("q k M hq hkNext hM4 hc0 hc1 hc2 hc3 hb1 hb2 hb3 hShort")&&source.includes("q k M hq hkNext hM4 hc0 hc1 hc2 hc3 hb0 hb1 hb2 hb3 hShort hOutNext")&&source.includes("(congrArg (fun w => backCarry k w 3) hK).trans hPhase.2.2.2")&&source.includes("(congrArg (fun w => nextColumns k w 3) hK).symm.trans hOut"),"Exact full14 and full16 calls, width equality transport, and low/reflected projections.");
  record("direct-api-provider-bindings",get("canonical_provider").includes("theorem canonical_columns_agree (n : Nat) (d e : Nat → Nat) (L W : Nat)")&&get("actual_prefix").includes("theorem actual_mem_prefixPredecessors (q : Nat → Nat) (L k : Nat)")&&get("rank_transport").includes("theorem numeric_time_le_rank (tree : RankTree)")&&get("foundation").includes("theorem outer_large_overflow (q : Nat → Nat) (L : Nat)")&&get("carry_phase_source").includes("theorem growing_fourteen_child_back_zero")&&get("carry_phase_source").includes("theorem repeated_cycle_seam_impossible"),"Whole direct suppliers are held; accepted ray receipt is included without execution.");
  const V=JSON.parse(get("inverse"));let inverseOK=V.pairs===2&&V.stages_count===2&&V.positions===2&&Object.keys(V.bodies).length===3;
  for(const st of V.stages){const before=V.bodies[st.before].body,after=V.bodies[st.after].body,p=st.span;
    inverseOK=inverseOK&&before.slice(p.start,p.start+p.from.length)===p.from&&before.slice(0,p.start)+p.to+before.slice(p.start+p.from.length)===after&&after.slice(p.start,p.start+p.to.length)===p.to&&after.slice(0,p.start)+p.from+after.slice(p.start+p.to.length)===before;
  }
  record("complete-two-way-creation",inverseOK,{pairs:V.pairs,stages:V.stages_count,positions:V.positions,bodies:Object.keys(V.bodies).length});
  return {status:observations.every(x=>x.pass)?"PASS":"FAIL",observations,total:observations.length,passed:observations.filter(x=>x.pass).length,failed:observations.filter(x=>!x.pass),new_comparison_invocations:1,ancestor_or_native_replay:0};
}