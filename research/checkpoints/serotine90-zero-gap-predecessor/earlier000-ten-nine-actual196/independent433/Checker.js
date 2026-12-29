function reviewCanonical000433(input,U,D,A) {
  const checks=[];
  const norm=s=>s.replace(/\s+/g," ").trim();
  const compact=s=>s.replace(/\s+/g,"");
  const byKey=Object.fromEntries(input.artifacts.map(x=>[x.key,x]));
  const authorInput=JSON.parse(byKey.Actual000AuthorInput.body);
  const direct=Object.fromEntries(authorInput.direct_bodies.map(x=>[x.record.git_blob||x.record.computed_git_blob,x]));
  const source=direct[input.selected.source.computed_git_blob].body;
  const audit=direct[input.selected.audit.computed_git_blob].body;
  const first=JSON.parse(byKey.Actual000First.body);
  const manual=JSON.parse(byKey.Actual000PeerManual.body);
  const map=JSON.parse(byKey.Actual000PeerMap.body);
  const low=D(source,"positive_age_one_six_third_lower_bound");
  const main=D(source,"actual196000_ten_nine_third_profiles");
  const note=(name,run)=>{try{const detail=run();checks.push({name,pass:detail===true||detail?.pass===true,detail:detail===true?undefined:detail});}catch(e){checks.push({name,pass:false,error:String(e)});}};
  note("Whole selected/API/artifact identities plus unchanged FirstComplete",()=>{
    for(const item of [...input.artifacts,...authorInput.direct_bodies]){
      const id=U.rawIdentity(U.utf8Encode(item.body,33554432));
      U.assertIdentity(id,item.record,item.key);
    }
    return first.source_text===source && first.audit_text===audit
      && source===authorInput.source && audit===authorInput.audit
      && direct[map.roles.physical].body===authorInput.physical_source;
  });
  note("Exact full8/full15 caller domains without an added occurrence premise",()=>{
    const h8="(t L : Nat) (p : Nat → Nat) (ht : 1 ≤ t) (hp : Canonical (orbit 196 t) p L) (hL : 3 ≤ L) (h0 : columnSum p L 0 = 1) (h1 : columnSum p L 1 = 6)";
    const h15="(T L W : Nat) (p g : Nat → Nat) (hT : 7 ≤ T) (hp : Canonical (orbit 196 (T - 6)) p L) (hg : Canonical (orbit 196 (T - 3)) g W) (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 1) (hcU : carry (columnSum p L) L = 0) (hcV : carry (nextColumns (columnSum p L) L) L = 0) (hcR : carry (nextColumns (nextColumns (columnSum p L) L) L) L = 0) (hG : columnSum g W 0 = 10) (hG1 : columnSum g W 1 = 9)";
    return norm(low.header)===h8 && norm(main.header)===h15
      && low.args.join(" ")==="t L p ht hp hL h0 h1"
      && main.args.join(" ")==="T L W p g hT hp hg hL hu0 hcU hcV hcR hG hG1"
      && norm(low.result)==="4 ≤ columnSum p L 2";
  });
  note("Both complete imported audits retain all lets and ordered full applications",()=>{
    const audits=A(audit),decls=[low,main];
    return audits.length===2 && audits.every((a,i)=>
      compact(a.header)===compact(decls[i].header) &&
      compact(a.result)===compact(decls[i].result) &&
      norm(a.proof)===decls[i].name+" "+decls[i].args.join(" "));
  });
  note("Twelve exact API calls bind whole provider statements to SAME operands",()=>{
    return map.calls.length===12 && map.calls.every(c=>{
      const provider=D(direct[map.roles[c.role]].body,c.provider);
      return provider.type===c.provider_type &&
        provider.args.join(" ")===c.provider_arguments.join(" ") &&
        norm(D(source,c.caller).proof).includes(c.call);
    });
  });
  note("Whole physical result plus exact actual refinement is retained",()=>{
    const physical=D(direct[map.roles.physical].body,"physical000_ten_nine_third_profiles").result;
    const occurrences=physical.split("let g := nextColumns r L").length-1;
    const transported=physical.replaceAll("let g := nextColumns r L","let g := columnSum g W");
    const final="(let v := nextColumns u L let r := nextColumns v L u 1 = 6 ∧ u 2 = 4 ∧ ((v 2 = 8 ∧ carry u (L - 3) = 0 ∧ r 2 = 17 + carry v (L - 3) ∧ columnSum g W 2 = 14 + 2 * carry v (L - 3) + carry r (L - 3)) ∨ (v 2 = 9 ∧ carry u (L - 3) = 1 ∧ carry v (L - 3) = 0 ∧ r 2 = 9 ∧ carry r (L - 3) = 1 ∧ columnSum g W 2 = 9)) ∧ (columnSum g W 2 = 9 ∨ columnSum g W 2 = 14 ∨ columnSum g W 2 = 15 ∨ columnSum g W 2 = 16 ∨ columnSum g W 2 = 17))";
    const expected="let u := columnSum p L W = L ∧ (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧ ("+transported+") ∧ "+final;
    return occurrences===2 && compact(main.result)===compact(expected);
  });
  note("Positive-age proof uses exact width, clock, growth, and delayed third bound",()=>{
    const proof=norm(low.proof);
    return [
      "have hK : 3 ≤ K := parent_width (t - 1) K hLower",
      "change orbit 196 (t - 1 + 1) = orbit 196 t",
      "rw [previous_clock t ht]",
      "he hp hm).mpr ⟨hL, h0, h1, rfl⟩",
      "have hc : carry q K = 1 := binary_nonzero (carry q K) hBound hNotFlat",
      "have hThird : nextColumns q K 2 = columnSum p L 2 := hPrefix.2.2.2",
      "rw [hThird] at hEmission",
      "exact delayed_lower ((q 2 + carry q 2) % 10) (extended q K (K - 2)) (columnSum p L 2) hDelay hEmission"
    ].every(x=>proof.includes(x));
  });
  note("Three-step SAME transport keeps active domains, map direction, and positive refinement",()=>{
    const proof=norm(main.proof);
    return [
      "iterPairs000 u L hcU hcV hcR",
      "rw [hIter] at hd hm",
      "rw [← LychrelCertificates.orbit_add, earlier_clock T hT]",
      "have hiL : i < L := by simpa only [hWidth] using hi",
      "exact (hm i hiL).symm.trans (hSame i hiL)",
      "have hW : 3 ≤ W := by simpa only [hWidth] using hL",
      "have hResolved := hPhysical.2.2.2 hNotTwo hNotThree",
      "rw [hMap 0 hZeroW, hMap 1 hOneW, hMap 2 hTwoW] at hPhysical",
      "rw [hMap 2 hTwoW] at hResolved",
      "refine ⟨hWidth.symm, ?_, hPhysical, hU1, hResolved⟩"
    ].every(x=>proof.includes(x));
  });
  note("All fourteen helper types are assessed; public proof has no solver or hole",()=>{
    const helpers=[...source.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
    const counts=helpers.map(n=>{
      const h=D(source,n).header;let count=0;
      for(const m of h.matchAll(/\(([^():]+)\s*:\s*Nat\s*\)/g))count+=m[1].trim().split(/\s+/).length;
      return count;
    });
    const clean=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    return helpers.length===14 && manual.helper_assessments.length===14
      && helpers.every(n=>manual.helper_assessments.some(x=>x.name===n && x.type===D(source,n).type))
      && Math.max(...counts)===3
      && !/\b(?:omega|aesop|decide|native_decide|simp_all)\b/.test(low.proof+" "+main.proof)
      && !/\b(?:sorry|admit)\b/.test(clean)
      && !/^\s*(?:axiom|constant)\b/m.test(clean)
      && manual.manual_topics.length===15;
  });
  note("Interrupted author UNKNOWN, recovery9/9, adjacent authorship, and zero replay preserved",()=>{
    const h=JSON.parse(byKey.Actual000AuthorHistory.body);
    const c=JSON.parse(byKey.Actual000AuthorChecks.body);
    return h.interrupted_observer_outcome==="UNKNOWN" && h.recovery_invocations===1
      && h.selected_source_changed===false && h.selected_audit_changed===false
      && c.checks.length===9 && c.checks.every(x=>x.pass===true)
      && input.history.pre_environment_peer.artifacts_saved===0
      && input.history.pre_environment_peer.comparison_invocations===0
      && input.history.current_comparison_invocations_at_freeze===0
      && manual.provenance.reviewer===433 && manual.provenance.wholly_uninvolved===false
      && input.prohibitions.native===0 && input.prohibitions.author_provider_ancestor_replay===0;
  });
  return {schema:"p196.canonical000.independent433.checks.v1",
    status:checks.every(x=>x.pass)?"PASS_SOURCE_API_OBSERVATIONS_ONLY":"FAIL_SOURCE_API_OBSERVATIONS",
    invocation:1,checks,passed:checks.filter(x=>x.pass).length,total:checks.length,
    failed:checks.filter(x=>!x.pass),native:0,author_provider_ancestor_replay:0,
    inverse_rank_scalar_search:0,selected_source_changed:false,selected_audit_changed:false};
}