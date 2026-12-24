function reviewForward010a(input) {
  const checks = [];
  const add = (name, ok, detail) => { checks.push({name,pass:Boolean(ok),detail}); if(!ok) throw Error(name); };
  const {source,audit,rawHeader,canonicalHeader,module,foundation,prefix}=input;
  add("exact_one_direct_import", source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction");
  add("exact_two_public_endpoints", (source.match(/^theorem /gm)||[]).length===2);
  add("raw_public_type_verbatim",source.includes(rawHeader+" := by"));
  add("canonical_public_type_verbatim",source.includes(canonicalHeader+" := by"));
  add("raw_imported_type_fully_spelled",audit.includes(rawHeader.replace("theorem six_step_third_alignment","example")));
  add("canonical_imported_type_fully_spelled",audit.includes(canonicalHeader.replace("theorem canonical_six_step_third_alignment","example")));
  add("two_actual_axiom_queries", (audit.match(/^#print axioms /gm)||[]).length===2 && audit.includes("#print axioms "+module+".six_step_third_alignment") && audit.includes("#print axioms "+module+".canonical_six_step_third_alignment"));
  add("no_proof_holes_or_custom_axioms",!/\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b/.test(source));
  add("no_unbounded_heartbeat", !/maxHeartbeats\s+0\b/.test(source+audit));
  add("source_has_complete_bodies",source.includes("six_step_third_alignment seed L ha hL hc hh hthird") && source.includes("exact ⟨hSV.1, hv2, hr2, hu2, ht2, hp2, hq2⟩"));
  for (const name of ["folded_carry_transition","folded_emission_no_overflow","folded_emission_overflow","folded_delay_update","carry_bounded","iterPairs_representation","iterPairs_admissible","carry_congr_upto","canonical_admissible"]) {
    add("actual_foundation_API_"+name,new RegExp("\\btheorem "+name+"\\b").test(foundation));
  }
  add("actual_prefix_API_canonical_columns_agree",prefix.includes("theorem canonical_columns_agree"));
  add("no_pending_support_import",!source.split("\n").filter(x=>x.startsWith("import ")).some(x=>/OuterSevenFour|OuterThreeTwelve|FourthIncoming/.test(x)));
  add("canonical_rows_are_same_orbit", [...Array(6)].every((_,i)=>canonicalHeader.includes("(orbit n "+(i+1)+")")));
  add("explicit_initial_width",rawHeader.includes("(hL : 3 ≤ L)") && canonicalHeader.includes("(hL : 3 ≤ L)"));
  add("support_remains_explicit",rawHeader.includes("(hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)") && canonicalHeader.includes("columnSum s L 2 = 17 ∨ columnSum s L 2 = 18"));
  add("six_actual_clock_bits",rawHeader.includes("([0, 1, 0, 1, 0, 0] : List Nat)"));
  add("all_seven_head_pairs",rawHeader.includes("([7, 14, 5, 11, 2, 5, 11] : List Nat)") && rawHeader.includes("([4, 8, 13, 7, 9, 9, 9] : List Nat)"));
  add("no_first_hit_or_future_clock_in_public_types",!/\b(?:Palindrome|FirstHit|196|1000)\b/.test(rawHeader+canonicalHeader));
  add("canonical_widths_keep_seven_inputs",canonicalHeader.includes("(L A B C D E W : Nat)"));
  add("canonical_all_six_carries_transported",["hcS","hvCarry.trans hcV","hrCarry.trans hcR","huCarry.trans hcU","htCarry.trans hcT","hpCarry.trans hcP"].every(x=>source.includes(x)));
  add("canonical_width_proofs_use_equalities",["hvW","hrW","huW","htW","hpW","hqW"].every(x=>source.includes("rw [← "+x+"]")));
  add("same_iterPairs_only",!source.includes("Classical.choose")&&!source.includes("valid_word_realizable"));
  const scalar = {};
  scalar.nongrowth74 = [];
  for (const x of [9,17,18]) for(const z3 of [0,1]) {
    const z2=Math.floor((x+z3)/10);
    const emittedSecond=4+(4+z2)%10;
    if(z2<=1 && emittedSecond===8) {
      const third=x%10+(x+z3)%10;
      scalar.nongrowth74.push({inputThird:x,highCut3:z3,highCut2:z2,outputSecond:emittedSecond,outputThird:third});
      add("74_actual_cut_case_"+x+"_"+z3,x===9&&z3===0&&third===18);
    }
  }
  add("74_support_not_vacuous",scalar.nongrowth74.length===1);
  scalar.growth148=[];
  for(const z3 of [0,1]) {
    const z2=Math.floor((18+z3)/10);
    const third=18%10+(8+z2)%10;
    scalar.growth148.push({highCut3:z3,highCut2:z2,outputThird:third});
    add("148_delayed_case_"+z3,z2===1&&third===17);
  }
  scalar.nongrowth513=[];
  for(const z3 of [0,1]) {
    const third=(17+1)%10+(17+z3)%10;
    scalar.nongrowth513.push({highCut3:z3,outputThird:third});
    add("513_case_"+z3,third===15||third===16);
  }
  scalar.growth117=[];
  for(const x of [15,16]) for(const z3 of [0,1]) {
    const z2=Math.floor((x+z3)/10);
    const third=x%10+(7+z2)%10;
    scalar.growth117.push({inputThird:x,highCut3:z3,highCut2:z2,outputThird:third});
    add("117_delayed_case_"+x+"_"+z3,z2===1&&third+2===x);
  }
  scalar.nongrowth29=[];
  for(const x of [13,14]) for(const z3 of [0,1]) {
    const third=x%10+(x+z3)%10;
    scalar.nongrowth29.push({inputThird:x,highCut3:z3,outputThird:third});
    add("29_bound_case_"+x+"_"+z3,third+19<=2*x);
  }
  scalar.nongrowth59=[];
  for(let x=0;x<=18;x++) for(const z3 of [0,1]) {
    const z2=Math.floor((x+z3)/10), z1=Math.floor((9+z2)/10);
    const outer=5+(5+z1)%10;
    if(z2<=1&&z1<=1&&outer===11){
      const third=x%10+(x+z3)%10;
      scalar.nongrowth59.push({inputThird:x,highCut3:z3,highCut2:z2,highCut1:z1,outputOuter:outer,outputThird:third});
      add("59_outer11_case_"+x+"_"+z3,x>=9&&(x!==9||third===9));
    }
  }
  scalar.linkedConclusion=[];
  for(const row of scalar.nongrowth29) for(const last of scalar.nongrowth59) {
    if(row.outputThird===last.inputThird) scalar.linkedConclusion.push({uThird:row.inputThird+2,tThird:row.inputThird,pThird:last.inputThird,qThird:last.outputThird});
  }
  add("linked_conclusion_is_unique",scalar.linkedConclusion.length===1 && JSON.stringify(scalar.linkedConclusion[0])===JSON.stringify({uThird:16,tThird:14,pThird:9,qThird:9}));
  const fifteen=scalar.nongrowth29.filter(x=>x.inputThird===13).map(x=>x.outputThird);
  add("fifteen_obstruction_actual_bounds",JSON.stringify(fifteen)==="[6,7]" && scalar.nongrowth59.every(x=>x.inputThird>=9));
  return {
    status:"SOURCE_CONTRACT_AND_LOCAL_ARITHMETIC_PASS_NATIVE_PENDING",
    checks_passed:checks.length,checks,
    scope:"Local constant-modulus arithmetic sanity checks for the new physical proof; no fullword search, saved-history reenumeration, Lean execution, or claim of realization.",
    scalar,
    native_invocations:0
  };
}
