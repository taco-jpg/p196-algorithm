function build(input) {
  const module=input.module, donor=input.donor.raw;
  function decl(name) {
    const marker="private theorem "+name,s=donor.indexOf(marker);
    if(s<0)throw Error("Missing donor "+name);
    const m=/\n(?:private theorem |theorem |#print |end )/.exec(donor.slice(s+marker.length));
    return donor.slice(s,m?s+marker.length+m.index:donor.length).trimEnd()+"\n";
  }
  const names=["fringe_carry_equations","fringe_nongrowing_equation","canonical_next_map",
    "bit_one","one_step_clock","scalar_four","scalar_eight","growing_balance",
    "scalar_growing_four_after_thirteen"];
  const literals=names.map(name=>({name,raw:decl(name)}));
  const ng=(q,N)=>q+" 0 = 1 ∧ "+q+" 1 = 1 ∧ "+q+" 2 = 2 ∧ "+q+" 3 = 4 ∧ "+q+" 4 = 5 ∧\n"+
    "      carry "+q+" 1 = 0 ∧ carry "+q+" 2 = 0 ∧ carry "+q+" 3 = 0 ∧\n"+
    "      carry "+q+" 4 = 0 ∧ carry "+q+" 5 = 0 ∧\n"+
    "      backCarry "+q+" "+N+" 1 = 0 ∧ backCarry "+q+" "+N+" 2 = 0 ∧\n"+
    "      backCarry "+q+" "+N+" 3 = 0 ∧ backCarry "+q+" "+N+" 4 = 0 ∧\n"+
    "      backCarry "+q+" "+N+" 5 = 1";
  const gr=(q,N)=>q+" 0 = 11 ∧ "+q+" 1 = 9 * carry "+q+" 2 ∧\n"+
    "      "+q+" 2 = 4 + 9 * carry "+q+" 3 ∧ "+q+" 3 = 4 + 9 * carry "+q+" 4 ∧\n"+
    "      "+q+" 4 = 7 + 9 * carry "+q+" 5 ∧ carry "+q+" 1 = 1 ∧\n"+
    "      backCarry "+q+" "+N+" 1 = carry "+q+" 2 ∧\n"+
    "      backCarry "+q+" "+N+" 2 = carry "+q+" 3 ∧\n"+
    "      backCarry "+q+" "+N+" 3 = carry "+q+" 4 ∧\n"+
    "      backCarry "+q+" "+N+" 4 = carry "+q+" 5 ∧\n"+
    "      carry "+q+" 2 ≤ carry "+q+" 3 ∧ carry "+q+" 2 ≤ 1 ∧\n"+
    "      carry "+q+" 3 ≤ 1 ∧ carry "+q+" 4 ≤ 1 ∧ carry "+q+" 5 ≤ 1 ∧\n"+
    "      backCarry "+q+" "+N+" 5 ≤ 1";
  const scalars=String.raw`
private theorem scalar_two (x c b : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 2 + 10 * c = 2 * x + b) :
    x = 1 ∧ c = 0 ∧ b = 0 := by
  omega

private theorem scalar_eleven (x c b : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 0 = (x + b) / 10)
    (_he : 11 + 10 * c = 2 * x + b) :
    x = 5 ∧ c = 0 ∧ b = 1 := by
  omega

private theorem scalar_growing_two (x c b : Nat)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hc : c = x / 10) (_hr : 1 = (x + b) / 10)
    (_he : 2 + 10 * c = x + 1) :
    x = 11 ∧ c = 1 := by
  omega

private theorem scalar_growing_small_offset (s x c b z h : Nat)
    (_hs0 : 1 ≤ s) (_hs8 : s ≤ 8)
    (_hx : x ≤ 18) (_hcBit : c ≤ 1) (_hb : b ≤ 1)
    (_hz : z ≤ 1) (_hh : h ≤ 1)
    (_hc : c = (x + h) / 10) (_hr : b = (x + z) / 10)
    (_he : s + 10 * c = x + b) :
    x = s + 9 * c ∧ b = c := by
  omega

private theorem scalar_phase_order (a b : Nat)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_he : a = (9 * a + b) / 10) :
    a ≤ b := by
  omega

private theorem cancel_outer_eleven (x c b : Nat)
    (he : 2 + 10 * (c + 1) = x + 11 + 1 + b) :
    10 * c = x + b := by
  omega

private theorem cancel_zero_phase (s x c h b : Nat)
    (he : s + 10 * (c + h) = x + 9 * h + h + b) :
    s + 10 * c = x + b := by
  omega

private theorem cancel_base_four (s x c h b : Nat)
    (he : (s + 4) + 10 * (c + h) = x + (4 + 9 * h) + h + b) :
    s + 10 * c = x + b := by
  omega

private theorem output_width (q : Nat → Nat) (M : Nat)
    (hq : Admissible M q) (hM : 5 ≤ M)
    (h0 : q 0 = 2) (h1 : q 1 = 2) (h2 : q 2 = 4)
    (h3 : q 3 = 8) (h4 : q 4 = 11) : 9 ≤ M := by
  have hCases : M = 5 ∨ M = 6 ∨ M = 7 ∨ M = 8 ∨ 9 ≤ M := by omega
  have hs := hq.2.2.2.1 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hM)
  rcases hCases with rfl | rfl | rfl | rfl | hNine
  · have hMirror : q 4 = q 0 := hs
    omega
  · have hMirror : q 4 = q 1 := hs
    omega
  · have hMirror : q 4 = q 2 := hs
    omega
  · have hMirror : q 4 = q 3 := hs
    omega
  · exact hNine
`;
  const inlet=String.raw` (q : Nat → Nat) (N : Nat)
    (hq : Admissible N q) (hN : 5 ≤ N)`;
  const outs=String.raw`
    (h0 : nextColumns q N 0 = 2) (h1 : nextColumns q N 1 = 2)
    (h2 : nextColumns q N 2 = 4) (h3 : nextColumns q N 3 = 8)
    (h4 : nextColumns q N 4 = 11)`;
  const setup=String.raw`  have hIndex (a : Nat) (ha : a < 5) : a < N :=
    Nat.lt_of_lt_of_le ha hN
  have hBound (a : Nat) (ha : a < 5) : q a ≤ 18 :=
    hq.2.2.1 a (hIndex a ha)
  have hLowBit (a : Nat) (ha : a ≤ 5) : carry q a ≤ 1 :=
    carry_bounded q N hq.2.2.1 a (Nat.le_trans ha hN)
  have hBit (a : Nat) : backCarry q N a ≤ 1 :=
    carry_bounded q N hq.2.2.1 (N-a) (Nat.sub_le N a)
`;
  let ngBody=setup+String.raw`  have hLow0 : carry q 0 = 0 := rfl
  have hBack0 : backCarry q N 0 = 0 := by
    simpa only [backCarry,Nat.sub_zero] using hZero
`;
  const values=[2,2,4,8,11], sc=["scalar_two","scalar_two","scalar_four","scalar_eight","scalar_eleven"];
  for(let i=0;i<5;i++) {
    ngBody+="  have hDiv"+i+" : carry q "+(i+1)+" = q "+i+" / 10 := "+
      (i===0?"rfl\n":"by\n    rw [carry,hLow"+i+",Nat.add_zero]\n");
    ngBody+="  have hStep"+i+" := (fringe_carry_equations q N "+i+" hq (hIndex "+i+" (by decide))).2\n"+
      "  rw [hBack"+i+"] at hStep"+i+"\n"+
      "  have hEq"+i+" := fringe_nongrowing_equation q N "+i+" hq (hIndex "+i+" (by decide)) hZero\n"+
      "  rw [h"+i+",hBack"+i+",hLow"+i+"] at hEq"+i+"\n"+
      "  have hEq"+i+"' : "+values[i]+" + 10 * carry q "+(i+1)+" = 2 * q "+i+" + backCarry q N "+(i+1)+" := by\n"+
      "    simpa only [Nat.add_zero,Nat.zero_add] using hEq"+i+"\n"+
      "  obtain ⟨hQ"+i+",hLow"+(i+1)+",hBack"+(i+1)+"⟩ := "+sc[i]+"\n"+
      "    (q "+i+") (carry q "+(i+1)+") (backCarry q N "+(i+1)+")\n"+
      "    (hBound "+i+" (by decide)) (hLowBit "+(i+1)+" (by decide)) (hBit "+(i+1)+")\n"+
      "    hDiv"+i+" hStep"+i+" hEq"+i+"'\n";
  }
  ngBody+="  exact ⟨hQ0,hQ1,hQ2,hQ3,hQ4,hLow1,hLow2,hLow3,hLow4,hLow5,\n"+
    "    hBack1,hBack2,hBack3,hBack4,hBack5⟩\n";
  let grBody=setup+String.raw`  have hBack0 : backCarry q N 0 = 1 := by
    simpa only [backCarry,Nat.sub_zero] using hGrow
  have hDiv0 : carry q 1 = q 0 / 10 := rfl
  have hStep0 := (fringe_carry_equations q N 0 hq (hIndex 0 (by decide))).2
  rw [hBack0] at hStep0
  have hEq0 := next_column_overflow_outer q N hq.1 hGrow
  rw [h0] at hEq0
  obtain ⟨hQ0,hLow1⟩ := scalar_growing_two
    (q 0) (carry q 1) (backCarry q N 1)
    (hBound 0 (by decide)) (hLowBit 1 (by decide)) (hBit 1)
    hDiv0 hStep0 hEq0
  have hDiv1 : carry q 2 = (q 1 + 1) / 10 := by
    rw [carry,hLow1]
  have hStep1 := (fringe_carry_equations q N 1 hq (hIndex 1 (by decide))).2
  have hEq1 := growing_balance q N 1 hq (by decide) (hIndex 1 (by decide)) hGrow
  rw [h1,hQ0,hLow1,hBack0] at hEq1
  have hEq1' : 10 * carry q 2 = q 1 + backCarry q N 1 :=
    cancel_outer_eleven (q 1) (carry q 2) (backCarry q N 1) hEq1
  have hForm1 := scalar_growing_four_after_thirteen
    (q 1) (carry q 2) (backCarry q N 1) (backCarry q N 2)
    (hBound 1 (by decide)) (hLowBit 2 (by decide)) (hBit 1) (hBit 2)
    hDiv1 hStep1 hEq1'
`;
  for(let i=2;i<5;i++){
    const s=i===4?7:4;
    grBody+="  have hDiv"+i+" := (fringe_carry_equations q N "+i+" hq (hIndex "+i+" (by decide))).1\n"+
      "  have hStep"+i+" := (fringe_carry_equations q N "+i+" hq (hIndex "+i+" (by decide))).2\n"+
      "  have hEq"+i+" := growing_balance q N "+i+" hq (by decide) (hIndex "+i+" (by decide)) hGrow\n"+
      "  rw [h"+i+",hForm"+(i-1)+".1,hForm"+(i-1)+".2] at hEq"+i+"\n"+
      "  have hEq"+i+"' : "+s+" + 10 * carry q "+(i+1)+" = q "+i+" + backCarry q N "+i+" :=\n"+
      "    "+(i===2?"cancel_zero_phase":"cancel_base_four")+" "+s+" (q "+i+") (carry q "+(i+1)+") (carry q "+i+") (backCarry q N "+i+") hEq"+i+"\n"+
      "  have hForm"+i+" := scalar_growing_small_offset\n"+
      "    "+s+" (q "+i+") (carry q "+(i+1)+") (backCarry q N "+i+") (backCarry q N "+(i+1)+") (carry q "+i+")\n"+
      "    (by decide) (by decide) (hBound "+i+" (by decide)) (hLowBit "+(i+1)+" (by decide))\n"+
      "    (hBit "+i+") (hBit "+(i+1)+") (hLowBit "+i+" (by decide)) hDiv"+i+" hStep"+i+" hEq"+i+"'\n";
  }
  grBody+=String.raw`  have hOrder : carry q 2 ≤ carry q 3 := by
    have hTransition := hStep1
    rw [hForm1.1,hForm1.2,hForm2.2] at hTransition
    exact scalar_phase_order (carry q 2) (carry q 3)
      (hLowBit 2 (by decide)) (hLowBit 3 (by decide)) hTransition
  exact ⟨hQ0,hForm1.1,hForm2.1,hForm3.1,hForm4.1,hLow1,
    hForm1.2,hForm2.2,hForm3.2,hForm4.2,hOrder,
    hLowBit 2 (by decide),hLowBit 3 (by decide),hLowBit 4 (by decide),
    hLowBit 5 (by decide),hBit 5⟩
`;
  const physicalName="m_224811_predecessor_profiles";
  const physicalType=inlet+outs+" :\n    ((carry q N = 0) ∧ "+ng("q","N")+") ∨\n    ((carry q N = 1) ∧ "+gr("q","N")+")";
  const physicalBody=String.raw`  by_cases hZero : carry q N = 0
  · exact Or.inl ⟨hZero,nongrowing_ports q N hq hN hZero h0 h1 h2 h3 h4⟩
  · have hGrow := bit_one (carry q N)
      (carry_bounded q N hq.2.2.1 N (Nat.le_refl N)) hZero
    exact Or.inr ⟨hGrow,growing_ports q N hq hN hGrow h0 h1 h2 h3 h4⟩
`;
  const actualName="m_224811_same_predecessor";
  const actualType=String.raw`
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (p m : Nat → Nat) (P M : Nat)
    (hp : Canonical (orbit n (t - 1)) p P)
    (hm : Canonical (orbit n t) m M) (hM : 5 ≤ M)
    (hWord : columnSum m M 0 = 2 ∧ columnSum m M 1 = 2 ∧
      columnSum m M 2 = 4 ∧ columnSum m M 3 = 8 ∧ columnSum m M 4 = 11) :
    9 ≤ M ∧ 8 ≤ P ∧ nextWidth (columnSum p P) P = M ∧
      (∀ i, i < M → nextColumns (columnSum p P) P i = columnSum m M i) ∧
      (((carry (columnSum p P) P = 0) ∧ P = M ∧ `+ng("(columnSum p P)","P")+") ∨\n"+
      "       ((carry (columnSum p P) P = 1) ∧ P + 1 = M ∧ "+gr("(columnSum p P)","P")+"))";
  const actualBody=String.raw`  have _positiveSeed : 0 < n := hn
  obtain ⟨h0,h1,h2,h3,h4⟩ := hWord
  have hmNext : Canonical (orbit n ((t - 1) + 1)) m M := by
    rw [one_step_clock t ht]
    exact hm
  obtain ⟨hWidth,hMap⟩ := canonical_next_map n (t - 1) p m P M hp hmNext
  have hpA : Admissible P (columnSum p P) :=
    NormalizationBridge.canonical_admissible (orbit n (t - 1)) p P hp
  have hmA : Admissible M (columnSum m M) :=
    NormalizationBridge.canonical_admissible (orbit n t) m M hm
  have hM9 := output_width (columnSum m M) M hmA hM h0 h1 h2 h3 h4
  have hP8 : 8 ≤ P := by
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hP5 : 5 ≤ P := Nat.le_trans (by decide : 5 ≤ 8) hP8
  have hOut0 := (hMap 0 (Nat.lt_of_lt_of_le (by decide : 0 < 5) hM)).trans h0
  have hOut1 := (hMap 1 (Nat.lt_of_lt_of_le (by decide : 1 < 5) hM)).trans h1
  have hOut2 := (hMap 2 (Nat.lt_of_lt_of_le (by decide : 2 < 5) hM)).trans h2
  have hOut3 := (hMap 3 (Nat.lt_of_lt_of_le (by decide : 3 < 5) hM)).trans h3
  have hOut4 := (hMap 4 (Nat.lt_of_lt_of_le (by decide : 4 < 5) hM)).trans h4
  have hPhases := m_224811_predecessor_profiles (columnSum p P) P hpA hP5
    hOut0 hOut1 hOut2 hOut3 hOut4
  refine ⟨hM9,hP8,hWidth,hMap,?_⟩
  rcases hPhases with hZero | hGrow
  · have hEqual : P = M := by
      simpa only [nextWidth,hZero.1,if_pos] using hWidth
    exact Or.inl ⟨hZero.1,hEqual,hZero.2⟩
  · have hLarger : P + 1 = M := by
      simpa only [nextWidth,hGrow.1,if_neg,Nat.one_ne_zero] using hWidth
    exact Or.inr ⟨hGrow.1,hLarger,hGrow.2⟩
`;
  const header="import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n\n"+
    "/-!\nSOURCE_ONLY_UNCOMPILED at construction.\n"+
    "Symbolic SAME-predecessor classification of the supplied canonical [2,2,4,8,11] row.\n"+
    "Both terminal carry phases are retained. The growing phase keeps its inner reflected bit free.\n"+
    "No inverse enumeration, rank proof, extra caller age, guard or bit premise is used.\n-/\n"+
    "namespace "+module+"\n"+
    "open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n\n";
  const source=header+literals.map(x=>x.raw).join("\n")+"\n"+scalars+"\n"+
    "private theorem nongrowing_ports"+inlet+" (hZero : carry q N = 0)"+outs+" :\n    "+ng("q","N")+" := by\n"+ngBody+"\n"+
    "private theorem growing_ports"+inlet+" (hGrow : carry q N = 1)"+outs+" :\n    "+gr("q","N")+" := by\n"+grBody+"\n"+
    "theorem "+physicalName+physicalType+" := by\n"+physicalBody+"\n"+
    "theorem "+actualName+actualType+" := by\n"+actualBody+"\n"+
    "#print axioms "+physicalName+"\n#print axioms "+actualName+"\nend "+module+"\n";
  const audit="import "+module+"\n"+
    "open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization\n"+
    "open "+module+"\nset_option autoImplicit false\nset_option Elab.async false\n\n"+
    "example"+physicalType+" :=\n  "+physicalName+" q N hq hN h0 h1 h2 h3 h4\n\n"+
    "example"+actualType+" :=\n  "+actualName+" n t hn ht p m P M hp hm hM hWord\n\n"+
    "#print axioms "+physicalName+"\n#print axioms "+actualName+"\n";
  return {source,audit,module,literalHelpers:literals,
    endpoints:[{name:physicalName,arity:9,type:physicalType},
      {name:actualName,arity:12,type:actualType}],newUniversalScalars:8,
    inverseCalls:0,rankReplays:0,sourceCorrections:0};
}
