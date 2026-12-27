return function buildForwardSeventh(input) {
 const s=input.parent_source,d=input.parent_declaration;
 const helpers=s.slice(s.indexOf("private theorem ng_emission"),s.indexOf("theorem residual_third_column_seven"));
 const proofStart=s.indexOf(" := by",s.indexOf("theorem residual_third_column_seven"))+7;
 const prelude=s.slice(proofStart,s.indexOf("  have hNotNine",proofStart)).replace(/^\n/,"");
 const extra=["(k : Nat → Nat)","(hm : Admissible Q m)","(hk : Admissible (Q+1) k)","(hMGrow : carry m Q = 1)","(hMK7 : nextColumns m Q 7 = k 7)","(hMLow6 : carry m 6 = 1)","(hMChoice : m 6 = 8 ∨ m 6 = 17)","(hKBack7 : backCarry k (Q+1) 7 = 0)"];
 const groups=[...d.groups,...extra],args=[...d.args,"k","hm","hk","hMGrow","hMK7","hMLow6","hMChoice","hKBack7"];
 const frontier=`((m 6 = 8 ∧ x 6 = 12 ∧ w 6 = 2 ∧ v 6 = 6 ∧ s 6 = 13 ∧
      w 7 = 9 ∧ v 7 = 9 ∧ s 7 = 9 ∧ m 7 = 0 ∧ k 7 = 8 ∧
      x 7 = 6 + 9 * backCarry x P 7 ∧
      carry x 8 = backCarry x P 7 ∧
      carry w 8 = 0 ∧ carry v 8 = 0 ∧ carry s 8 = 1 ∧
      backCarry w Q 8 = 1 ∧ backCarry v Q 8 = 1 ∧ backCarry s Q 8 = 1 ∧
      backCarry m Q 6 = 0 ∧ carry m 7 = 0 ∧
      backCarry m Q 7 = 0 ∧ carry m 8 = 0) ∨
     (m 6 = 17 ∧ x 6 = 9 ∧ w 6 = 9 ∧ v 6 = 9 ∧ s 6 = 18 ∧
      backCarry x P 7 = 1 ∧ carry x 7 = 0 ∧
      carry w 7 = 1 ∧ carry v 7 = 0 ∧ carry s 7 = 1 ∧
      backCarry w Q 7 = 0 ∧ backCarry v Q 7 = 0 ∧ backCarry s Q 7 = 0 ∧
      backCarry m Q 6 = 1 ∧ carry m 7 = 1 ∧
      carry x 8 = 1 ∧ carry w 8 = 0 ∧ carry v 8 = 0 ∧
      ((x 7 = 10 ∧ w 7 = 0 ∧ v 7 = 2 ∧ s 7 = 4 ∧
        backCarry w Q 8 = 1 ∧ backCarry v Q 8 = 0 ∧ carry s 8 = 0 ∧
        ((m 7 = 9 ∧ backCarry s Q 8 = 0) ∨
         (m 7 = 10 ∧ backCarry s Q 8 = 1))) ∨
       (x 7 = 11 ∧ w 7 = 1 ∧ v 7 = 4 ∧ s 7 = 9 ∧ m 7 = 9 ∧
        backCarry w Q 8 = 1 ∧ backCarry v Q 8 = 1 ∧
        backCarry s Q 8 = 0 ∧ carry s 8 = 1)) ∧
      (m 7 = 9 → k 7 = 7 + backCarry m Q 8) ∧
      (m 7 = 10 → k 7 = 9 ∧ backCarry k (Q+1) 8 = 0)))`;
 const result="("+d.result+") ∧\n    "+frontier;
 const proof=`  have hOld := ResidualThirdColumnSeven.residual_third_column_seven
    ${d.args.join(" ")}
  refine ⟨hOld, ?_⟩
${prelude}  have lm6 := low_bounds m 6
  change 10 * carry m 7 ≤ m 6 + carry m 6 ∧
    m 6 + carry m 6 ≤ 10 * carry m 7 + 9 at lm6
  rw [hMLow6] at lm6
  have bm6 := back_bounds m Q 6 hm (by omega)
  change 10 * backCarry m Q 6 ≤ m 6 + backCarry m Q 7 ∧
    m 6 + backCarry m Q 7 ≤ 10 * backCarry m Q 6 + 9 at bm6
  have dm7 := backCarry_bounded m Q 7 hm.2.2.1
  have lm7 := low_bounds m 7
  change 10 * carry m 8 ≤ m 7 + carry m 7 ∧
    m 7 + carry m 7 ≤ 10 * carry m 8 + 9 at lm7
  have bm7 := back_bounds m Q 7 hm (by omega)
  change 10 * backCarry m Q 7 ≤ m 7 + backCarry m Q 8 ∧
    m 7 + backCarry m Q 8 ≤ 10 * backCarry m Q 7 + 9 at bm7
  have qm7 := hm.2.2.1 7 (by omega)
  have cm8 := carry_bounded m Q hm.2.2.1 8 (by omega)
  have dm8 := backCarry_bounded m Q 8 hm.2.2.1
  have bk7 := back_bounds k (Q+1) 7 hk (by omega)
  change 10 * backCarry k (Q+1) 7 ≤ k 7 + backCarry k (Q+1) 8 ∧
    k 7 + backCarry k (Q+1) 8 ≤ 10 * backCarry k (Q+1) 7 + 9 at bk7
  rw [hKBack7] at bk7
  have hkUpper : k 7 ≤ 9 := by omega
  have em7 := growing_emission_seven m Q hQ hMGrow
  rw [hMK7] at em7
  have fm7 := column_equation m 7
  change output m 7 + 10 * carry m 8 = m 7 + carry m 7 at fm7
  have rm6 := back_column_equation m Q 6 hm.2.2.2.1 (by omega)
  change backOutput m Q 6 + 10 * backCarry m Q 6 =
    m 6 + backCarry m Q 7 at rm6
  have balanceM7 :
      k 7 + 10 * (carry m 8 + backCarry m Q 6) =
      m 7 + carry m 7 + m 6 + backCarry m Q 7 := by omega
  rcases hMChoice with hM8 | hM17
  · have hx12 : x 6 = 12 := by omega
    have hw2' : w 6 = 2 := by omega
    have hv6' : v 6 = 6 := by omega
    have hs13 : s 6 = 13 := by omega
    have hxl7 : carry x 7 = 1 := by omega
    have hwl7 : carry w 7 = 0 := by omega
    have hwb7 : backCarry w Q 7 = 1 := by omega
    have hvb7 : backCarry v Q 7 = 1 := by omega
    have hsb7 : backCarry s Q 7 = 1 := by omega
    have hwUpper : w 7 ≤ 12 := by omega
    have hw9 : w 7 = 9 := by omega
    have hwl8 : carry w 8 = 0 := by omega
    have hwb8 : backCarry w Q 8 = 1 := by omega
    have hv9 : v 7 = 9 := by omega
    have hvl8 : carry v 8 = 0 := by omega
    have hvb8 : backCarry v Q 8 = 1 := by omega
    have hs9' : s 7 = 9 := by omega
    have hsl8 : carry s 8 = 1 := by omega
    have hsb8 : backCarry s Q 8 = 1 := by omega
    have hm0 : m 7 = 0 := by omega
    have hxl8 : carry x 8 = backCarry x P 7 := by omega
    have hx7 : x 7 = 6 + 9 * backCarry x P 7 := by omega
    have hmb6 : backCarry m Q 6 = 0 := by omega
    have hml7 : carry m 7 = 0 := by omega
    have hmb7 : backCarry m Q 7 = 0 := by omega
    have hml8 : carry m 8 = 0 := by omega
    have hk8 : k 7 = 8 := by omega
    exact Or.inl ⟨hM8,hx12,hw2',hv6',hs13,hw9,hv9,hs9',hm0,hk8,
      hx7,hxl8,hwl8,hvl8,hsl8,hwb8,hvb8,hsb8,hmb6,hml7,hmb7,hml8⟩
  · have hxNot14 : x 6 ≠ 14 := by
      intro hx14
      have hm18 := (hOld.2.2.2.2 hx14).1
      omega
    have hx9' : x 6 = 9 := by omega
    have hw9' : w 6 = 9 := by omega
    have hv9' : v 6 = 9 := by omega
    have hs18 : s 6 = 18 := by omega
    have hxb7 : backCarry x P 7 = 1 := by omega
    have hxl7 : carry x 7 = 0 := by omega
    have hwl7 : carry w 7 = 1 := by omega
    have hwb7 : backCarry w Q 7 = 0 := by omega
    have hvb7 : backCarry v Q 7 = 0 := by omega
    have hsb7 : backCarry s Q 7 = 0 := by omega
    have hmb6 : backCarry m Q 6 = 1 := by omega
    have hml7 : carry m 7 = 1 := by omega
    have hw7Upper : w 7 ≤ 9 := by omega
    have hv7Upper : v 7 ≤ 9 := by omega
    have hs7Upper : s 7 ≤ 9 := by omega
    have hw7Not9 : w 7 ≠ 9 := by
      intro hwNine
      omega
    have hwl8 : carry w 8 = 0 := by omega
    have hvl8 : carry v 8 = 0 := by omega
    have hv7Four : v 7 ≤ 4 := by omega
    have hw7One : w 7 ≤ 1 := by omega
    have hxl8 : carry x 8 = 1 := by omega
    have hx7Eq : x 7 = 10 + w 7 := by omega
    have hs7Lower : 2 ≤ s 7 := by omega
    have hK9 : m 7 = 9 → k 7 = 7 + backCarry m Q 8 := by
      intro hmNine
      have hmBackEq : backCarry m Q 7 = backCarry m Q 8 := by omega
      have hmLow8 : carry m 8 = 1 := by omega
      omega
    have hK10 : m 7 = 10 → k 7 = 9 ∧ backCarry k (Q+1) 8 = 0 := by
      intro hmTen
      have hmBack7 : backCarry m Q 7 = 1 := by omega
      have hmLow8 : carry m 8 = 1 := by omega
      constructor <;> omega
    refine Or.inr ⟨hM17,hx9',hw9',hv9',hs18,hxb7,hxl7,hwl7,hv7,hs7,
      hwb7,hvb7,hsb7,hmb6,hml7,hxl8,hwl8,hvl8,?_,hK9,hK10⟩
    by_cases hsNine : s 7 = 9
    · have hwOne : w 7 = 1 := by omega
      have hvFour : v 7 = 4 := by omega
      have hxEleven : x 7 = 11 := by omega
      have hmNine : m 7 = 9 := by omega
      have hwb8 : backCarry w Q 8 = 1 := by omega
      have hvb8 : backCarry v Q 8 = 1 := by omega
      have hsb8 : backCarry s Q 8 = 0 := by omega
      have hsl8 : carry s 8 = 1 := by omega
      exact Or.inr ⟨hxEleven,hwOne,hvFour,hsNine,hmNine,hwb8,hvb8,hsb8,hsl8⟩
    · have hsEight : s 7 ≤ 8 := by omega
      have hsl8 : carry s 8 = 0 := by omega
      have hmLower : 5 ≤ m 7 := by omega
      have hmNineTen : m 7 = 9 ∨ m 7 = 10 := by omega
      have hsFour : s 7 = 4 := by omega
      have hvTwo : v 7 = 2 := by omega
      have hwZero : w 7 = 0 := by omega
      have hxTen : x 7 = 10 := by omega
      have hwb8 : backCarry w Q 8 = 1 := by omega
      have hvb8 : backCarry v Q 8 = 0 := by omega
      refine Or.inl ⟨hxTen,hwZero,hvTwo,hsFour,hwb8,hvb8,hsl8,?_⟩
      rcases hmNineTen with hmNine | hmTen
      · exact Or.inl ⟨hmNine,by omega⟩
      · exact Or.inr ⟨hmTen,by omega⟩
`;
 const mod="P196.Direct196Nongrowth.ResidualThirdForwardSeventhFrontier",name="residual_third_forward_seventh_frontier";
 const header="import P196.Direct196Nongrowth.ResidualThirdColumnSeven\n\n/-! SOURCE_ONLY_UNCOMPILED. Uniform local forward coupling; both M6 branches remain. -/\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory DecimalZeroGap\n\n";
 const source=header+"namespace "+mod+"\n\n"+helpers+"theorem "+name+"\n    "+groups.join("\n    ")+" :\n    "+result+" := by\n"+proof+"\n#print axioms "+name+"\nend "+mod+"\n";
 const audit="import "+mod+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory DecimalZeroGap\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nexample\n    "+groups.join("\n    ")+" :\n    "+result+" := by\n  exact "+mod+"."+name+" "+args.join(" ")+"\n\n#print axioms "+mod+"."+name+"\n";
 return {source,audit,endpoint:{module:mod,name,arguments:args,groups,result,public_arguments:args.length},provenance:{parent_source:input.parent_pin,private_helpers_literal:true,parent_prelude_literal:true,parent_result_retained:true,native:0}};
};
