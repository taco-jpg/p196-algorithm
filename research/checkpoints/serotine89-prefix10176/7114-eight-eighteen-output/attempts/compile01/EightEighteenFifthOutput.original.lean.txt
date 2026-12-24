import P196.Prefix10176.FifthChain7114

/-! SOURCE_ONLY_COMPLETE_UNCOMPILED. Accepted FifthChain7114 supplies C4 ranges;
accepted FourthChain7114 supplies the same-history fourth correlations.
Every displayed inlet is an original carry. All four Q4 exclusions remain
explicit. No future profile or physical realization sufficiency is asserted. -/

namespace P196.Prefix10176.EightEighteenFifthOutput

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem nongrowth_output_bounds
    (U V d : Nat)
    (_hUle : U ≤ 18) (_hd : d ≤ 1)
    (_hUQuot : 1 = (U + d) / 10)
    (_hV : V = U % 10 + (U + d) % 10) :
    9 ≤ U ∧ V ≤ 17 := by
  have hUCases : U = 9 ∨ U = 10 ∨ U = 11 ∨ U = 12 ∨ U = 13 ∨
      U = 14 ∨ U = 15 ∨ U = 16 ∨ U = 17 ∨ U = 18 := by
    clear _hV
    omega
  have hdCases : d = 0 ∨ d = 1 := by
    clear hUCases _hUle _hUQuot _hV
    omega
  rcases hUCases with _hU9 | _hU10 | _hU11 | _hU12 | _hU13 |
    _hU14 | _hU15 | _hU16 | _hU17 | _hU18 <;>
    rcases hdCases with _hd0 | _hd1 <;>
    subst U <;> subst d <;> subst V <;> omega

private theorem eight_fifth_scalar
    (X Y Z U V a b c d e : Nat)
    (_hXlo : 10 ≤ X) (_hXhi : X ≤ 13)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1) (_he : e ≤ 1)
    (_hXQuot : 1 = (X + a) / 10)
    (_hY : Y = (X + 1) % 10 + (X + a) % 10)
    (_hYQuot : 0 = (Y + b) / 10)
    (_hZ : Z = (Y + 1) % 10 + (Y + b) % 10)
    (_hEQuot : e = (Z + c) / 10)
    (_hU : U = (Z + 1) % 10 + (13 + e) % 10)
    (_hUQuot : 1 = (U + d) / 10)
    (_hV : V = U % 10 + (U + d) % 10) :
    U ≤ 13 ∧ V ≤ 9 ∧
    (V ≠ 0 → V ≠ 4 → V ≠ 5 → V ≠ 9 →
      ((X = 10 ∧ Y = 2 ∧ Z = 6 ∧ U = 10 ∧ V = 1 ∧
          a = 1 ∧ b = 1 ∧ d = 1 ∧ e = 0) ∨
        (X = 11 ∧ Y = 3 ∧ Z = 7 ∧ U = 11 ∧ V = 2 + d ∧
          a = 0 ∧ b = 0 ∧ e = 0) ∨
        (X = 13 ∧ Y = 7 ∧ Z = 15 ∧ U = 10 ∧ V = 1 ∧
          a = 0 ∧ b = 0 ∧ d = 1 ∧ e = 1) ∨
        (X = 13 ∧ Y = 7 ∧ Z = 16 ∧ U = 11 ∧ V = 2 + d ∧
          a = 0 ∧ b = 1 ∧ e = 1) ∨
        (X = 13 ∧ Y = 8 ∧ Z = 18 ∧ U = 13 ∧ V = 6 + d ∧
          a = 1 ∧ b = 1 ∧ e = 1))) := by
  have hXCases : X = 10 ∨ X = 11 ∨ X = 12 ∨ X = 13 := by
    clear _ha _hb _hc _hd _he _hXQuot _hY _hYQuot _hZ _hEQuot _hU _hUQuot _hV
    omega
  have haCases : a = 0 ∨ a = 1 := by
    clear hXCases _hXlo _hXhi _hb _hc _hd _he
      _hXQuot _hY _hYQuot _hZ _hEQuot _hU _hUQuot _hV
    omega
  have hbCases : b = 0 ∨ b = 1 := by
    clear hXCases haCases _hXlo _hXhi _ha _hc _hd _he
      _hXQuot _hY _hYQuot _hZ _hEQuot _hU _hUQuot _hV
    omega
  have hcCases : c = 0 ∨ c = 1 := by
    clear hXCases haCases hbCases _hXlo _hXhi _ha _hb _hd _he
      _hXQuot _hY _hYQuot _hZ _hEQuot _hU _hUQuot _hV
    omega
  have hdCases : d = 0 ∨ d = 1 := by
    clear hXCases haCases hbCases hcCases _hXlo _hXhi _ha _hb _hc _he
      _hXQuot _hY _hYQuot _hZ _hEQuot _hU _hUQuot _hV
    omega
  have heCases : e = 0 ∨ e = 1 := by
    clear hXCases haCases hbCases hcCases hdCases _hXlo _hXhi _ha _hb _hc _hd
      _hXQuot _hY _hYQuot _hZ _hEQuot _hU _hUQuot _hV
    omega
  rcases hXCases with _hX10 | _hX11 | _hX12 | _hX13 <;>
    rcases haCases with _ha0 | _ha1 <;>
    rcases hbCases with _hb0 | _hb1 <;>
    rcases hcCases with _hc0 | _hc1 <;>
    rcases hdCases with _hd0 | _hd1 <;>
    rcases heCases with _he0 | _he1 <;>
    subst X <;> subst a <;> subst b <;> subst c <;> subst d <;> subst e <;>
    subst Y <;> subst Z <;> subst U <;> subst V <;> omega

theorem physical_eight_eighteen_fifth_output
    (C D E F Q : Nat → Nat) (W : Nat)
    (hW : 5 ≤ W) (haC : Admissible W C)
    (hCD : PhysicalStep C D W W)
    (hDE : PhysicalStep D E W W)
    (hEF : PhysicalStep E F W (W + 1))
    (hFQ : PhysicalStep F Q (W + 1) (W + 1))
    (hzC : carry C W = 0) (hzD : carry D W = 0)
    (hgE : carry E W = 1) (hzF : carry F (W + 1) = 0)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hEp : E 0 = 14 ∧ E 1 = 3 ∧ E 2 = 9)
    (hFp : F 0 = 5 ∧ F 1 = 8 ∧ F 2 = 13)
    (hQp : Q 0 = 10 ∧ Q 1 = 17 ∧ Q 2 = 6)
    (hQ3 : Q 3 = 8 ∨ Q 3 = 18) :
    (carry C (W - 4) = 1 ∧ carry F (W - 3) = 1 ∧
      carry C 4 = 1 ∧ carry D 4 = 1 ∧ carry E 4 = 1 ∧ carry F 4 = 0) ∧
    (1 = (C 4 + carry C (W - 5)) / 10 ∧
      D 4 = (C 4 + 1) % 10 + (C 4 + carry C (W - 5)) % 10 ∧
      carry D (W - 4) = (D 4 + carry D (W - 5)) / 10 ∧
      E 4 = (D 4 + 1) % 10 + (D 4 + carry D (W - 5)) % 10 ∧
      carry E (W - 4) = (E 4 + carry E (W - 5)) / 10 ∧
      F 4 = (E 4 + 1) % 10 + (E 3 + carry E (W - 4)) % 10 ∧
      1 = (F 4 + carry F (W - 4)) / 10 ∧
      Q 4 = F 4 % 10 + (F 4 + carry F (W - 4)) % 10 ∧
      carry Q (W - 3) = (Q 4 + carry Q (W - 4)) / 10) ∧
    (9 ≤ F 4 ∧ F 4 ≤ 18 ∧ Q 4 ≤ 17 ∧ carry F (W - 4) ≤ 1) ∧
    (Q 3 = 8 →
      10 ≤ C 4 ∧ C 4 ≤ 13 ∧ carry D (W - 4) = 0 ∧ E 3 = 13 ∧
      F 4 ≤ 13 ∧ Q 4 ≤ 9 ∧ carry Q 4 = 0) ∧
    (Q 3 = 18 →
      14 ≤ C 4 ∧ C 4 ≤ 18 ∧ carry D (W - 4) = 1 ∧ E 3 = 18 ∧
      carry Q 4 = 1) ∧
    (Q 3 = 8 → Q 4 ≠ 0 → Q 4 ≠ 4 → Q 4 ≠ 5 → Q 4 ≠ 9 →
      C 4 ≠ 12 ∧ (Q 4 = 1 ∨ Q 4 = 2 ∨ Q 4 = 3 ∨ Q 4 = 6 ∨ Q 4 = 7) ∧
      carry Q (W - 3) = 0 ∧
      ((C 4 = 10 ∧ D 4 = 2 ∧ E 4 = 6 ∧ F 4 = 10 ∧ Q 4 = 1 ∧
          carry C (W - 5) = 1 ∧ carry D (W - 5) = 1 ∧ carry F (W - 4) = 1 ∧ carry E (W - 4) = 0) ∨
        (C 4 = 11 ∧ D 4 = 3 ∧ E 4 = 7 ∧ F 4 = 11 ∧ Q 4 = 2 + carry F (W - 4) ∧
          carry C (W - 5) = 0 ∧ carry D (W - 5) = 0 ∧ carry E (W - 4) = 0) ∨
        (C 4 = 13 ∧ D 4 = 7 ∧ E 4 = 15 ∧ F 4 = 10 ∧ Q 4 = 1 ∧
          carry C (W - 5) = 0 ∧ carry D (W - 5) = 0 ∧ carry F (W - 4) = 1 ∧ carry E (W - 4) = 1) ∨
        (C 4 = 13 ∧ D 4 = 7 ∧ E 4 = 16 ∧ F 4 = 11 ∧ Q 4 = 2 + carry F (W - 4) ∧
          carry C (W - 5) = 0 ∧ carry D (W - 5) = 1 ∧ carry E (W - 4) = 1) ∨
        (C 4 = 13 ∧ D 4 = 8 ∧ E 4 = 18 ∧ F 4 = 13 ∧ Q 4 = 6 + carry F (W - 4) ∧
          carry C (W - 5) = 1 ∧ carry D (W - 5) = 1 ∧ carry E (W - 4) = 1))) := by
  have hQset : Q 3 = 8 ∨ Q 3 = 9 ∨ Q 3 = 17 ∨ Q 3 = 18 := by
    rcases hQ3 with h8 | h18
    · exact Or.inl h8
    · exact Or.inr (Or.inr (Or.inr h18))
  have hFourth := P196.Prefix10176.FourthChain7114.physical_fourth_chain_correlations
    C D E F Q W (by omega) haC hCD hDE hEF hFQ
    hzC hzD hgE hzF hCp hDp hEp hFp hQp hQset
  rcases hFourth with ⟨hCout, hEoutBound, hClow3, hDlow3, hElow3,
    hFlow3, hQlow3, _hCback3, _hDback3, _hEback2, _hEback3, _hFback2, hcases⟩
  have hBranches :
      (Q 3 = 8 ∧ C 3 = 17 ∧ D 3 = 16 ∧ E 3 = 13 ∧ F 3 = 3 ∧
        carry D (W - 4) = 0 ∧ carry F (W - 3) = 1) ∨
      (Q 3 = 18 ∧ C 3 = 18 ∧ D 3 = 18 ∧ E 3 = 18 ∧ F 3 = 8 ∧
        carry D (W - 4) = 1 ∧ carry F (W - 3) = 1) := by
    rcases hcases with h16 | h17eight | h17nine | h18
    · omega
    · rcases h17eight with ⟨hc, hd, he, hf, hq, hdo, hfo⟩
      exact Or.inl ⟨hq, hc, hd, he, hf, hdo, hfo⟩
    · omega
    · rcases h18 with ⟨hc, hd, he, hf, hdo, hqcases⟩
      rcases hqcases with ⟨hq17, _⟩ | ⟨hq18, hfo⟩
      · omega
      · exact Or.inr ⟨hq18, hc, hd, he, hf, hdo, hfo⟩
  have hFout : carry F (W - 3) = 1 := by
    rcases hBranches with h8 | h18 <;> omega
  have hClow4 : carry C 4 = 1 := by
    change (C 3 + carry C 3) / 10 = 1
    rw [hClow3]
    rcases hBranches with h8 | h18 <;> omega
  have hDlow4 : carry D 4 = 1 := by
    change (D 3 + carry D 3) / 10 = 1
    rw [hDlow3]
    rcases hBranches with h8 | h18 <;> omega
  have hElow4 : carry E 4 = 1 := by
    change (E 3 + carry E 3) / 10 = 1
    rw [hElow3]
    rcases hBranches with h8 | h18 <;> omega
  have hFlow4 : carry F 4 = 0 := by
    change (F 3 + carry F 3) / 10 = 0
    rw [hFlow3]
    rcases hBranches with h8 | h18 <;> omega
  have hFifth := P196.Prefix10176.FifthChain7114.physical_fifth_chain_correlations
    C D E F Q W hW haC hCD hDE hEF hFQ
    hzC hzD hgE hzF hCp hDp hEp hFp hQp hQset
  have hEightInputs (h8 : Q 3 = 8) :
      10 ≤ C 4 ∧ C 4 ≤ 13 ∧ carry D (W - 4) = 0 ∧ E 3 = 13 := by
    have hRange : 10 ≤ C 4 ∧ C 4 ≤ 13 := by
      rcases hFifth.2 with h1 | h2 | h3 | h4 | h5 <;> omega
    have hHead : carry D (W - 4) = 0 ∧ E 3 = 13 := by
      rcases hBranches with hb8 | hb18 <;> omega
    exact ⟨hRange.1, hRange.2, hHead.1, hHead.2⟩
  have haD := physical_step_admissible C D W W haC hCD
  have haE := physical_step_admissible D E W W haD hDE
  have haF := physical_step_admissible E F W (W + 1) haE hEF
  have haQ := physical_step_admissible F Q (W + 1) (W + 1) haF hFQ
  have hF4le := haF.2.2.1 4 (by omega)
  have hCa := carry_bounded C W haC.2.2.1 (W - 5) (by omega)
  have hDb := carry_bounded D W haD.2.2.1 (W - 5) (by omega)
  have hEc := carry_bounded E W haE.2.2.1 (W - 5) (by omega)
  have hFd := carry_bounded F (W + 1) haF.2.2.1 (W - 4) (by omega)
  have hQin := carry_bounded Q (W + 1) haQ.2.2.1 (W - 4) (by omega)
  have hiC3 : W - 1 - 3 = W - 4 := by omega
  have hiC4 : W - 1 - 4 = W - 5 := by omega
  have hiFout : W + 1 - 4 = W - 3 := by omega
  have hiFin : W + 1 - 1 - 4 = W - 4 := by omega
  have htC : 1 = (C 4 + carry C (W - 5)) / 10 := by
    simpa only [hiC4, hCout] using (local_facts C W 4 haC (by omega)).high_eq
  have htD : carry D (W - 4) = (D 4 + carry D (W - 5)) / 10 := by
    simpa only [hiC4] using (local_facts D W 4 haD (by omega)).high_eq
  have htE : carry E (W - 4) = (E 4 + carry E (W - 5)) / 10 := by
    simpa only [hiC4] using (local_facts E W 4 haE (by omega)).high_eq
  have htF : 1 = (F 4 + carry F (W - 4)) / 10 := by
    simpa only [hiFout, hiFin, hFout] using
      (local_facts F (W + 1) 4 haF (by omega)).high_eq
  have htQ : carry Q (W - 3) = (Q 4 + carry Q (W - 4)) / 10 := by
    simpa only [hiFout, hiFin] using
      (local_facts Q (W + 1) 4 haQ (by omega)).high_eq
  have hCD4 : D 4 = (C 4 + 1) % 10 + (C 4 + carry C (W - 5)) % 10 := by
    simpa only [hClow4, hiC4] using
      physical_nongrowth C D W W 4 hCD haC hzC (by omega)
  have hDE4 : E 4 = (D 4 + 1) % 10 + (D 4 + carry D (W - 5)) % 10 := by
    simpa only [hDlow4, hiC4] using
      physical_nongrowth D E W W 4 hDE haD hzD (by omega)
  have hEF4 : F 4 = (E 4 + 1) % 10 + (E 3 + carry E (W - 4)) % 10 := by
    have he := physical_growth_shifted E F W (W + 1) 3 hEF haE hgE (by omega)
    change F 4 = (E 4 + carry E 4) % 10 +
      (E 3 + carry E (W - 1 - 3)) % 10 at he
    simpa only [hElow4, hiC3] using he
  have hFQ4 : Q 4 = F 4 % 10 + (F 4 + carry F (W - 4)) % 10 := by
    simpa only [hFlow4, Nat.add_zero, hiFin] using
      physical_nongrowth F Q (W + 1) (W + 1) 4 hFQ haF hzF (by omega)
  obtain ⟨hFmin, hQmax⟩ := nongrowth_output_bounds
    (F 4) (Q 4) (carry F (W - 4)) hF4le hFd htF hFQ4
  refine ⟨⟨hCout, hFout, hClow4, hDlow4, hElow4, hFlow4⟩,
    ⟨htC, hCD4, htD, hDE4, htE, hEF4, htF, hFQ4, htQ⟩,
    ⟨hFmin, hF4le, hQmax, hFd⟩, ?_, ?_, ?_⟩
  · intro h8
    obtain ⟨hXlo, hXhi, hDzero, hE13⟩ := hEightInputs h8
    have htDzero : 0 = (D 4 + carry D (W - 5)) / 10 := by
      simpa only [hDzero] using htD
    have hEF8 : F 4 = (E 4 + 1) % 10 + (13 + carry E (W - 4)) % 10 := by
      simpa only [hE13] using hEF4
    have hs := eight_fifth_scalar (C 4) (D 4) (E 4) (F 4) (Q 4)
      (carry C (W - 5)) (carry D (W - 5)) (carry E (W - 5))
      (carry F (W - 4)) (carry E (W - 4))
      hXlo hXhi hCa hDb hEc hFd hEoutBound
      htC hCD4 htDzero hDE4 htE hEF8 htF hFQ4
    have hQlow4 : carry Q 4 = 0 := by
      change (Q 3 + carry Q 3) / 10 = 0
      rw [h8, hQlow3]
    exact ⟨hXlo, hXhi, hDzero, hE13, hs.1, hs.2.1, hQlow4⟩
  · intro h18
    have hRange : 14 ≤ C 4 ∧ C 4 ≤ 18 := by
      rcases hFifth.2 with h1 | h2 | h3 | h4 | h5 <;> omega
    have hHead : carry D (W - 4) = 1 ∧ E 3 = 18 := by
      rcases hBranches with hb8 | hb18 <;> omega
    have hQlow4 : carry Q 4 = 1 := by
      change (Q 3 + carry Q 3) / 10 = 1
      rw [h18, hQlow3]
    exact ⟨hRange.1, hRange.2, hHead.1, hHead.2, hQlow4⟩
  · intro h8 hNotZero hNotFour hNotFive hNotNine
    obtain ⟨hXlo, hXhi, hDzero, hE13⟩ := hEightInputs h8
    have htDzero : 0 = (D 4 + carry D (W - 5)) / 10 := by
      simpa only [hDzero] using htD
    have hEF8 : F 4 = (E 4 + 1) % 10 + (13 + carry E (W - 4)) % 10 := by
      simpa only [hE13] using hEF4
    have hs := eight_fifth_scalar (C 4) (D 4) (E 4) (F 4) (Q 4)
      (carry C (W - 5)) (carry D (W - 5)) (carry E (W - 5))
      (carry F (W - 4)) (carry E (W - 4))
      hXlo hXhi hCa hDb hEc hFd hEoutBound
      htC hCD4 htDzero hDE4 htE hEF8 htF hFQ4
    have hFamilies := hs.2.2 hNotZero hNotFour hNotFive hNotNine
    have hNotTwelve : C 4 ≠ 12 := by
      rcases hFamilies with h1 | h2 | h3 | h4 | h5 <;> omega
    have hQchoices : Q 4 = 1 ∨ Q 4 = 2 ∨ Q 4 = 3 ∨ Q 4 = 6 ∨ Q 4 = 7 := by
      rcases hFamilies with h1 | h2 | h3 | h4 | h5 <;> omega
    have hQsmall : Q 4 + carry Q (W - 4) < 10 := by
      rcases hQchoices with h1 | h2 | h3 | h6 | h7 <;> omega
    have hQzero : carry Q (W - 3) = 0 := htQ.trans (Nat.div_eq_of_lt hQsmall)
    exact ⟨hNotTwelve, hQchoices, hQzero, hFamilies⟩

#print axioms physical_eight_eighteen_fifth_output

end P196.Prefix10176.EightEighteenFifthOutput
