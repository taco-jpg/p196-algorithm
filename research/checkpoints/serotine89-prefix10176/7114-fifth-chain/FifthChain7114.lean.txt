import P196.Prefix10176.FourthChain7114

/-! SOURCE_ONLY_UNCOMPILED. The accepted fourth classification is consumed
directly on the SAME physical history. W>=5 retains overlapping cuts.
The explicit future-product premise is not reproved. No realization,
earlier-A predecessor, or all-time exclusion claim. Outside active gates. -/

namespace P196.Prefix10176.FifthChain7114

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem case16_fifth_range
    (X Y Z a b c : Nat)
    (_hXle : X ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hX : 1 = (X + a) / 10)
    (_hY : Y = (X + 1) % 10 + (X + a) % 10)
    (_hDY : 0 = (Y + b) / 10)
    (_hZ : Z = (Y + 1) % 10 + (Y + b) % 10)
    (_hEZ : 1 = (Z + c) / 10) :
    11 ≤ X ∧ X ≤ 14 := by
  have hYle : Y ≤ 9 := by omega
  have hZge : 9 ≤ Z := by omega
  have hYge : 4 ≤ Y := by omega
  have hXge : 9 ≤ X := by omega
  have haCases : a = 0 ∨ a = 1 := by omega
  constructor
  · by_cases hGood : 11 ≤ X
    · exact hGood
    · have hCases : X = 9 ∨ X = 10 := by omega
      rcases hCases with hx | hx <;> rcases haCases with ha0 | ha1
      all_goals simp_all
  · by_cases hGood : X ≤ 14
    · exact hGood
    · have hCases : X = 15 ∨ X = 16 ∨ X = 17 ∨ X = 18 := by omega
      rcases hCases with hx | hx | hx | hx <;> rcases haCases with ha0 | ha1
      all_goals simp_all

private theorem case17_eight_fifth_range
    (X Y Z U a b c d e : Nat)
    (_hXle : X ≤ 18) (_hYle : Y ≤ 18) (_hZle : Z ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hd : d ≤ 1) (_he : e ≤ 1)
    (_hX : 1 = (X + a) / 10)
    (_hY : Y = (X + 1) % 10 + (X + a) % 10)
    (_hDY : 0 = (Y + b) / 10)
    (_hZ : Z = (Y + 1) % 10 + (Y + b) % 10)
    (_hEZ : e = (Z + c) / 10)
    (_hU : U = (Z + 1) % 10 + (13 + e) % 10)
    (_hFU : 1 = (U + d) / 10) :
    10 ≤ X ∧ X ≤ 13 := by
  have hYsmall : Y ≤ 9 := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  have hZcases : (5 ≤ Z ∧ Z ≤ 8) ∨ (14 ≤ Z ∧ Z ≤ 18) := by
    rcases heCases with he0 | he1 <;> omega
  have hYcases : Y = 2 ∨ Y = 3 ∨ Y = 6 ∨ Y = 7 ∨ Y = 8 := by omega
  omega

private theorem case17_nine_fifth_range
    (X Y Z U a b c d e : Nat)
    (_hXle : X ≤ 18) (_hYle : Y ≤ 18) (_hZle : Z ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hd : d ≤ 1) (_he : e ≤ 1)
    (_hX : 1 = (X + a) / 10)
    (_hY : Y = (X + 1) % 10 + (X + a) % 10)
    (_hDY : 1 = (Y + b) / 10)
    (_hZ : Z = (Y + 1) % 10 + (Y + b) % 10)
    (_hEZ : e = (Z + c) / 10)
    (_hU : U = (Z + 1) % 10 + (14 + e) % 10)
    (_hFU : 0 = (U + d) / 10) :
    14 ≤ X ∧ X ≤ 17 := by
  have hYlarge : 9 ≤ Y := by omega
  have heCases : e = 0 ∨ e = 1 := by omega
  have hZcases : (Z ≤ 4) ∨ (9 ≤ Z ∧ Z ≤ 13) := by
    rcases heCases with he0 | he1 <;> omega
  have hYcases : Y = 9 ∨ Y = 10 ∨ Y = 11 ∨ Y = 14 ∨ Y = 15 ∨ Y = 16 := by omega
  omega

private theorem case18_seventeen_fifth_range
    (X Y Z U a b c d e : Nat)
    (_hXle : X ≤ 18) (_hYle : Y ≤ 18) (_hZle : Z ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (_hd : d ≤ 1) (_he : e ≤ 1)
    (_hX : 1 = (X + a) / 10)
    (_hY : Y = (X + 1) % 10 + (X + a) % 10)
    (_hDY : 1 = (Y + b) / 10)
    (_hZ : Z = (Y + 1) % 10 + (Y + b) % 10)
    (_hEZ : e = (Z + c) / 10)
    (_hU : U = (Z + 1) % 10 + (18 + e) % 10)
    (_hFU : 0 = (U + d) / 10) :
    X = 14 ∨ X = 16 := by
  have heCases : e = 0 ∨ e = 1 := by omega
  have hZcases : Z = 0 ∨ Z = 9 := by
    rcases heCases with he0 | he1 <;> omega
  have hYcases : Y = 9 ∨ Y = 14 := by omega
  omega

theorem physical_fifth_chain_correlations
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
    (hQ3 : Q 3 = 8 ∨ Q 3 = 9 ∨ Q 3 = 17 ∨ Q 3 = 18) :
    10 ≤ C 4 ∧
      ((C 3 = 16 ∧ Q 3 = 9 ∧ 11 ≤ C 4 ∧ C 4 ≤ 14) ∨
       (C 3 = 17 ∧ Q 3 = 8 ∧ 10 ≤ C 4 ∧ C 4 ≤ 13) ∨
       (C 3 = 17 ∧ Q 3 = 9 ∧ 14 ≤ C 4 ∧ C 4 ≤ 17) ∨
       (C 3 = 18 ∧ Q 3 = 17 ∧ (C 4 = 14 ∨ C 4 = 16)) ∨
       (C 3 = 18 ∧ Q 3 = 18 ∧ 14 ≤ C 4 ∧ C 4 ≤ 18)) := by
  have hFourth := P196.Prefix10176.FourthChain7114.physical_fourth_chain_correlations
    C D E F Q W (by omega) haC hCD hDE hEF hFQ
    hzC hzD hgE hzF hCp hDp hEp hFp hQp hQ3
  rcases hFourth with ⟨hCout, hEoutBound, hClow3, hDlow3, hElow3,
    _hFlow3, _hQlow3, _hCback3, _hDback3, _hEback2, _hEback3, _hFback2, hcases⟩
  have haD := physical_step_admissible C D W W haC hCD
  have haE := physical_step_admissible D E W W haD hDE
  have haF := physical_step_admissible E F W (W + 1) haE hEF
  obtain ⟨hC3ge, hD3ge⟩ : 16 ≤ C 3 ∧ 14 ≤ D 3 := by
    rcases hcases with ⟨hC16, hD14, _⟩ | ⟨hC17, hD16, _⟩ |
      ⟨hC17, hD16, _⟩ | ⟨hC18, hD18, _⟩ <;> omega
  have hC3le := haC.2.2.1 3 (by omega)
  have hD3le := haD.2.2.1 3 (by omega)
  have hC4le := haC.2.2.1 4 (by omega)
  have hD4le := haD.2.2.1 4 (by omega)
  have hE4le := haE.2.2.1 4 (by omega)
  have hCa := carry_bounded C W haC.2.2.1 (W - 5) (by omega)
  have hDb := carry_bounded D W haD.2.2.1 (W - 5) (by omega)
  have hEc := carry_bounded E W haE.2.2.1 (W - 5) (by omega)
  have hFd := carry_bounded F (W + 1) haF.2.2.1 (W - 4) (by omega)
  have hClow4 : carry C 4 = 1 := by
    change (C 3 + carry C 3) / 10 = 1
    rw [hClow3]
    omega
  have hDlow4 : carry D 4 = 1 := by
    change (D 3 + carry D 3) / 10 = 1
    rw [hDlow3]
    omega
  have hElow4 : carry E 4 = E 3 / 10 := by
    change (E 3 + carry E 3) / 10 = E 3 / 10
    simp only [hElow3, Nat.add_zero]
  have hi4 : W - 1 - 3 = W - 4 := by omega
  have hi5 : W - 1 - 4 = W - 5 := by omega
  have hiFout : W + 1 - 4 = W - 3 := by omega
  have hiFin : W + 1 - 1 - 4 = W - 4 := by omega
  have hCD4 : D 4 = (C 4 + 1) % 10 + (C 4 + carry C (W - 5)) % 10 := by
    simpa only [hClow4, hi5] using
      physical_nongrowth C D W W 4 hCD haC hzC (by omega)
  have hDE4 : E 4 = (D 4 + 1) % 10 + (D 4 + carry D (W - 5)) % 10 := by
    simpa only [hDlow4, hi5] using
      physical_nongrowth D E W W 4 hDE haD hzD (by omega)
  have hEF4 : F 4 = (E 4 + E 3 / 10) % 10 +
      (E 3 + carry E (W - 4)) % 10 := by
    have he := physical_growth_shifted E F W (W + 1) 3 hEF haE hgE (by omega)
    change F 4 = (E 4 + carry E 4) % 10 + (E 3 + carry E (W - 1 - 3)) % 10 at he
    simpa only [hElow4, hi4] using he
  have htC : 1 = (C 4 + carry C (W - 5)) / 10 := by
    simpa only [hi5, hCout] using (local_facts C W 4 haC (by omega)).high_eq
  have htD : carry D (W - 4) = (D 4 + carry D (W - 5)) / 10 := by
    simpa only [hi5] using (local_facts D W 4 haD (by omega)).high_eq
  have htE : carry E (W - 4) = (E 4 + carry E (W - 5)) / 10 := by
    simpa only [hi5] using (local_facts E W 4 haE (by omega)).high_eq
  have htF : carry F (W - 3) = (F 4 + carry F (W - 4)) / 10 := by
    simpa only [hiFout, hiFin] using (local_facts F (W + 1) 4 haF (by omega)).high_eq
  rcases hcases with h16 | h17eight | h17nine | h18
  · rcases h16 with ⟨hC16, _hD14, _hE9, _hF9, hQ9, hDout, hEout, _hFout⟩
    rw [hDout] at htD
    rw [hEout] at htE
    have hr := case16_fifth_range (C 4) (D 4) (E 4)
      (carry C (W - 5)) (carry D (W - 5)) (carry E (W - 5))
      hC4le hCa hDb hEc htC hCD4 htD hDE4 htE
    refine ⟨Nat.le_trans (by decide : 10 ≤ 11) hr.1, ?_⟩
    left
    exact ⟨hC16, hQ9, hr⟩
  · rcases h17eight with ⟨hC17, _hD16, hE, _hF, hQ, hDout, hFout⟩
    rw [hDout] at htD
    rw [hFout] at htF
    have he : F 4 = (E 4 + 1) % 10 + (13 + carry E (W - 4)) % 10 := by
      simpa [hE] using hEF4
    have hr := case17_eight_fifth_range (C 4) (D 4) (E 4) (F 4)
      (carry C (W - 5)) (carry D (W - 5)) (carry E (W - 5))
      (carry F (W - 4)) (carry E (W - 4))
      hC4le hD4le hE4le hCa hDb hEc hFd hEoutBound
      htC hCD4 htD hDE4 htE he htF
    refine ⟨hr.1, ?_⟩
    right
    left
    exact ⟨hC17, hQ, hr⟩
  · rcases h17nine with ⟨hC17, _hD16, hE, _hF, hQ, hDout, hFout⟩
    rw [hDout] at htD
    rw [hFout] at htF
    have he : F 4 = (E 4 + 1) % 10 + (14 + carry E (W - 4)) % 10 := by
      simpa [hE] using hEF4
    have hr := case17_nine_fifth_range (C 4) (D 4) (E 4) (F 4)
      (carry C (W - 5)) (carry D (W - 5)) (carry E (W - 5))
      (carry F (W - 4)) (carry E (W - 4))
      hC4le hD4le hE4le hCa hDb hEc hFd hEoutBound
      htC hCD4 htD hDE4 htE he htF
    refine ⟨Nat.le_trans (by decide : 10 ≤ 14) hr.1, ?_⟩
    right
    right
    left
    exact ⟨hC17, hQ, hr⟩
  · rcases h18 with ⟨hC18, _hD18, hE18, _hF8, hDout, hQcases⟩
    rw [hDout] at htD
    have he : F 4 = (E 4 + 1) % 10 + (18 + carry E (W - 4)) % 10 := by
      simpa [hE18] using hEF4
    rcases hQcases with ⟨hQ17, hFout⟩ | ⟨hQ18, _hFout⟩
    · rw [hFout] at htF
      have hr := case18_seventeen_fifth_range (C 4) (D 4) (E 4) (F 4)
        (carry C (W - 5)) (carry D (W - 5)) (carry E (W - 5))
        (carry F (W - 4)) (carry E (W - 4))
        hC4le hD4le hE4le hCa hDb hEc hFd hEoutBound
        htC hCD4 htD hDE4 htE he htF
      have hTen : 10 ≤ C 4 := by
        rcases hr with h14 | h16 <;> omega
      refine ⟨hTen, ?_⟩
      right
      right
      right
      left
      exact ⟨hC18, hQ17, hr⟩
    · have hDge : 9 ≤ D 4 := by omega
      have hCge : 9 ≤ C 4 := by omega
      have hCaCases : carry C (W - 5) = 0 ∨ carry C (W - 5) = 1 := by omega
      have hLower : 14 ≤ C 4 := by
        by_cases hGood : 14 ≤ C 4
        · exact hGood
        · have hCases : C 4 = 9 ∨ C 4 = 10 ∨ C 4 = 11 ∨ C 4 = 12 ∨ C 4 = 13 := by omega
          rcases hCases with hx | hx | hx | hx | hx <;>
            rcases hCaCases with ha0 | ha1
          all_goals simp_all
      have hr : 14 ≤ C 4 ∧ C 4 ≤ 18 := ⟨hLower, hC4le⟩
      refine ⟨Nat.le_trans (by decide : 10 ≤ 14) hr.1, ?_⟩
      right
      right
      right
      right
      exact ⟨hC18, hQ18, hr⟩

#print axioms physical_fifth_chain_correlations

end P196.Prefix10176.FifthChain7114
