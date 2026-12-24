import P196.Prefix10176.FourthChain7114

/-! SOURCE_ONLY_UNCOMPILED. Exact fifth-column consequence of the accepted
7114 fourth chain with Q3=17. Every cut belongs to the same original row.
This does not use pending FifthChain7114, a new predecessor, or a future
palindrome assumption. No actual196 exclusion is asserted. -/

namespace P196.Prefix10176.SparseSeventeenForward

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem sparse_fifth_scalar
    (Z U V e c d : Nat)
    (_hZle : Z ≤ 18) (_he : e ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hE : e = (Z + c) / 10)
    (_hF : U = (Z + 1) % 10 + (18 + e) % 10)
    (_hFU : 0 = (U + d) / 10)
    (_hQ : V = U % 10 + (U + d) % 10) :
    (U = 8 ∧ V = 16 ∧ d = 0) ∨
    (U = 8 ∧ V = 17 ∧ d = 1) ∨
    (U = 9 ∧ V = 18 ∧ d = 0) := by
  have heCases : e = 0 ∨ e = 1 := by omega
  rcases heCases with he0 | he1
  · have hZcases : Z = 0 ∨ Z = 9 := by omega
    rcases hZcases with hZ0 | hZ9
    · have hU : U = 9 := by omega
      right
      right
      omega
    · have hU : U = 8 := by omega
      have hdCases : d = 0 ∨ d = 1 := by omega
      rcases hdCases with hd0 | hd1
      · left
        omega
      · right
        left
        omega
  · have hZ9 : Z = 9 := by omega
    have hU : U = 9 := by omega
    right
    right
    omega

private theorem sparse_no_eighteen_refinement
    (X Y Z U a b c e : Nat)
    (_hXle : X ≤ 18) (_hYle : Y ≤ 18) (_hZle : Z ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1) (_he : e ≤ 1)
    (_hX : 1 = (X + a) / 10)
    (_hY : Y = (X + 1) % 10 + (X + a) % 10)
    (_hDY : 1 = (Y + b) / 10)
    (_hZ : Z = (Y + 1) % 10 + (Y + b) % 10)
    (_hEZ : e = (Z + c) / 10)
    (_hU : U = (Z + 1) % 10 + (18 + e) % 10)
    (_hU8 : U = 8) :
    X = 16 ∧ Y = 14 ∧ Z = 9 ∧ a = 1 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  have he0 : e = 0 := by
    have heCases : e = 0 ∨ e = 1 := by omega
    rcases heCases with he0 | he1
    · exact he0
    · omega
  have hZ9 : Z = 9 := by omega
  have hc0 : c = 0 := by omega
  have hYge : 10 ≤ Y := by
    by_cases hGood : 10 ≤ Y
    · exact hGood
    · have hY9 : Y = 9 := by omega
      have hb1 : b = 1 := by omega
      omega
  have hYdiv : (Y + 1) / 10 = 1 := by omega
  have hY14 : Y = 14 := by omega
  have hb0 : b = 0 := by omega
  have hXge : 10 ≤ X := by
    by_cases hGood : 10 ≤ X
    · exact hGood
    · have hX9 : X = 9 := by omega
      have ha1 : a = 1 := by omega
      omega
  have hXdiv : (X + 1) / 10 = 1 := by omega
  have hX16 : X = 16 := by omega
  have ha1 : a = 1 := by omega
  exact ⟨hX16, hY14, hZ9, ha1, hb0, hc0, he0⟩

theorem physical_sparse_seventeen_fifth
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
    (hQ17 : Q 3 = 17) :
    (Q 4 = 16 ∨ Q 4 = 17 ∨ Q 4 = 18) ∧
    carry Q 4 = 1 ∧ carry Q (W - 3) = 1 ∧
    ((F 4 = 8 ∧ Q 4 = 16 ∧ carry F (W - 4) = 0) ∨
     (F 4 = 8 ∧ Q 4 = 17 ∧ carry F (W - 4) = 1) ∨
     (F 4 = 9 ∧ Q 4 = 18 ∧ carry F (W - 4) = 0)) ∧
    (Q 4 ≠ 18 →
      C 4 = 16 ∧ D 4 = 14 ∧ E 4 = 9 ∧ F 4 = 8 ∧
      carry C (W - 5) = 1 ∧ carry D (W - 5) = 0 ∧
      carry E (W - 5) = 0 ∧ carry E (W - 4) = 0) := by
  have hFourth := P196.Prefix10176.FourthChain7114.physical_fourth_chain_correlations
    C D E F Q W (by omega) haC hCD hDE hEF hFQ
    hzC hzD hgE hzF hCp hDp hEp hFp hQp (Or.inr (Or.inr (Or.inl hQ17)))
  rcases hFourth with ⟨hCout, hEoutBound, hClow3, hDlow3, hElow3,
    hFlow3, hQlow3, _hCback3, _hDback3, _hEback2, _hEback3, _hFback2, hcases⟩
  obtain ⟨hC18, hD18, hE18, hF8, hDout, hFout⟩ :
      C 3 = 18 ∧ D 3 = 18 ∧ E 3 = 18 ∧ F 3 = 8 ∧
      carry D (W - 4) = 1 ∧ carry F (W - 3) = 0 := by
    rcases hcases with h16 | h17eight | h17nine | h18
    · omega
    · omega
    · omega
    · rcases h18 with ⟨hC18, hD18, hE18, hF8, hDout, hQcases⟩
      rcases hQcases with ⟨_hQ17, hFout⟩ | ⟨hQ18, _hFout⟩
      · exact ⟨hC18, hD18, hE18, hF8, hDout, hFout⟩
      · omega
  have haD := physical_step_admissible C D W W haC hCD
  have haE := physical_step_admissible D E W W haD hDE
  have haF := physical_step_admissible E F W (W + 1) haE hEF
  have haQ := physical_step_admissible F Q (W + 1) (W + 1) haF hFQ
  have hC4le := haC.2.2.1 4 (by omega)
  have hD4le := haD.2.2.1 4 (by omega)
  have hE4le := haE.2.2.1 4 (by omega)
  have hCa := carry_bounded C W haC.2.2.1 (W - 5) (by omega)
  have hDb := carry_bounded D W haD.2.2.1 (W - 5) (by omega)
  have hEc := carry_bounded E W haE.2.2.1 (W - 5) (by omega)
  have hFd := carry_bounded F (W + 1) haF.2.2.1 (W - 4) (by omega)
  have hClow4 : carry C 4 = 1 := by
    change (C 3 + carry C 3) / 10 = 1
    rw [hC18, hClow3]
  have hDlow4 : carry D 4 = 1 := by
    change (D 3 + carry D 3) / 10 = 1
    rw [hD18, hDlow3]
  have hElow4 : carry E 4 = 1 := by
    change (E 3 + carry E 3) / 10 = 1
    rw [hE18, hElow3]
  have hFlow4 : carry F 4 = 0 := by
    change (F 3 + carry F 3) / 10 = 0
    rw [hF8, hFlow3]
  have hQlow4 : carry Q 4 = 1 := by
    change (Q 3 + carry Q 3) / 10 = 1
    rw [hQ17, hQlow3]
  have hi4 : W - 1 - 3 = W - 4 := by omega
  have hi5 : W - 1 - 4 = W - 5 := by omega
  have hiOut : W + 1 - 4 = W - 3 := by omega
  have hiIn : W + 1 - 1 - 4 = W - 4 := by omega
  have hEF4 : F 4 = (E 4 + 1) % 10 + (18 + carry E (W - 4)) % 10 := by
    have he := physical_growth_shifted E F W (W + 1) 3 hEF haE hgE (by omega)
    change F 4 = (E 4 + carry E 4) % 10 + (E 3 + carry E (W - 1 - 3)) % 10 at he
    simpa only [hElow4, hE18, hi4] using he
  have hFQ4 : Q 4 = F 4 % 10 + (F 4 + carry F (W - 4)) % 10 := by
    simpa only [hFlow4, Nat.add_zero, hiIn] using
      physical_nongrowth F Q (W + 1) (W + 1) 4 hFQ haF hzF (by omega)
  have htE : carry E (W - 4) = (E 4 + carry E (W - 5)) / 10 := by
    simpa only [hi5] using (local_facts E W 4 haE (by omega)).high_eq
  have htF : 0 = (F 4 + carry F (W - 4)) / 10 := by
    simpa only [hiOut, hiIn, hFout] using
      (local_facts F (W + 1) 4 haF (by omega)).high_eq
  have hs := sparse_fifth_scalar (E 4) (F 4) (Q 4)
    (carry E (W - 4)) (carry E (W - 5)) (carry F (W - 4))
    hE4le hEoutBound hEc hFd htE hEF4 htF hFQ4
  have hQ4cases : Q 4 = 16 ∨ Q 4 = 17 ∨ Q 4 = 18 := by
    rcases hs with h16 | h17 | h18 <;> omega
  have hQin := carry_bounded Q (W + 1) haQ.2.2.1 (W - 4) (by omega)
  have htQ : carry Q (W - 3) = (Q 4 + carry Q (W - 4)) / 10 := by
    simpa only [hiOut, hiIn] using (local_facts Q (W + 1) 4 haQ (by omega)).high_eq
  have hQhigh : carry Q (W - 3) = 1 := by
    rcases hQ4cases with h16 | h17 | h18 <;> omega
  have hCD4 : D 4 = (C 4 + 1) % 10 + (C 4 + carry C (W - 5)) % 10 := by
    simpa only [hClow4, hi5] using
      physical_nongrowth C D W W 4 hCD haC hzC (by omega)
  have hDE4 : E 4 = (D 4 + 1) % 10 + (D 4 + carry D (W - 5)) % 10 := by
    simpa only [hDlow4, hi5] using
      physical_nongrowth D E W W 4 hDE haD hzD (by omega)
  have htC : 1 = (C 4 + carry C (W - 5)) / 10 := by
    simpa only [hi5, hCout] using (local_facts C W 4 haC (by omega)).high_eq
  have htD : 1 = (D 4 + carry D (W - 5)) / 10 := by
    simpa only [hi5, hDout] using (local_facts D W 4 haD (by omega)).high_eq
  refine ⟨hQ4cases, hQlow4, hQhigh, hs, ?_⟩
  intro hQne
  have hF4eight : F 4 = 8 := by
    rcases hs with h16 | h17 | h18 <;> omega
  obtain ⟨hC4, hD4, hE4, hA, hB, hC, hE⟩ :=
    sparse_no_eighteen_refinement (C 4) (D 4) (E 4) (F 4)
      (carry C (W - 5)) (carry D (W - 5)) (carry E (W - 5)) (carry E (W - 4))
      hC4le hD4le hE4le hCa hDb hEc hEoutBound
      htC hCD4 htD hDE4 htE hEF4 hF4eight
  exact ⟨hC4, hD4, hE4, hF4eight, hA, hB, hC, hE⟩

#print axioms physical_sparse_seventeen_fifth

end P196.Prefix10176.SparseSeventeenForward

