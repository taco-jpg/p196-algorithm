import P196.Prefix10176.SparseSeventeenForward

/-! SOURCE_ONLY_COMPLETE_UNCOMPILED. Accepted SparseSeventeenForward supplies
the fifth refinement. Every physical row, width, and carry cut is shared. This file
propagates only the requested backward columns5/6 constraints. It does
not assert a future adjacency exclusion or an ordinary196 wrapper.
No native process has been invoked for this source. -/

namespace P196.Prefix10176.SparseSeventeenNextColumns

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem zero_growth_propagation
    (Z U V c d : Nat)
    (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hZQuot : 0 = (Z + c) / 10)
    (_hU : U = (Z + 1) % 10 + 9)
    (_hUQuot : 0 = (U + d) / 10)
    (_hV : V = U % 10 + (U + d) % 10) :
    Z = 9 ∧ U = 9 ∧ V = 18 ∧ c = 0 ∧ d = 0 := by
  have hZCases : Z = 0 ∨ Z = 1 ∨ Z = 2 ∨ Z = 3 ∨ Z = 4 ∨
      Z = 5 ∨ Z = 6 ∨ Z = 7 ∨ Z = 8 ∨ Z = 9 := by
    clear _hc _hd _hU _hUQuot _hV
    omega
  have hcCases : c = 0 ∨ c = 1 := by
    clear hZCases _hd _hZQuot _hU _hUQuot _hV
    omega
  have hdCases : d = 0 ∨ d = 1 := by
    clear hZCases hcCases _hc _hZQuot _hU _hUQuot _hV
    omega
  rcases hZCases with _hZ0 | _hZ1 | _hZ2 | _hZ3 | _hZ4 |
    _hZ5 | _hZ6 | _hZ7 | _hZ8 | _hZ9 <;>
    rcases hcCases with _hc0 | _hc1 <;>
    rcases hdCases with _hd0 | _hd1 <;>
    subst Z <;> subst c <;> subst d <;> subst U <;> subst V <;> omega

private theorem refined_no_one
    (Y Z U V b c d : Nat)
    (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hYQuot : 0 = (Y + b) / 10)
    (_hZ : Z = (Y + 1) % 10 + (Y + b) % 10)
    (_hZQuot : 0 = (Z + c) / 10)
    (_hU : U = (Z + 1) % 10 + 9)
    (_hV : V = U % 10 + (U + d) % 10) :
    V ≠ 1 := by
  have hYCases : Y = 0 ∨ Y = 1 ∨ Y = 2 ∨ Y = 3 ∨ Y = 4 ∨
      Y = 5 ∨ Y = 6 ∨ Y = 7 ∨ Y = 8 ∨ Y = 9 := by
    clear _hb _hc _hd _hZ _hZQuot _hU _hV
    omega
  have hbCases : b = 0 ∨ b = 1 := by
    clear hYCases _hc _hd _hYQuot _hZ _hZQuot _hU _hV
    omega
  have hcCases : c = 0 ∨ c = 1 := by
    clear hYCases hbCases _hb _hd _hYQuot _hZ _hZQuot _hU _hV
    omega
  have hdCases : d = 0 ∨ d = 1 := by
    clear hYCases hbCases hcCases _hb _hc _hYQuot _hZ _hZQuot _hU _hV
    omega
  intro _hVOne
  rcases hYCases with _hY0 | _hY1 | _hY2 | _hY3 | _hY4 |
    _hY5 | _hY6 | _hY7 | _hY8 | _hY9 <;>
    rcases hbCases with _hb0 | _hb1 <;>
    rcases hcCases with _hc0 | _hc1 <;>
    rcases hdCases with _hd0 | _hd1 <;>
    subst Y <;> subst b <;> subst c <;> subst d <;>
    subst Z <;> subst U <;> subst V <;> omega

private theorem refined_ten
    (X Y Z U a b c d : Nat)
    (_hX : X ≤ 18)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1) (_hd : d ≤ 1)
    (_hXQuot : 1 = (X + a) / 10)
    (_hY : Y = (X + 1) % 10 + (X + a) % 10)
    (_hYQuot : 0 = (Y + b) / 10)
    (_hZ : Z = (Y + 1) % 10 + (Y + b) % 10)
    (_hZQuot : 0 = (Z + c) / 10)
    (_hU : U = (Z + 1) % 10 + 9)
    (_hTen : 10 = U % 10 + (U + d) % 10) :
    X = 10 ∧ Y = 2 ∧ Z = 5 ∧ U = 15 ∧ a = 1 ∧ b = 0 ∧ d = 0 := by
  have hXCases : X = 9 ∨ X = 10 ∨ X = 11 ∨ X = 12 ∨ X = 13 ∨
      X = 14 ∨ X = 15 ∨ X = 16 ∨ X = 17 ∨ X = 18 := by
    clear _hb _hc _hd _hY _hYQuot _hZ _hZQuot _hU _hTen
    omega
  have haCases : a = 0 ∨ a = 1 := by
    clear hXCases _hX _hb _hc _hd _hXQuot _hY _hYQuot _hZ _hZQuot _hU _hTen
    omega
  have hbCases : b = 0 ∨ b = 1 := by
    clear hXCases haCases _hX _ha _hc _hd _hXQuot _hY _hYQuot _hZ _hZQuot _hU _hTen
    omega
  have hcCases : c = 0 ∨ c = 1 := by
    clear hXCases haCases hbCases _hX _ha _hb _hd _hXQuot _hY _hYQuot _hZ _hZQuot _hU _hTen
    omega
  have hdCases : d = 0 ∨ d = 1 := by
    clear hXCases haCases hbCases hcCases _hX _ha _hb _hc _hXQuot _hY _hYQuot _hZ _hZQuot _hU _hTen
    omega
  rcases hXCases with _hX9 | _hX10 | _hX11 | _hX12 | _hX13 |
    _hX14 | _hX15 | _hX16 | _hX17 | _hX18 <;>
    rcases haCases with _ha0 | _ha1 <;>
    rcases hbCases with _hb0 | _hb1 <;>
    rcases hcCases with _hc0 | _hc1 <;>
    rcases hdCases with _hd0 | _hd1 <;>
    subst X <;> subst a <;> subst b <;> subst c <;> subst d <;>
    subst Y <;> subst Z <;> subst U <;> omega

theorem physical_sparse_seventeen_next_columns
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
    7 ≤ W ∧
    (Q 4 = 16 → Q 5 = 18 ∧ Q 6 = 18) ∧
    (Q 4 ≠ 18 → Q 5 ≠ 1) ∧
    (Q 4 = 17 → Q 5 = 10 →
      C 5 = 10 ∧ D 5 = 2 ∧ E 5 = 5 ∧ F 5 = 15 ∧
      carry C (W - 6) = 1 ∧ carry D (W - 6) = 0 ∧
      carry F (W - 5) = 0) := by
  have hFourth := P196.Prefix10176.FourthChain7114.physical_fourth_chain_correlations
    C D E F Q W (by omega) haC hCD hDE hEF hFQ
    hzC hzD hgE hzF hCp hDp hEp hFp hQp (Or.inr (Or.inr (Or.inl hQ17)))
  rcases hFourth with ⟨_hCout, _hEoutBound, hClow3, hDlow3, hElow3,
    hFlow3, _hQlow3, _hCback3, _hDback3, _hEback2, _hEback3, _hFback2, hcases⟩
  obtain ⟨hC18, hD18, hE18, hF8⟩ :
      C 3 = 18 ∧ D 3 = 18 ∧ E 3 = 18 ∧ F 3 = 8 := by
    rcases hcases with h16 | h17eight | h17nine | h18
    · omega
    · omega
    · omega
    · rcases h18 with ⟨hC18, hD18, hE18, hF8, _⟩
      exact ⟨hC18, hD18, hE18, hF8⟩
  have hW7 : 7 ≤ W := by
    by_cases hLarge : 7 ≤ W
    · exact hLarge
    · have hCases : W = 5 ∨ W = 6 := by omega
      rcases hCases with hFive | hSix
      · have hs := haC.2.2.2.1 1 (by omega)
        have hSame : C 1 = C 3 := by simpa only [hFive] using hs
        have hC1 := hCp.2.1
        omega
      · have hs := haC.2.2.2.1 2 (by omega)
        have hSame : C 2 = C 3 := by simpa only [hSix] using hs
        have hC2 := hCp.2.2
        omega
  have hForward := P196.Prefix10176.SparseSeventeenForward.physical_sparse_seventeen_fifth
    C D E F Q W hW haC hCD hDE hEF hFQ
    hzC hzD hgE hzF hCp hDp hEp hFp hQp hQ17
  rcases hForward with ⟨_hQ4cases, _hQlow4, _hQhigh, hF4cases, hRefine⟩
  have haD := physical_step_admissible C D W W haC hCD
  have haE := physical_step_admissible D E W W haD hDE
  have haF := physical_step_admissible E F W (W + 1) haE hEF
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
  have hConditional : ∀ (_hNe : Q 4 ≠ 18),
      (Q 4 = 16 → Q 5 = 18 ∧ Q 6 = 18) ∧ Q 5 ≠ 1 ∧
      (Q 5 = 10 →
        C 5 = 10 ∧ D 5 = 2 ∧ E 5 = 5 ∧ F 5 = 15 ∧
        carry C (W - 6) = 1 ∧ carry D (W - 6) = 0 ∧
        carry F (W - 5) = 0) := by
    intro hNe
    obtain ⟨hC4, hD4, hE4, hF4, hCcut5, hDcut5, hEcut5, _hEcut4⟩ :=
      hRefine hNe
    have hClow5 : carry C 5 = 1 := by
      change (C 4 + carry C 4) / 10 = 1
      rw [hC4, hClow4]
    have hDlow5 : carry D 5 = 1 := by
      change (D 4 + carry D 4) / 10 = 1
      rw [hD4, hDlow4]
    have hElow5 : carry E 5 = 1 := by
      change (E 4 + carry E 4) / 10 = 1
      rw [hE4, hElow4]
    have hFlow5 : carry F 5 = 0 := by
      change (F 4 + carry F 4) / 10 = 0
      rw [hF4, hFlow4]
    have hiE4 : W - 1 - 4 = W - 5 := by omega
    have hiE5 : W - 1 - 5 = W - 6 := by omega
    have hiFout5 : W + 1 - 5 = W - 4 := by omega
    have hiFin5 : W + 1 - 1 - 5 = W - 5 := by omega
    have hC5le := haC.2.2.1 5 (by omega)
    have hCa5 := carry_bounded C W haC.2.2.1 (W - 6) (by omega)
    have hDb5 := carry_bounded D W haD.2.2.1 (W - 6) (by omega)
    have hEc5 := carry_bounded E W haE.2.2.1 (W - 6) (by omega)
    have hFd5 := carry_bounded F (W + 1) haF.2.2.1 (W - 5) (by omega)
    have htC5 : 1 = (C 5 + carry C (W - 6)) / 10 := by
      simpa only [hiE5, hCcut5] using (local_facts C W 5 haC (by omega)).high_eq
    have htD5 : 0 = (D 5 + carry D (W - 6)) / 10 := by
      simpa only [hiE5, hDcut5] using (local_facts D W 5 haD (by omega)).high_eq
    have htE5 : 0 = (E 5 + carry E (W - 6)) / 10 := by
      simpa only [hiE5, hEcut5] using (local_facts E W 5 haE (by omega)).high_eq
    have htF5 : carry F (W - 4) = (F 5 + carry F (W - 5)) / 10 := by
      simpa only [hiFout5, hiFin5] using
        (local_facts F (W + 1) 5 haF (by omega)).high_eq
    have hCD5 : D 5 = (C 5 + 1) % 10 + (C 5 + carry C (W - 6)) % 10 := by
      simpa only [hClow5, hiE5] using
        physical_nongrowth C D W W 5 hCD haC hzC (by omega)
    have hDE5 : E 5 = (D 5 + 1) % 10 + (D 5 + carry D (W - 6)) % 10 := by
      simpa only [hDlow5, hiE5] using
        physical_nongrowth D E W W 5 hDE haD hzD (by omega)
    have hEF5 : F 5 = (E 5 + 1) % 10 + 9 := by
      have he := physical_growth_shifted E F W (W + 1) 4 hEF haE hgE (by omega)
      change F 5 = (E 5 + carry E 5) % 10 +
        (E 4 + carry E (W - 1 - 4)) % 10 at he
      simpa only [hElow5, hE4, hEcut5, hiE4, Nat.add_zero] using he
    have hFQ5 : Q 5 = F 5 % 10 + (F 5 + carry F (W - 5)) % 10 := by
      simpa only [hFlow5, Nat.add_zero, hiFin5] using
        physical_nongrowth F Q (W + 1) (W + 1) 5 hFQ haF hzF (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro hQ16
      have hFcut5 : carry F (W - 4) = 0 := by
        rcases hF4cases with h16 | h17 | h18 <;> omega
      have htFzero : 0 = (F 5 + carry F (W - 5)) / 10 := by
        simpa only [hFcut5] using htF5
      obtain ⟨hE5, hF5, hQ5, hEhigh6, hFhigh6⟩ := zero_growth_propagation
        (E 5) (F 5) (Q 5) (carry E (W - 6)) (carry F (W - 5))
        hEc5 hFd5 htE5 hEF5 htFzero hFQ5
      have hElow6 : carry E 6 = 1 := by
        change (E 5 + carry E 5) / 10 = 1
        rw [hE5, hElow5]
      have hFlow6 : carry F 6 = 0 := by
        change (F 5 + carry F 5) / 10 = 0
        rw [hF5, hFlow5]
      have hiE6 : W - 1 - 6 = W - 7 := by omega
      have hiFout6 : W + 1 - 6 = W - 5 := by omega
      have hiFin6 : W + 1 - 1 - 6 = W - 6 := by omega
      have hEc6 := carry_bounded E W haE.2.2.1 (W - 7) (by omega)
      have hFd6 := carry_bounded F (W + 1) haF.2.2.1 (W - 6) (by omega)
      have htE6 : 0 = (E 6 + carry E (W - 7)) / 10 := by
        simpa only [hiE6, hEhigh6] using (local_facts E W 6 haE (by omega)).high_eq
      have htF6 : 0 = (F 6 + carry F (W - 6)) / 10 := by
        simpa only [hiFout6, hiFin6, hFhigh6] using
          (local_facts F (W + 1) 6 haF (by omega)).high_eq
      have hEF6 : F 6 = (E 6 + 1) % 10 + 9 := by
        have he := physical_growth_shifted E F W (W + 1) 5 hEF haE hgE (by omega)
        change F 6 = (E 6 + carry E 6) % 10 +
          (E 5 + carry E (W - 1 - 5)) % 10 at he
        simpa only [hElow6, hE5, hEhigh6, hiE5, Nat.add_zero] using he
      have hFQ6 : Q 6 = F 6 % 10 + (F 6 + carry F (W - 6)) % 10 := by
        simpa only [hFlow6, Nat.add_zero, hiFin6] using
          physical_nongrowth F Q (W + 1) (W + 1) 6 hFQ haF hzF (by omega)
      obtain ⟨_, _, hQ6, _, _⟩ := zero_growth_propagation
        (E 6) (F 6) (Q 6) (carry E (W - 7)) (carry F (W - 6))
        hEc6 hFd6 htE6 hEF6 htF6 hFQ6
      exact ⟨hQ5, hQ6⟩
    · exact refined_no_one (D 5) (E 5) (F 5) (Q 5)
        (carry D (W - 6)) (carry E (W - 6)) (carry F (W - 5))
        hDb5 hEc5 hFd5 htD5 hDE5 htE5 hEF5 hFQ5
    · intro hQ10
      have hQten : 10 = F 5 % 10 + (F 5 + carry F (W - 5)) % 10 := by
        simpa only [hQ10] using hFQ5
      exact refined_ten (C 5) (D 5) (E 5) (F 5)
        (carry C (W - 6)) (carry D (W - 6))
        (carry E (W - 6)) (carry F (W - 5))
        hC5le hCa5 hDb5 hEc5 hFd5 htC5 hCD5 htD5 hDE5 htE5 hEF5 hQten
  refine ⟨hW7, ?_, ?_, ?_⟩
  · intro hQ16
    have hNe : Q 4 ≠ 18 := by omega
    exact (hConditional hNe).1 hQ16
  · intro hNe
    exact (hConditional hNe).2.1
  · intro hQ17four hQ10
    have hNe : Q 4 ≠ 18 := by omega
    exact (hConditional hNe).2.2 hQ10

#print axioms physical_sparse_seventeen_next_columns

end P196.Prefix10176.SparseSeventeenNextColumns
