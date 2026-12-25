import P196.Direct196Nongrowth.K3NotNineForwardRefinement

/-! SOURCE_ONLY_UNCOMPILED.
The SAME actual predecessor at t-4 refines the complete K3_NOT_NINE leaf.
All25 head alternatives and the original forward implication are retained.
No earlier clock is assumed. The physical low/high orientation is retained,
including the wrapped second-digit case. No reachability converse is claimed.
-/
namespace Direct196Nongrowth.K3NotNinePredecessorRefinement
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.OneNineClockFrontier
open Direct196Nongrowth.K3NotNineHeadRefinement
open Direct196Nongrowth.K3NotNineForwardRefinement
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Complete immediate-clock split with the actual predecessor A and width R.
The deeper high carry is carry A (R-2), not an independent witness.
The complete active successor columns are bound to the same canonical g. -/
def PredecessorCases (A : Nat → Nat) (R : Nat) (g : Nat → Nat) (W : Nat) : Prop :=
  let G := columnSum g W
  let v := carry A (R - 2)
  A 1 ≤ 18 ∧ v ≤ 1 ∧
  (∀ i, i < W → nextColumns A R i = G i) ∧
  ((carry A R = 0 ∧ W = R ∧ A 0 = 5 ∧ carry A 1 = 0 ∧
    g 0 = 5 ∧ g (W - 1) = 5 + carry A (R - 1) ∧
    g 1 = A 1 % 10 ∧ g (W - 2) = (A 1 + v) % 10 ∧
    ((G 0 = 10 ∧ carry A (R - 1) = 0 ∧ A 1 + v ≤ 9 ∧
      G 1 = 2 * A 1 + v) ∨
     (G 0 = 11 ∧ carry A (R - 1) = 1 ∧
      ((A 1 = 9 ∧ v = 1 ∧ G 1 = 9) ∨
       (10 ≤ A 1 ∧ G 1 = 2 * (A 1 - 10) + v))))) ∨
   (carry A R = 1 ∧ W = R + 1 ∧ A 0 = 9 ∧ carry A 1 = 0 ∧
    carry A (R - 1) = 1 ∧ g 0 = 9 ∧ g (W - 1) = 1 ∧
    g (W - 2) = 0 ∧ g 1 = A 1 % 10 ∧ G 0 = 10 ∧ G 1 ≤ 9 ∧
    ((A 1 = 9 ∧ v = 1 ∧ G 1 = 9) ∨
     (10 ≤ A 1 ∧ G 1 = A 1 - 10))))

/-- Instantiate existing canonical uniqueness and folded carry/emission APIs.
This proves only the head10/11 predecessor relation needed by the full caller. -/
private theorem canonical_predecessor_cases
    (n R W : Nat) (r g : Nat → Nat) (hR : 2 ≤ R)
    (hr : Canonical n r R) (hg : Canonical (step n) g W)
    (hhead : columnSum g W 0 = 10 ∨ columnSum g W 0 = 11) :
    PredecessorCases (columnSum r R) R g W ∧
    ((columnSum g W 0 = 11 ∨ 10 ≤ columnSum g W 1) →
      carry (columnSum r R) R = 0) := by
  let A := columnSum r R
  change PredecessorCases A R g W ∧
    ((columnSum g W 0 = 11 ∨ 10 ≤ columnSum g W 1) →
      carry A R = 0)
  have hbound : ∀ i, i < R → A i ≤ 18 := columnSum_bounded r R hr.2.1
  have hsym : ∀ i, i < R → A i = A (R - 1 - i) := columnSum_symmetric r R
  have hb0 := hbound 0 (by omega)
  have hb1 := hbound 1 (by omega)
  have hhigh := carry_bounded A R hbound (R - 1) (by omega)
  have hdeep := carry_bounded A R hbound (R - 2) (by omega)
  have hlo : carry A 1 = A 0 / 10 := by simp only [carry, Nat.add_zero]
  have hzero : carry A 0 = 0 := rfl
  have hlast := (folded_carry_transition A R 0 (by omega) hsym).2
  simp only [Nat.sub_zero] at hlast
  have hpen := (folded_carry_transition A R 1 (by omega) hsym).2
  have hidx : R - 1 - 1 = R - 2 := by omega
  rw [hidx] at hpen
  have hs0 : A (R - 1) = A 0 := by
    simpa only [Nat.sub_zero] using (hsym 0 (by omega)).symm
  have hs1 : A (R - 2) = A 1 := by
    simpa only [hidx] using (hsym 1 (by omega)).symm
  rcases actual_overflow_cases r R hr.2.1 with hc | hc
  · change carry A R = 0 at hc
    have hnext : Canonical (step n) (output A) R :=
      canonical_next_no_overflow n r R hr hc
    obtain ⟨hRW, hdigits⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hnext hg
    subst W
    have hcols : ∀ i, i < R → nextColumns A R i = columnSum g R i := by
      intro i hi
      simp only [nextColumns, hc, if_true, columnSum, reflected]
      rw [hdigits i hi, hdigits (R - 1 - i) (by omega)]
    have he := next_column_no_overflow A R 0 (by omega) hsym hc
    simp only [Nat.zero_add, Nat.sub_zero, hzero, hc, hlo, Nat.add_zero] at he
    rw [hcols 0 (by omega)] at he
    have hA0 : A 0 = 5 := by
      rcases hhead with hh | hh <;> omega
    have hc1 : carry A 1 = 0 := by omega
    have houter : columnSum g R 0 = 10 + carry A (R - 1) := by omega
    have hemit := folded_emission_no_overflow A R 1 (by omega) hsym hc
    rw [hcols 1 (by omega), hc1, hidx] at hemit
    simp only [Nat.add_zero] at hemit
    have hg0 : g 0 = 5 := by
      have heq := hdigits 0 (by omega)
      change (A 0 + carry A 0) % 10 = g 0 at heq
      rw [hA0, hzero] at heq
      omega
    have hgLast : g (R - 1) = 5 + carry A (R - 1) := by
      have heq := hdigits (R - 1) (by omega)
      change (A (R - 1) + carry A (R - 1)) % 10 = g (R - 1) at heq
      rw [hs0, hA0] at heq
      omega
    have hg1 : g 1 = A 1 % 10 := by
      have heq := hdigits 1 (by omega)
      change (A 1 + carry A 1) % 10 = g 1 at heq
      simpa only [hc1, Nat.add_zero] using heq.symm
    have hgPen : g (R - 2) = (A 1 + carry A (R - 2)) % 10 := by
      have heq := hdigits (R - 2) (by omega)
      change (A (R - 2) + carry A (R - 2)) % 10 = g (R - 2) at heq
      rw [hs1] at heq
      exact heq.symm
    refine ⟨?_, fun _ => hc⟩
    refine ⟨hb1, hdeep, hcols, Or.inl
      ⟨hc, rfl, hA0, hc1, hg0, hgLast, hg1, hgPen, ?_⟩⟩
    rcases hhead with hh | hh
    · left
      exact ⟨hh, by omega, by omega, by omega⟩
    · right
      refine ⟨hh, by omega, ?_⟩
      by_cases hsmall : A 1 ≤ 9
      · left
        exact ⟨by omega, by omega, by omega⟩
      · right
        exact ⟨by omega, by omega⟩
  · change carry A R = 1 at hc
    have hnext : Canonical (step n) (extended A R) (R + 1) :=
      canonical_next_overflow n r R hr hc
    obtain ⟨hRW, hdigits⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hnext hg
    have hW : W = R + 1 := hRW.symm
    rw [hW] at hg hhead ⊢
    have hcols : ∀ i, i < R + 1 →
        nextColumns A R i = columnSum g (R + 1) i := by
      intro i hi
      simp only [nextColumns, hc, Nat.one_ne_zero, if_false, columnSum, reflected]
      rw [hdigits i hi, hdigits (R + 1 - 1 - i) (by omega)]
    have he := next_column_overflow_outer A R (by omega) hc
    rw [hcols 0 (by omega), hlo] at he
    have hdata : A 0 = 9 ∧ columnSum g (R + 1) 0 = 10 := by
      rcases hhead with hh | hh
      · exact ⟨by omega, hh⟩
      · omega
    have hA0 := hdata.1
    have hG0 := hdata.2
    have hc1 : carry A 1 = 0 := by omega
    have hcHigh : carry A (R - 1) = 1 := by
      rw [hc, hA0] at hlast
      omega
    have hdelay := folded_delay_update A R 0 (by omega) hsym
    simp only [Nat.zero_add, Nat.sub_zero] at hdelay
    have hdelay0 : extended A R (R - 1) = 0 := by
      rw [hA0, hcHigh] at hdelay
      omega
    have hemit := folded_emission_overflow A R 1 (by omega) hc
    rw [hcols 1 (by omega), hc1, hdelay0] at hemit
    simp only [Nat.add_zero] at hemit
    have hG1 : columnSum g (R + 1) 1 ≤ 9 := by omega
    have hg0 : g 0 = 9 := by
      have heq := hdigits 0 (by omega)
      simp only [extended, show 0 < R by omega, if_true, output, hA0, hzero] at heq
      omega
    have hgLast : g ((R + 1) - 1) = 1 := by
      have heq := hdigits R (by omega)
      simp only [extended, Nat.lt_irrefl, if_false, hc] at heq
      simpa only [Nat.add_sub_cancel] using heq.symm
    have hgPen : g ((R + 1) - 2) = 0 := by
      have heq := hdigits (R - 1) (by omega)
      rw [hdelay0] at heq
      have hi : (R + 1) - 2 = R - 1 := by omega
      simpa only [hi] using heq.symm
    have hg1 : g 1 = A 1 % 10 := by
      have heq := hdigits 1 (by omega)
      simp only [extended, show 1 < R by omega, if_true, output, hc1, Nat.add_zero] at heq
      exact heq.symm
    refine ⟨?_, ?_⟩
    · refine ⟨hb1, hdeep, hcols, Or.inr
        ⟨hc, rfl, hA0, hc1, hcHigh, hg0, hgLast, hgPen, hg1, hG0, hG1, ?_⟩⟩
      by_cases hsmall : A 1 ≤ 9
      · left
        exact ⟨by omega, by omega, by omega⟩
      · right
        exact ⟨by omega, by omega⟩
    · intro hforced
      rcases hforced with hbad | hbad <;> omega

/-- Full SAME-tuple refinement, retaining every original premise.
The predecessor is the actual canonical row at t-4, obtained from the
existing actual196 width theorem. Both prior clocks remain until excluded
by their derived physical equations. The forward conditional is reused.
The final implication fixes nongrowth for all eleven G0=11 alternatives
and the six G0=10 alternatives with G1>=10; it asserts no head exclusion. -/
theorem full_leaf_predecessor_refinement
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfinal : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 s) f K →
        carry (columnSum f K) K = 0)
    (hfull : OneNineClockProfiledRun t L 3 W d e g)
    (hnine : columnSum e L 1 ≠ 9) :
    HeadCases (columnSum g W 0) (columnSum g W 1)
      (columnSum e L 0) (columnSum e L 1) (columnSum d L 0) ∧
    (columnSum e L 0 = 2 → columnSum e L 1 = 4 →
      (columnSum g W 2 = 7 ∨ columnSum g W 2 = 16) ∧ columnSum e L 2 = 9) ∧
    ∃ (r : Nat → Nat) (R : Nat),
      Canonical (orbit 196 (t - 4)) r R ∧ 2 ≤ R ∧
      PredecessorCases (columnSum r R) R g W ∧
      ((columnSum g W 0 = 11 ∨ 10 ≤ columnSum g W 1) →
        carry (columnSum r R) R = 0) := by
  obtain ⟨hheads, hforward⟩ := full_leaf_forward_refinement
    t L W d e g ht hcan hfirst hpal hfinal hlow hg hgrow hlater hfull hnine
  have houter : columnSum g W 0 = 10 ∨ columnSum g W 0 = 11 := by
    rcases hheads with hh | hh
    · exact Or.inl hh.1
    · exact Or.inr hh.1
  obtain ⟨r, R, hr, hlower, _⟩ := DecimalWidthGrowth.numeric196_width_bounds (t - 4)
  have hR : 2 ≤ R := by omega
  have hgstep : Canonical (step (orbit 196 (t - 4))) g W := by
    change Canonical (orbit 196 (t - 4 + 1)) g W
    rw [show t - 4 + 1 = t - 3 by omega]
    exact hg
  obtain ⟨hcases, hforced⟩ := canonical_predecessor_cases
    (orbit 196 (t - 4)) R W r g hR hr hgstep houter
  exact ⟨hheads, hforward, r, R, hr, hR, hcases, hforced⟩

#print axioms full_leaf_predecessor_refinement
end Direct196Nongrowth.K3NotNinePredecessorRefinement
