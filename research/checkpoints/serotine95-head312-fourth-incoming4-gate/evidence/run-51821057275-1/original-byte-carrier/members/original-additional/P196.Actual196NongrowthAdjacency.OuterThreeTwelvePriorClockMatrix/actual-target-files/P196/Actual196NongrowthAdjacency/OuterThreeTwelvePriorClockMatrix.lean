import P196.Actual196NongrowthAdjacency.OuterThreeBound

namespace P196.Actual196NongrowthAdjacency.OuterThreeTwelvePriorClockMatrix

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
open OverflowCarryNormalization CarryHistory
open P196.Direct196Nongrowth.OuterOneSupport
open P196.Actual196NongrowthAdjacency.OuterThreeBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def Head312ClockMatrix (s u q : Nat → Nat) (A B W : Nat) : Prop :=
  4 ≤ A ∧ 5 ≤ W ∧ B = A ∧ W = A + 1 ∧
  carry s A = 0 ∧ carry u B = 1 ∧
  s 0 = 6 ∧ s 1 = 9 ∧ u 0 = 12 ∧ u 1 = 18 ∧ q 0 = 3 ∧ q 1 = 12



private theorem head312_width_ge_three (q : Nat → Nat) (W : Nat)
    (ha : Admissible W q) (h0 : q 0 = 3) (h1 : q 1 = 12) : 3 ≤ W := by
  by_cases h : 3 ≤ W
  · exact h
  · have hp := ha.1
    have hsmall : W = 1 ∨ W = 2 := by omega
    rcases hsmall with hW | hW
    · have hc := ha.2.2.2.2 0 (by omega) (by omega)
      rw [h0] at hc
      omega
    · have hs := ha.2.2.2.1 0 (by omega)
      have he : q 0 = q 1 := by simpa only [hW] using hs
      omega

/-- The equality head (3,12) after two physical transitions forces the
SAME nongrowth/growth clock, predecessor heads, and width changes. -/
theorem two_step_head312_clock_matrix (s : Nat → Nat) (A : Nat)
    (ha : Admissible A s)
    (h0 : (iterPairs s A 2).2 0 = 3)
    (h1 : (iterPairs s A 2).2 1 = 12) :
    Head312ClockMatrix s (iterPairs s A 1).2 (iterPairs s A 2).2
      A (iterPairs s A 1).1 (iterPairs s A 2).1 := by
  let U := iterPairs s A 1
  let Q := iterPairs s A 2
  have haU : Admissible U.1 U.2 := iterPairs_admissible s A 1 ha
  have haQ : Admissible Q.1 Q.2 := iterPairs_admissible s A 2 ha
  have hQw : 3 ≤ Q.1 := head312_width_ge_three Q.2 Q.1 haQ h0 h1
  have hlast0 : nextColumns U.2 U.1 0 = 3 := h0
  have hlast1 : nextColumns U.2 U.1 1 = 12 := h1
  have hcases := outer_three_predecessor U.2 U.1 haU hQw hlast0
  rcases hcases with hzero | hgrowth
  · obtain ⟨_cu, hBw, hu0, hbound⟩ := hzero
    have hsupport := output_support s A ha hBw hu0
    have hu1small : U.2 1 ≤ 10 := by
      rcases hsupport with hfirst | hsecond
      · have hz := hfirst.1
        change U.2 1 = 0 at hz
        omega
      · exact hsecond.2.1
    have hsmall := hbound hu1small
    rw [hlast1] at hsmall
    exfalso
    omega
  · obtain ⟨cu, hBw, hu0, _hbound⟩ := hgrowth
    have hWB : Q.1 = U.1 + 1 := by
      change nextWidth U.2 U.1 = U.1 + 1
      simp only [nextWidth, cu, Nat.one_ne_zero, if_false]
    have huLow : carry U.2 1 = 1 := by simp [carry, hu0]
    have hu1bound := haU.2.2.1 1 (by omega)
    have huback1 := carry_bounded U.2 U.1 haU.2.2.1 (U.1 - 1) (by omega)
    have huback2 := carry_bounded U.2 U.1 haU.2.2.1 (U.1 - 2) (by omega)
    have hut1 := (folded_carry_transition U.2 U.1 1 (by omega) haU.2.2.2.1).2
    rw [show U.1 - 1 - 1 = U.1 - 2 by omega] at hut1
    have hudelay := folded_delay_update U.2 U.1 0 haU.1 haU.2.2.2.1
    simp only [Nat.zero_add, Nat.sub_zero, hu0] at hudelay
    have hue1 := folded_emission_overflow U.2 U.1 1 (by omega) cu
    rw [hlast1, huLow, hudelay] at hue1
    have huHigh : carry U.2 (U.1 - 1) = 1 := by omega
    rw [huHigh] at hut1
    have hu1 : U.2 1 = 18 := by omega
    have hfirst0 : nextColumns s A 0 = 12 := hu0
    have hfirst1 : nextColumns s A 1 = 18 := hu1
    have cs : carry s A = 0 := by
      have hb := carry_bounded s A ha.2.2.1 A (Nat.le_refl A)
      by_cases hz : carry s A = 0
      · exact hz
      · have hg : carry s A = 1 := by omega
        have ho := next_column_overflow_outer s A ha.1 hg
        have hl : carry s 1 = s 0 / 10 := by simp [carry]
        rw [hfirst0] at ho
        omega
    have hBA : U.1 = A := by
      change nextWidth s A = A
      simp only [nextWidth, cs, if_true]
    have hAw2 : 2 ≤ A := by omega
    have hs0 := even_no_overflow_inverse s A 0 6 ha ha.1 cs rfl
      (by simpa only [Nat.sub_zero] using cs) hfirst0
    have hsback : carry s (A - 1) = 0 := by
      simpa only [Nat.sub_zero] using hs0.2.2
    have hs1 := even_no_overflow_inverse s A 1 9 ha (by omega) cs
      hs0.2.1 hsback hfirst1
    have hAw : 4 ≤ A := by
      by_cases h : 4 ≤ A
      · exact h
      · have hsmall : A = 2 ∨ A = 3 := by omega
        rcases hsmall with hA | hA
        · have hsym := ha.2.2.2.1 0 ha.1
          have he : s 0 = s 1 := by simpa only [hA] using hsym
          have hs0eq := hs0.1
          have hs1eq := hs1.1
          omega
        · have hc := ha.2.2.2.2 1 (by omega) (by omega)
          rw [hs1.1] at hc
          omega
    have hWA : Q.1 = A + 1 := by omega
    have hWw : 5 ≤ Q.1 := by omega
    change Head312ClockMatrix s U.2 Q.2 A U.1 Q.1
    exact ⟨hAw, hWw, hBA, hWA, cs, cu, hs0.1, hs1.1, hu0, hu1, h0, h1⟩

/-- Align a supplied canonical row with the corresponding iterate only
on physical columns, preserving its independently supplied width. -/
private theorem head312_matrix_iter_agree
    (n : Nat) (s e : Nat → Nat) (A k N : Nat)
    (hs : Canonical n s A) (he : Canonical (orbit n k) e N) :
    (iterPairs (columnSum s A) A k).1 = N ∧
      ∀ i, i < N →
        (iterPairs (columnSum s A) A k).2 i = columnSum e N i := by
  obtain ⟨f, hf, hrep⟩ :=
    iterPairs_representation n s (columnSum s A) A k hs (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree
    (orbit n k) f e (iterPairs (columnSum s A) A k).1 N hf he
  refine ⟨hw, ?_⟩
  intro i hi
  have hip : i < (iterPairs (columnSum s A) A k).1 := by omega
  exact (hrep i hip).symm.trans (hcols i hip)

/-- The equality-case matrix holds for the SAME three independently supplied
canonical rows. Its width bounds are inherited from the raw matrix theorem. -/
theorem canonical_head312_clock_matrix
    (n : Nat) (s u q : Nat → Nat) (A B W : Nat)
    (hs : Canonical n s A)
    (hu : Canonical (orbit n 1) u B)
    (hq : Canonical (orbit n 2) q W)
    (h0 : columnSum q W 0 = 3) (h1 : columnSum q W 1 = 12) :
    Head312ClockMatrix (columnSum s A) (columnSum u B) (columnSum q W)
      A B W := by
  have ha : Admissible A (columnSum s A) :=
    NormalizationBridge.canonical_admissible n s A hs
  have haq : Admissible W (columnSum q W) :=
    NormalizationBridge.canonical_admissible (orbit n 2) q W hq
  have hW2 : 2 ≤ W := by
    by_cases h : 2 ≤ W
    · exact h
    · have hpos := haq.1
      have hWone : W = 1 := by omega
      have heven := haq.2.2.2.2 0 (by omega) (by omega)
      rw [h0] at heven
      omega
  obtain ⟨hwU, hcolsU⟩ := head312_matrix_iter_agree n s u A 1 B hs hu
  obtain ⟨hwQ, hcolsQ⟩ := head312_matrix_iter_agree n s q A 2 W hs hq
  have hQ0 := hcolsQ 0 (by omega)
  have hQ1 := hcolsQ 1 (by omega)
  have hmatrix := two_step_head312_clock_matrix
    (columnSum s A) A ha (hQ0.trans h0) (hQ1.trans h1)
  rw [hwU, hwQ] at hmatrix
  have hA4 : 4 ≤ A := hmatrix.1
  have hBA : B = A := hmatrix.2.2.1
  have hU0 := hcolsU 0 (by omega)
  have hU1 := hcolsU 1 (by omega)
  have hcU :
      carry (iterPairs (columnSum s A) A 1).2 B =
        carry (columnSum u B) B :=
    carry_congr_upto _ _ B hcolsU B (Nat.le_refl B)
  simpa only [Head312ClockMatrix, hcU, hU0, hU1, hQ0, hQ1] using hmatrix

/-- Every supplied canonical row at the two preceding original196 times
satisfies the SAME equality-case matrix with the current canonical row. -/
theorem actual196_head312_prior_clock_matrix
    (t : Nat) (q : Nat → Nat) (W : Nat) (ht : 2 ≤ t)
    (hq : Canonical (orbit 196 t) q W)
    (h0 : columnSum q W 0 = 3) (h1 : columnSum q W 1 = 12) :
    ∀ (s : Nat → Nat) (A : Nat), Canonical (orbit 196 (t-2)) s A →
      ∀ (u : Nat → Nat) (B : Nat), Canonical (orbit 196 (t-1)) u B →
        Head312ClockMatrix (columnSum s A) (columnSum u B) (columnSum q W)
          A B W := by
  intro s A hs u B hu
  have hu' : Canonical (orbit (orbit 196 (t-2)) 1) u B := by
    rw [← LychrelCertificates.orbit_add 196 (t-2) 1,
      show t-2+1 = t-1 by omega]
    exact hu
  have hq' : Canonical (orbit (orbit 196 (t-2)) 2) q W := by
    rw [← LychrelCertificates.orbit_add 196 (t-2) 2,
      show t-2+2 = t by omega]
    exact hq
  exact canonical_head312_clock_matrix
    (orbit 196 (t-2)) s u q A B W hs hu' hq' h0 h1

#print axioms two_step_head312_clock_matrix
#print axioms canonical_head312_clock_matrix
#print axioms actual196_head312_prior_clock_matrix
end P196.Actual196NongrowthAdjacency.OuterThreeTwelvePriorClockMatrix
