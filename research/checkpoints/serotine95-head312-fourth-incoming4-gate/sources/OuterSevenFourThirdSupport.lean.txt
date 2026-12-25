import P196.Actual196NongrowthAdjacency.OuterThreeTwelvePriorClockMatrix
import P196.Actual196NongrowthAdjacency.Head117FourthIncoming

namespace P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
open OverflowCarryNormalization CarryHistory
open P196.Actual196NongrowthAdjacency.OuterThreeTwelvePriorClockMatrix
open P196.Actual196NongrowthAdjacency.Head117FourthIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
The same three physical predecessors of head (7,4) supply its third support.
The existing head312 matrix and fourth-incoming boundary supply the first
two columns and actual carries. Only the missing third-column consequence
is proved here. No first-hit clock branch or original196 entry is selected.
-/

private theorem head74_width_ge_three
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q)
    (h0 : q 0 = 7) (h1 : q 1 = 4) : 3 ≤ W := by
  by_cases hw : 3 ≤ W
  · exact hw
  · have hp := ha.1
    have hsmall : W = 1 ∨ W = 2 := by omega
    rcases hsmall with hW | hW
    · have heven := ha.2.2.2.2 0 (by omega) (by omega)
      rw [h0] at heven
      omega
    · have hsym := ha.2.2.2.1 0 hp
      have he : q 0 = q 1 := by
        simpa only [hW] using hsym
      omega

private theorem growth_third_lower
    (y a z : Nat) (ha : a ≤ 1)
    (he : z = (y + 1) % 10 + (18 + a) % 10) :
    8 ≤ z := by
  have hc : a = 0 ∨ a = 1 := by omega
  rcases hc with rfl | rfl
  · change z = (y + 1) % 10 + 8 at he
    omega
  · change z = (y + 1) % 10 + 9 at he
    omega

private theorem nongrowth_third_support
    (z b v : Nat) (hb : b ≤ 1) (hz : 8 ≤ z)
    (hcut : (z + b) / 10 = 0)
    (he : v = (z + 1) % 10 + (z + b) % 10) :
    v = 9 ∨ v = 17 ∨ v = 18 := by
  have hsmall : z ≤ 9 := by omega
  have hc : z = 8 ∨ z = 9 := by omega
  rcases hc with rfl | rfl
  · have hbits : b = 0 ∨ b = 1 := by omega
    rcases hbits with rfl | rfl
    · change v = 17 at he
      exact Or.inr (Or.inl he)
    · change v = 18 at he
      exact Or.inr (Or.inr he)
  · have hb0 : b = 0 := by omega
    subst b
    change v = 9 at he
    exact Or.inl he

/-- Three genuine predecessors of head (7,4) force its third coefficient.
All widths, coefficients and cuts belong to the same iterPairs history.
No lower bound on the supplied initial width is assumed. -/
theorem three_step_head74_third_support
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s)
    (h0 : (iterPairs s L 3).2 0 = 7)
    (h1 : (iterPairs s L 3).2 1 = 4) :
    5 ≤ (iterPairs s L 3).1 ∧
      ((iterPairs s L 3).2 2 = 9 ∨
       (iterPairs s L 3).2 2 = 17 ∨
       (iterPairs s L 3).2 2 = 18) := by
  let V := iterPairs s L 1
  let R := iterPairs s L 2
  let Q := iterPairs s L 3
  have haV : Admissible V.1 V.2 := iterPairs_admissible s L 1 ha
  have haR : Admissible R.1 R.2 := iterPairs_admissible s L 2 ha
  have haQ : Admissible Q.1 Q.2 := iterPairs_admissible s L 3 ha
  have hQ3 : 3 ≤ Q.1 := head74_width_ge_three Q.2 Q.1 haQ h0 h1
  have hnext0 : nextColumns R.2 R.1 0 = 7 := h0
  have hnext1 : nextColumns R.2 R.1 1 = 4 := h1
  have hnextW : 3 ≤ nextWidth R.2 R.1 := hQ3
  have hboundary := head117_fourth_incoming_boundary R.2 R.1 haR hnextW
    (Or.inr (Or.inl ⟨hnext0, hnext1⟩))
  rcases hboundary with hbad | h74 | hbad
  · have hbad0 := hbad.1.1
    omega
  · rcases h74 with ⟨_, hcR, hR0, hR1, hRcut2, _⟩
    have hmatrix := two_step_head312_clock_matrix s L ha hR0 hR1
    change Head312ClockMatrix s V.2 R.2 L V.1 R.1 at hmatrix
    rcases hmatrix with
      ⟨hL4, hR5, hVL, _, _, hcV, _, _, hV0, hV1, _, _⟩
    have hV4 : 4 ≤ V.1 := by omega
    have hQwidth : Q.1 = R.1 := by
      change nextWidth R.2 R.1 = R.1
      simp only [nextWidth, hcR, if_true]
    have hQ5 : 5 ≤ Q.1 := by omega
    have hVlow2 : carry V.2 2 = 1 := by
      simp [carry, hV0, hV1]
    have hVcut2 := carry_bounded V.2 V.1 haV.2.2.1 (V.1 - 2) (by omega)
    have hVdelay := folded_delay_update V.2 V.1 1 (by omega) haV.2.2.2.1
    rw [show V.1 - 1 - 1 = V.1 - 2 by omega] at hVdelay
    have hVemit := folded_emission_overflow V.2 V.1 2 (by omega) hcV
    rw [hVdelay, hVlow2, hV1] at hVemit
    change R.2 2 =
      (V.2 2 + 1) % 10 + (18 + carry V.2 (V.1 - 2)) % 10 at hVemit
    have hRthirdLower : 8 ≤ R.2 2 :=
      growth_third_lower (V.2 2) (carry V.2 (V.1 - 2)) (R.2 2)
        hVcut2 hVemit
    have hRhigh := (folded_carry_transition R.2 R.1 2
      (by omega) haR.2.2.2.1).2
    rw [show R.1 - 1 - 2 = R.1 - 3 by omega, hRcut2] at hRhigh
    have hRcut3 := carry_bounded R.2 R.1 haR.2.2.1 (R.1 - 3) (by omega)
    have hRlow2 : carry R.2 2 = 1 := by
      simp [carry, hR0, hR1]
    have hRemit := folded_emission_no_overflow R.2 R.1 2
      (by omega) haR.2.2.2.1 hcR
    rw [show R.1 - 1 - 2 = R.1 - 3 by omega, hRlow2] at hRemit
    change Q.2 2 =
      (R.2 2 + 1) % 10 + (R.2 2 + carry R.2 (R.1 - 3)) % 10 at hRemit
    exact ⟨hQ5,
      nongrowth_third_support (R.2 2) (carry R.2 (R.1 - 3)) (Q.2 2)
        hRcut3 hRthirdLower hRhigh.symm hRemit⟩
  · have hbad1 := hbad.1.2
    omega

private theorem canonical_three_step_support
    (n : Nat) (d q : Nat → Nat) (L W : Nat)
    (hs : Canonical n d L)
    (hq : Canonical (orbit n 3) q W)
    (h0 : columnSum q W 0 = 7) (h1 : columnSum q W 1 = 4) :
    5 ≤ W ∧ (columnSum q W 2 = 9 ∨
      columnSum q W 2 = 17 ∨ columnSum q W 2 = 18) := by
  let s := columnSum d L
  have ha : Admissible L s := NormalizationBridge.canonical_admissible n d L hs
  have haq : Admissible W (columnSum q W) :=
    NormalizationBridge.canonical_admissible (orbit n 3) q W hq
  have hW3 : 3 ≤ W := head74_width_ge_three (columnSum q W) W haq h0 h1
  obtain ⟨e, he, hrep⟩ :=
    iterPairs_representation n d s L 3 hs (fun _ _ => rfl)
  obtain ⟨hw, hcols⟩ := canonical_columns_agree
    (orbit n 3) e q (iterPairs s L 3).1 W he hq
  have hagree : ∀ i, i < W →
      (iterPairs s L 3).2 i = columnSum q W i := by
    intro i hi
    exact (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hraw := three_step_head74_third_support s L ha
    ((hagree 0 (by omega)).trans h0) ((hagree 1 (by omega)).trans h1)
  have hwidth : 5 ≤ W := by
    rw [← hw]
    exact hraw.1
  have hthird := hraw.2
  rw [hagree 2 (by omega)] at hthird
  exact ⟨hwidth, hthird⟩

/-- A supplied actual196 head74 row at time at least three inherits the
support from its own three preceding rows. This does not select head74,
a first-hit branch, a future carry clock, or any independent inverse path. -/
theorem actual196_head74_third_support
    (t : Nat) (q : Nat → Nat) (W : Nat) (ht : 3 ≤ t)
    (hq : Canonical (orbit 196 t) q W)
    (h0 : columnSum q W 0 = 7) (h1 : columnSum q W 1 = 4) :
    5 ≤ W ∧ (columnSum q W 2 = 9 ∨
      columnSum q W 2 = 17 ∨ columnSum q W 2 = 18) := by
  obtain ⟨d, L, hd⟩ := canonical_exists (orbit 196 (t - 3))
    (orbit_positive 196 (by decide) (t - 3))
  have hq' : Canonical (orbit (orbit 196 (t - 3)) 3) q W := by
    rw [← LychrelCertificates.orbit_add 196 (t - 3) 3,
      show t - 3 + 3 = t by omega]
    exact hq
  exact canonical_three_step_support (orbit 196 (t - 3)) d q L W hd hq' h0 h1

#print axioms P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport.three_step_head74_third_support
#print axioms P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport.actual196_head74_third_support
end P196.Actual196NongrowthAdjacency.OuterSevenFourThirdSupport
