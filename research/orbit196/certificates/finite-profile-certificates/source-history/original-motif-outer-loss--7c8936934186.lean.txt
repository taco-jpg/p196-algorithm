import P196.OriginalMotifPotentialLoss

/-!
Quantitative loss in the original lower-potential inequality, using the
actual outer column, actual width and original carry recursion. The local
overflow split uses the admitted original carry equations and the unchanged
lowerPotential definition. It introduces no clock classification.

The two cycle consequences use the public PotentialLoss endpoints without
repeating their telescope. They are conditional on a supplied original
MotifDynamics interval. No strict-visit existence claim for the literal196
orbit is made.
-/
namespace P196.OriginalMotifOuterLoss

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open DecimalWidthGrowth
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifPositiveReturn P196.OriginalMotifCycleBudget
open P196.OriginalMotifPotentialLoss

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem potential_zero (a : Nat) (ha : 11 ≤ a) :
    lowerPotential a = 0 := by
  unfold lowerPotential
  split <;> omega

private theorem potential_two (a : Nat) (ha : 3 ≤ a) (hb : a ≤ 5) :
    lowerPotential a = 2 := by
  have h : a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

private theorem potential_one (a : Nat) (ha : 6 ≤ a) (hb : a ≤ 10) :
    lowerPotential a = 1 := by
  have h : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem outer_forces_overflow (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (houter : 10 ≤ q 0) :
    carry q L = 1 := by
  have hfinal := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hlast := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hlast
  omega

private theorem overflow_coordinates (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L ≠ 0) :
    carry q L = 1 ∧ 9 ≤ q 0 ∧ q 0 ≤ 18 ∧
      nextColumns q L 0 = q 0 + 1 - 10 * (q 0 / 10) ∧
      nextWidth q L = L + 1 := by
  have hfinal := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 1 := by omega
  have hb := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hbound := ha.2.2.1 0 ha.1
  have hlast := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero] at hlast
  have he := next_column_overflow_outer q L ha.1 hc
  have hf : carry q 1 = q 0 / 10 := by simp [carry]
  rw [hf] at he
  refine ⟨hc, by omega, hbound, by omega, ?_⟩
  simp only [nextWidth, if_neg hg]

/-- Exact loss for a growing original row. The carry is the original final
carry, rather than an independently chosen overflow bit. -/
theorem original_overflow_potential_loss (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L ≠ 0) :
    lowerPotential (nextColumns q L 0) + 1 + 4*L +
        (if q 0 = 9 then 3 else if 15 ≤ q 0 then 2
          else if 12 ≤ q 0 then 1 else 0) =
      lowerPotential (q 0) + 4*nextWidth q L := by
  rcases overflow_coordinates q L ha hg with ⟨hc, hlo, hhi, he, hw⟩
  rw [hw]
  by_cases h9 : q 0 = 9
  · have hn : nextColumns q L 0 = 10 := by omega
    simp [h9, hn, lowerPotential] <;> omega
  by_cases h10 : q 0 = 10
  · have hn : nextColumns q L 0 = 1 := by omega
    simp [h10, hn, lowerPotential] <;> omega
  by_cases h11 : q 0 = 11
  · have hn : nextColumns q L 0 = 2 := by omega
    simp [h11, hn, lowerPotential] <;> omega
  have h12 : 12 ≤ q 0 := by omega
  have hp := potential_zero (q 0) (by omega)
  by_cases h15 : 15 ≤ q 0
  · have hn := potential_one (nextColumns q L 0) (by omega) (by omega)
    simp only [hp, hn, if_neg h9, if_pos h15]
    omega
  · have hn := potential_two (nextColumns q L 0) (by omega) (by omega)
    simp only [hp, hn, if_neg h9, if_neg h15, if_pos h12]
    omega

/-- An outer column at least twelve forces original overflow and loses at
least one unit in the unchanged lower-potential inequality. -/
theorem original_large_outer_loss (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (houter : 12 ≤ q 0) :
    carry q L = 1 ∧
      lowerPotential (nextColumns q L 0) + 1 + 4*L + 1 ≤
        lowerPotential (q 0) + 4*nextWidth q L := by
  have hc := outer_forces_overflow q L ha (by omega)
  have hg : carry q L ≠ 0 := by omega
  have hloss := original_overflow_potential_loss q L ha hg
  have h9 : q 0 ≠ 9 := by omega
  by_cases h15 : 15 ≤ q 0
  · rw [if_neg h9, if_pos h15] at hloss
    exact ⟨hc, by omega⟩
  · rw [if_neg h9, if_neg h15, if_pos houter] at hloss
    exact ⟨hc, by omega⟩

/-- An outer column at least fifteen loses exactly two units. -/
theorem original_high_outer_loss (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (houter : 15 ≤ q 0) :
    carry q L = 1 ∧
      lowerPotential (nextColumns q L 0) + 1 + 4*L + 2 =
        lowerPotential (q 0) + 4*nextWidth q L := by
  have hc := outer_forces_overflow q L ha (by omega)
  have hg : carry q L ≠ 0 := by omega
  have hloss := original_overflow_potential_loss q L ha hg
  have h9 : q 0 ≠ 9 := by omega
  rw [if_neg h9, if_pos houter] at hloss
  exact ⟨hc, hloss⟩

/-- Nine is a strict-loss trigger only with actual original overflow. -/
theorem original_nine_overflow_loss (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (houter : q 0 = 9) (hg : carry q L ≠ 0) :
    lowerPotential (nextColumns q L 0) + 1 + 4*L + 3 =
      lowerPotential (q 0) + 4*nextWidth q L := by
  have hloss := original_overflow_potential_loss q L ha hg
  rw [if_pos houter] at hloss
  exact hloss

/-- A tight growing original step has outer column ten or eleven. -/
theorem original_tight_overflow_outer (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L ≠ 0)
    (htight : lowerPotential (nextColumns q L 0) + 1 + 4*L =
      lowerPotential (q 0) + 4*nextWidth q L) :
    q 0 = 10 ∨ q 0 = 11 := by
  have hcoords := overflow_coordinates q L ha hg
  by_cases h9 : q 0 = 9
  · have hloss := original_nine_overflow_loss q L ha h9 hg
    omega
  by_cases h12 : 12 ≤ q 0
  · have hloss := (original_large_outer_loss q L ha h12).2
    omega
  omega

/-- Sharp boundary cases: ten and eleven are tight growing steps, and nine
without growth is also tight. Thus neither threshold nor growth condition
can be dropped from the preceding loss criteria. -/
theorem original_boundary_steps_tight (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hboundary : q 0 = 10 ∨ q 0 = 11 ∨ (q 0 = 9 ∧ carry q L = 0)) :
    lowerPotential (nextColumns q L 0) + 1 + 4*L =
      lowerPotential (q 0) + 4*nextWidth q L := by
  rcases hboundary with h10 | h11 | ⟨h9, hg⟩
  · have hc := outer_forces_overflow q L ha (by omega)
    have hne : carry q L ≠ 0 := by omega
    have hloss := original_overflow_potential_loss q L ha hne
    simpa [h10] using hloss
  · have hc := outer_forces_overflow q L ha (by omega)
    have hne : carry q L ≠ 0 := by omega
    have hloss := original_overflow_potential_loss q L ha hne
    simpa [h11] using hloss
  · have hb := carry_bounded q L ha.2.2.1 (L-1) (by omega)
    have hlast := (folded_carry_transition q L 0 ha.1 ha.2.2.2.1).2
    simp only [Nat.sub_zero] at hlast
    have hinner : carry q (L-1) = 0 := by omega
    have hfirst : carry q 1 = 0 := by simp [carry, h9]
    have he := next_column_no_overflow q L 0 ha.1 ha.2.2.2.1 hg
    simp only [Nat.zero_add, Nat.sub_zero, carry, hg, hfirst] at he
    have hn : nextColumns q L 0 = 18 := by omega
    simp [hn, h9, lowerPotential, nextWidth, hg] <;> omega

/-- A visit to either exact original-row loss trigger gives the strict
integral upper cap on the same finite phase-return interval. -/
theorem motif_period_strict_of_outer_loss {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length)
    (j : Nat) (hj : j < t)
    (hvisit :
      12 ≤ (iterPairs (columns ((C.frame i).word 2))
        (width ((C.frame i).word 2)) j).2 0 ∨
      ((iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) j).2 0 = 9 ∧
        carry (iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) j).2
          (iterPairs (columns ((C.frame i).word 2))
            (width ((C.frame i).word 2)) j).1 ≠ 0)) :
    t + 1 ≤ 8*budgetSum x t := by
  apply motif_period_strict_of_step_loss C i t ht hphase x hx j hj
  let q := columns ((C.frame i).word 2)
  let L := width ((C.frame i).word 2)
  have ha : Admissible L q := ready_admissible (motif_edge_sound (C.edge i) 2).1
  have haj := iterPairs_admissible q L j ha
  change 12 ≤ (iterPairs q L j).2 0 ∨
    ((iterPairs q L j).2 0 = 9 ∧ carry (iterPairs q L j).2 (iterPairs q L j).1 ≠ 0)
    at hvisit
  change lowerPotential (nextColumns (iterPairs q L j).2 (iterPairs q L j).1 0) +
      1 + 4*(iterPairs q L j).1 <
    lowerPotential ((iterPairs q L j).2 0) +
      4*nextWidth (iterPairs q L j).2 (iterPairs q L j).1
  rcases hvisit with hlarge | ⟨hnine, hgrow⟩
  · have hloss := (original_large_outer_loss
      (iterPairs q L j).2 (iterPairs q L j).1 haj hlarge).2
    omega
  · have hloss := original_nine_overflow_loss
      (iterPairs q L j).2 (iterPairs q L j).1 haj hnine hgrow
    omega

/-- Upper equality excludes both concrete loss triggers on every original
row of the same supplied interval. This does not assert that the actual196
orbit must visit either trigger. -/
theorem motif_upper_equality_outer_restriction {p : Nat} (C : MotifDynamics p)
    (i : Fin p) (t : Nat) (ht : 0 < t)
    (hphase : (certificateState C i 2 t).1 = i)
    (x : Nat → Nat)
    (hx : ∀ j, j < t → x j =
      (terminalExtra (C.edge (certificateState C i 2 j).1).finish
        (C.frame (certificateState C i 2 j).1).center).toList.length)
    (hequality : t = 8*budgetSum x t) :
    ∀ j : Nat, j < t →
      (iterPairs (columns ((C.frame i).word 2))
        (width ((C.frame i).word 2)) j).2 0 ≤ 11 ∧
      ((iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) j).2 0 = 9 →
        carry (iterPairs (columns ((C.frame i).word 2))
          (width ((C.frame i).word 2)) j).2
          (iterPairs (columns ((C.frame i).word 2))
            (width ((C.frame i).word 2)) j).1 = 0) := by
  let q := columns ((C.frame i).word 2)
  let L := width ((C.frame i).word 2)
  have ha : Admissible L q := ready_admissible (motif_edge_sound (C.edge i) 2).1
  intro j hj
  have haj := iterPairs_admissible q L j ha
  have htight := motif_upper_equality_steps_tight C i t ht hphase x hx hequality j hj
  change lowerPotential (nextColumns (iterPairs q L j).2 (iterPairs q L j).1 0) +
      1 + 4*(iterPairs q L j).1 =
    lowerPotential ((iterPairs q L j).2 0) +
      4*nextWidth (iterPairs q L j).2 (iterPairs q L j).1 at htight
  change (iterPairs q L j).2 0 ≤ 11 ∧
    ((iterPairs q L j).2 0 = 9 → carry (iterPairs q L j).2 (iterPairs q L j).1 = 0)
  constructor
  · by_cases hlarge : 12 ≤ (iterPairs q L j).2 0
    · have hloss := (original_large_outer_loss
        (iterPairs q L j).2 (iterPairs q L j).1 haj hlarge).2
      omega
    · omega
  · intro hnine
    by_cases hgrow : carry (iterPairs q L j).2 (iterPairs q L j).1 = 0
    · exact hgrow
    · have hloss := original_nine_overflow_loss
        (iterPairs q L j).2 (iterPairs q L j).1 haj hnine hgrow
      omega

#print axioms P196.OriginalMotifOuterLoss.original_overflow_potential_loss
#print axioms P196.OriginalMotifOuterLoss.original_large_outer_loss
#print axioms P196.OriginalMotifOuterLoss.original_high_outer_loss
#print axioms P196.OriginalMotifOuterLoss.original_nine_overflow_loss
#print axioms P196.OriginalMotifOuterLoss.original_tight_overflow_outer
#print axioms P196.OriginalMotifOuterLoss.original_boundary_steps_tight
#print axioms P196.OriginalMotifOuterLoss.motif_period_strict_of_outer_loss
#print axioms P196.OriginalMotifOuterLoss.motif_upper_equality_outer_restriction

end P196.OriginalMotifOuterLoss
