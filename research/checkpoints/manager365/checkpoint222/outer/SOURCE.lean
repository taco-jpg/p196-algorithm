import P196.Direct196Nongrowth.KFourPositiveLowAllocation
import P196.Direct196Nongrowth.KFourPositiveLowOneActual

/-!
Retain the complete old low225 result and the SAME previous row.
The sum-five arm gains only an exhaustive correlated outer allocation.
Both original outgoing growth alternatives, every old width/time/join,
and the conditional low225 exclusion remain literal. No new inverse row
or selector is introduced. SOURCE_ONLY_UNCOMPILED; the full current
FourEntryStrong context remains unbound.
-/
namespace Direct196Nongrowth.KFourPositiveOuterAllocation

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier

set_option autoImplicit false
set_option Elab.async false

theorem same_previous_outer_allocation_refinement
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hF : StrongFourFirstHit t L W d e g) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) := by
  obtain ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225⟩ :=
    KFourPositiveLowAllocation.same_previous_low225_refinement t L W d e g ht hF
  refine ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, ?_⟩
  intro hsum
  exact KFourPositiveLowOneActual.actual_clock_sum_five_outer_cases
    (t - 5) U b (by omega) hb hsum

theorem complete_four_first_hit_outer_allocation (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfull : FullProfiledRun t L 4 d e)
    (hg : Canonical (orbit 196 (t - 4)) g W)
    (hov : carry (columnSum g W) W = 1) :
    StrongFourFirstHit t L W d e g ∧
    ∃ (b : Nat → Nat) (U : Nat),
      Canonical (orbit 196 (t - 5)) b U ∧
      nextWidth (columnSum b U) U = W ∧
      (∀ i, i < W → nextColumns (columnSum b U) U i = columnSum g W i) ∧
      ((carry (columnSum b U) U = 0 ∧ columnSum b U 0 = 5 ∧
        carry (columnSum b U) (U - 1) = 0 ∧
        (columnSum b U 1 = 0 ∨ columnSum b U 1 = 1 ∨
          columnSum b U 1 = 4 ∨ columnSum b U 1 = 5)) ∨
       (carry (columnSum b U) U = 1 ∧ columnSum b U 0 = 9 ∧
        carry (columnSum b U) (U - 1) = 1 ∧
        (columnSum b U 1 = 9 ∨ columnSum b U 1 = 10 ∨
          columnSum b U 1 = 11 ∨ columnSum b U 1 = 12))) ∧
      ((columnSum b U 0 = 5 ∧ columnSum b U 1 = 4 ∧
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) ∧
      (columnSum b U 0 = 5 →
        ((b 0 = 2 ∧ b (U - 1) = 3) ∨ (b 0 = 4 ∧ b (U - 1) = 1))) := by
  obtain ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225⟩ :=
    KFourPositiveLowAllocation.complete_four_first_hit_low225 t L W d e g
      ht hcan hfirst hpal hfull hg hov
  refine ⟨hOld, b, U, hb, hwidth, hcolumns, hmodes, h225, ?_⟩
  intro hsum
  exact KFourPositiveLowOneActual.actual_clock_sum_five_outer_cases
    (t - 5) U b (by omega) hb hsum

#print axioms same_previous_outer_allocation_refinement
#print axioms complete_four_first_hit_outer_allocation

end Direct196Nongrowth.KFourPositiveOuterAllocation
