import P196.Direct196Nongrowth.KFourThreeIncomingActualClock
import P196.Direct196Nongrowth.FourEntryStrong

/-!
Add one actual-history exclusion to the SAME previous row of the full
StrongFourFirstHit record. Every old field, width, clock, column join,
and both incoming growth alternatives remain. The sum arm 5/4/9 is not
asserted to be exhaustive or forced, and its other allocations survive.
SOURCE_ONLY_UNCOMPILED. The current compatible FourEntryStrong context
is not supplied by this source-only attachment.
-/
namespace Direct196Nongrowth.KFourPositiveLowAllocation

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.FourEntryStrong
open Direct196Nongrowth.FullProfiledFrontier

set_option autoImplicit false
set_option Elab.async false

/-- Retain the complete supplied record and its one supplied previous
tuple, excluding only the low allocation 2/2/5 when its sums are 5/4/9.
The three required earlier steps are actual clocks t-6, t-7, and t-8. -/
theorem same_previous_low225_refinement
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
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) := by
  obtain ⟨b, U, hb, hwidth, hcolumns, hmodes⟩ := hF.previous
  refine ⟨hF, b, U, hb, hwidth, hcolumns, hmodes, ?_⟩
  rintro ⟨hB0, hB1, hB2⟩
  exact KFourThreeIncomingActualClock.actual_clock_sum549_not_low225
    (t - 5) U b (by omega) hb hB0 hB1 hB2

/-- The original thirteen-input first-hit caller is unchanged. It
constructs the old full record once, then strengthens that record's
previous tuple without choosing an independent inverse row. -/
theorem complete_four_first_hit_low225 (t L W : Nat) (d e g : Nat → Nat)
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
        columnSum b U 2 = 9) → ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5)) := by
  have hF := FourEntryStrong.complete_four_first_hit t L W d e g
    ht hcan hfirst hpal hfull hg hov
  exact same_previous_low225_refinement t L W d e g ht hF

#print axioms same_previous_low225_refinement
#print axioms complete_four_first_hit_low225

end Direct196Nongrowth.KFourPositiveLowAllocation
