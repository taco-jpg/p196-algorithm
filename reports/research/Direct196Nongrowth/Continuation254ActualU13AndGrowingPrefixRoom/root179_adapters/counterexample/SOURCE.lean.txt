import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
An exact finite admissible row refutes the preliminary four-case
SAME-SPATIAL predecessor classification. This is not an actual196 orbit
claim. The coefficients are symmetric with an even center; every ground
computation below uses ordinary kernel decide, never native_decide.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSpatialSevenNineTenFourCaseCounterexample

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def counterexampleColumns (i : Nat) : Nat := [3,9,15,0,15,9,3].getD i 0

theorem admissible_seven_nine_ten_outside_four_cases :
    Admissible 7 counterexampleColumns ∧
    (0 : Nat)+2 < 7 ∧
    carry counterexampleColumns 7 = 0 ∧
    [nextColumns counterexampleColumns 7 0,nextColumns counterexampleColumns 7 1,
      nextColumns counterexampleColumns 7 2] = [7,9,10] ∧
    [counterexampleColumns 0,counterexampleColumns 1,counterexampleColumns 2] = [3,9,15] ∧
    [carry counterexampleColumns 0,carry counterexampleColumns 1,carry counterexampleColumns 2,
      carry counterexampleColumns 3,carry counterexampleColumns 4,carry counterexampleColumns 5,
      carry counterexampleColumns 6,carry counterexampleColumns 7] = [0,0,0,1,0,1,1,0] ∧
    ¬ ([counterexampleColumns 0,counterexampleColumns 1,counterexampleColumns 2] = [3,14,14] ∨
       [counterexampleColumns 0,counterexampleColumns 1,counterexampleColumns 2] = [13,14,4] ∨
       [counterexampleColumns 0,counterexampleColumns 1,counterexampleColumns 2] = [3,4,15] ∨
       [counterexampleColumns 0,counterexampleColumns 1,counterexampleColumns 2] = [13,4,5]) := by
  have hAdmissible : Admissible 7 counterexampleColumns := by
    refine ⟨by decide, by decide, ?_, ?_, ?_⟩
    · intro j hj
      have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
        omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    · intro j hj
      have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
        omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals decide
    · intro j hj hCenter
      have hIndex : j = 3 := by omega
      subst j
      decide
  exact ⟨hAdmissible, by decide, by decide, by decide, by decide, by decide, by decide⟩

#print axioms admissible_seven_nine_ten_outside_four_cases

end P196.Actual196NongrowthAdjacency.ZeroGapSpatialSevenNineTenFourCaseCounterexample
