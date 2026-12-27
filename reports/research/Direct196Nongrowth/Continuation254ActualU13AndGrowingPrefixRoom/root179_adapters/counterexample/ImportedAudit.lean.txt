import P196.Actual196NongrowthAdjacency.ZeroGapSpatialSevenNineTenFourCaseCounterexample

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapSpatialSevenNineTenFourCaseCounterexample

set_option autoImplicit false
set_option Elab.async false

example :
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
  exact P196.Actual196NongrowthAdjacency.ZeroGapSpatialSevenNineTenFourCaseCounterexample.admissible_seven_nine_ten_outside_four_cases

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapSpatialSevenNineTenFourCaseCounterexample.admissible_seven_nine_ten_outside_four_cases
