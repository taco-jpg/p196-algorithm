import P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound

namespace P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34Obstruction

open DecimalDigits FoldedDecimal DecimalPrefixObstruction
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem two_step_head34_forbidden_prefixes
    (f : Nat → Nat) (L : Nat) (ha : Admissible L f)
    (hW : 5 ≤ (iterPairs f L 2).1)
    (h0 : (iterPairs f L 2).2 0 = 3)
    (h1 : (iterPairs f L 2).2 1 = 4) :
    ((iterPairs f L 2).2 2 = 10 → (iterPairs f L 2).2 3 ≠ 2) ∧
      (iterPairs f L 2).2 2 ≠ 12 := by
  obtain ⟨hlower, hupper⟩ :=
    P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34LowerBound.two_step_head34_coefficient_bounds
      f L ha hW h0 h1
  constructor
  · intro hten htwo
    have hbound := hlower hten
    rw [htwo] at hbound
    exact (by decide : ¬ (8 : Nat) ≤ 2) hbound
  · intro htwelve
    rw [htwelve] at hupper
    exact (by decide : ¬ (12 : Nat) ≤ 11) hupper

#print axioms P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34Obstruction.two_step_head34_forbidden_prefixes

end P196.Actual196NongrowthAdjacency.OuterSevenFourNineTwoStepHead34Obstruction
