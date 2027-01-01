import P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenThirdModeHistory
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction
open P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory
open P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat)
    (room : 8≤W) (complete : ThirdModeRootHistory t W b c d e K f) :
    GrowingSevenRootHistory t W b c d e K f := by
  exact P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenHistory.extend_same_bzero_growing_seven_root_history t W b c d e K f room complete
#print axioms P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenHistory.extend_same_bzero_growing_seven_root_history

example (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) :
  GrowingSevenRootHistory t W b c d e K f ↔
    (ThirdModeRootHistory t W b c d e K f ∧
  ∃ r z h g J mode,
    FourThirteenTwoStepHistory (t-1) K e f h b r z ∧
    ThirdModeHistory (((t-1)-1)-1) K b r z h g J mode ∧
    (b=0 → mode=1 →
      GrowingSevenHistory (((t-1)-1)-1) K h g J)) := by rfl
