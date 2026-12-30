import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenActualIncoming

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFourth
  Direct196Nongrowth.FourteenEighteenNineSeventeenActualIncoming

example (t L : Nat) (d : Nat → Nat)
    (data : ActualFourteenEighteenNineSeventeenFourthBranchesData t L d) :
    ActualFourteenEighteenNineSeventeenIncomingBranchesData t L d :=
  actual_fourteen_eighteen_nine_seventeen_incoming_branches t L d data

#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenActualIncoming.actual_fourteen_eighteen_nine_seventeen_incoming_branches
