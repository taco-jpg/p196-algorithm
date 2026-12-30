import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenActualOlder

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenActualIncoming
  Direct196Nongrowth.FourteenEighteenNineSeventeenActualOlder

example (t L : Nat) (d : Nat → Nat)
    (data : ActualFourteenEighteenNineSeventeenIncomingBranchesData t L d) :
    ActualFourteenEighteenNineSeventeenOlderBranchesData t L d :=
  actual_fourteen_eighteen_nine_seventeen_older_branches t L d data

#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenActualOlder.actual_fourteen_eighteen_nine_seventeen_older_branches
