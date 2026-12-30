import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneNongrowing
set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneFourth
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneIncoming
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneNongrowing

example
    (v u s : Nat → Nat) (LV LU LS D E : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : COneIncomingData u s LU LS D E) (nongrowingV : carry v LV = 0) :
    COneOlderNongrowingData v u s LV LU LS D E :=
  physical_c_one_older_nongrowing v u s LV LU LS D E haV vu data nongrowingV

example
    (w v u s : Nat → Nat) (LW LV LU LS D E : Nat)
    (haW : Admissible LW w) (wv : PhysicalStep w v LW LV)
    (data : COneOlderNongrowingData v u s LV LU LS D E)
    (oneSecond : carry v 2 = 1) :
    COneSecondFourteenOlderData w v u s LW LV LU LS D E :=
  physical_c_one_nongrowing_second_fourteen_older w v u s LW LV LU LS D E haW wv data oneSecond

example
    (v u s : Nat → Nat) (LV LU LS D E : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : COneIncomingData u s LU LS D E) :
    COneOlderNongrowingBranchesData v u s LV LU LS D E :=
  physical_c_one_older_nongrowing_branches v u s LV LU LS D E haV vu data

#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCOneNongrowing.physical_c_one_older_nongrowing
#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCOneNongrowing.physical_c_one_nongrowing_second_fourteen_older
#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCOneNongrowing.physical_c_one_older_nongrowing_branches
