import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal
  P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneIncoming
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder

example
    (v u s : Nat → Nat) (LV LU LS D E : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : COneIncomingData u s LU LS D E) (growsV : carry v LV = 1) :
    COneOlderGrowingData v u s LV LU LS D E :=
  physical_c_one_older_growing v u s LV LU LS D E haV vu data growsV

example
    (v u s : Nat → Nat) (LV LU LS D E : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : COneIncomingData u s LU LS D E) :
    COneOlderData v u s LV LU LS D E :=
  physical_c_one_older v u s LV LU LS D E haV vu data

#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder.physical_c_one_older_growing
#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder.physical_c_one_older
