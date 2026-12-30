import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroNongrowing

set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
  Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming
  Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroNongrowing

example (v u s : Nat → Nat) (LV LU LS : Nat)
    (data : CZeroOlderData v u s LV LU LS)
    (nongrowing : carry v LV = 0) :
    CZeroOlderNongrowingData v u s LV LU LS :=
  physical_c_zero_older_nongrowing v u s LV LU LS data nongrowing

example (v u s : Nat → Nat) (LV LU LS : Nat)
    (data : CZeroOlderNongrowingData v u s LV LU LS)
    (second : v 1 = 14)
    (fourthBound : v 3 = 0 ∨ v 3 = 1 ∨ v 3 = 9) :
    v 3 = 9 ∧ carry u 4 = 0 ∧ carry v 4 = 1 :=
  c_zero_nongrowing_second_fourteen_selected v u s LV LU LS data second fourthBound

#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroNongrowing.physical_c_zero_older_nongrowing
#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroNongrowing.c_zero_nongrowing_second_fourteen_selected
