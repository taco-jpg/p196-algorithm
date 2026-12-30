import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlderForward

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits SevenColumn.Certificate Agent124.CodeCert
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlderForward

example :
    lookupC Agent124.FwdW3.fset (wordCode [14, 13, 9]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [14, 4, 4]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [14, 4, 13]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [14, 13, 4]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [14, 13, 13]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [5, 9, 3]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [5, 9, 8]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [2, 14, 11]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [2, 9, 1]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [2, 9, 4]) = some 0 :=
  checked_c_one_older_prefix_keys

example (v u s : Nat → Nat) (LV LU LS D E : Nat)
    (data : COneOlderGrowingData v u s LV LU LS D E)
    (oneE : E = 1)
    (mem : Agent124.Forward.Mem Agent124.FwdW3.fset [v 0, v 1, v 2]) :
    v 1 = 13 :=
  e_one_older_growing_second_forced v u s LV LU LS D E data oneE mem

#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlderForward.checked_c_one_older_prefix_keys
#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlderForward.e_one_older_growing_second_forced
