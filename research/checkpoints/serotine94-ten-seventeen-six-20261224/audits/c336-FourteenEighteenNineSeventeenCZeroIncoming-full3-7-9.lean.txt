import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming

set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits FoldedDecimal DecimalPrefixObstruction
  NormalizationBridge P196.Prefix10171.Branch1279Transport
  Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroFourth
  Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming

example
    (s : Nat → Nat) (LS : Nat) (data : CZeroFourthData s LS) :
    9 ≤ LS := by
  exact c_zero_width_ge_nine s LS data

example
    (u s : Nat → Nat) (LU LS : Nat)
    (haU : Admissible LU u) (us : PhysicalStep u s LU LS)
    (data : CZeroFourthData s LS) :
    CZeroIncomingData u s LU LS := by
  exact physical_c_zero_incoming u s LU LS haU us data

example
    (v u s : Nat → Nat) (LV LU LS : Nat)
    (haV : Admissible LV v) (vu : PhysicalStep v u LV LU)
    (data : CZeroIncomingData u s LU LS) :
    CZeroOlderData v u s LV LU LS := by
  exact physical_c_zero_older v u s LV LU LS haV vu data

#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming.c_zero_width_ge_nine
#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming.physical_c_zero_incoming
#print axioms Direct196Nongrowth.FourteenEighteenNineSeventeenCZeroIncoming.physical_c_zero_older
