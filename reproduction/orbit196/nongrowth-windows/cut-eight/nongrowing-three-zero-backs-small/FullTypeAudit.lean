import P196.Orbit196.NongrowthWindows.CutEight.NongrowingThreeZeroBacksSmall

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open P196.Direct196Nongrowth

example (d u r : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u) (hr : Admissible L r)
    (hi : i<L) (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hDU : nextColumns d L i=u i) (hUR : nextColumns u L i=r i)
    (hDLow : carry d i=1) (hULow : carry u i=0)
    (hDBack : backCarry d L i=0) (hUBack : backCarry u L i=0)
    (hRBack : backCarry r L i=0) :
    d i≤1 ∧ u i≤4 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=0 ∧
    u i=2*d i+1+backCarry d L (i+1) ∧
    r i=2*u i+backCarry u L (i+1) := by
  exact @P196.Direct196Nongrowth.NongrowingThreeZeroBacksSmall.nongrowing_three_zero_backs_small d u r L i hd hu hr hi hDNG hUNG hDU hUR hDLow hULow hDBack hUBack hRBack

#print axioms P196.Direct196Nongrowth.NongrowingThreeZeroBacksSmall.nongrowing_three_zero_backs_small
