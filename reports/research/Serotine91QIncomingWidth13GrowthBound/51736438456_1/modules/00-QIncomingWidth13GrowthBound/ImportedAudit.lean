import P196.Direct196Nongrowth.QIncomingWidth13GrowthBound

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example
    (n : Nat) (d e : Nat → Nat)
    (hd : Canonical n d 13)
    (he : Canonical (step n) e 14)
    (hg : carry (columnSum d 13) 13 = 1)
    (hp : [columnSum d 13 0,columnSum d 13 1,columnSum d 13 2,
      columnSum d 13 3,columnSum d 13 4,columnSum d 13 5]=[9,16,11,9,7,2]) :
    columnSum e 14 6 ≤ 11 :=
  P196.Direct196Nongrowth.QIncomingWidth13GrowthBound.numeric_growth_middle_le_eleven n d e hd he hg hp

#print axioms P196.Direct196Nongrowth.QIncomingWidth13GrowthBound.numeric_growth_middle_le_eleven
