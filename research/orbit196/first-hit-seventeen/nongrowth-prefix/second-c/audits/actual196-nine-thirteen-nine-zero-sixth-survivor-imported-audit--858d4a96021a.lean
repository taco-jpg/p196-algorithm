import P196.Actual196NineThirteenNineZeroSixthSurvivor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196NineThirteenNineZeroSixthSurvivor

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,8,7,4,13,6]) : False :=
  Actual196NineThirteenNineZeroSixthSurvivor.actual_two_eight_seven_four_thirteen_six_impossible t L d hL hd hp

example
    (t L : Nat) (d : Nat → Nat)
    (old : FourSixteenFourteenZeroSixthEarlierHistory t L d) :
    FourSixteenFourteenZeroSixthSurvivorHistory t L d :=
  Actual196NineThirteenNineZeroSixthSurvivor.refine_four_sixteen_fourteen_zero_sixth_survivor t L d old

example
    (t L : Nat) (d : Nat → Nat)
    (old : FourSixteenFourteenZeroSixthSurvivorHistory t L d) :
    FourSixteenFourteenZeroSixthEarlierHistory t L d :=
  Actual196NineThirteenNineZeroSixthSurvivor.four_sixteen_fourteen_zero_sixth_survivor_preserves t L d old

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,16,14,4,7,3] ∨
      wordPrefix (columnSum d L) 6=[4,16,14,9,6,13]) :
    FourSixteenFourteenZeroSixthSurvivorHistory t L d :=
  Actual196NineThirteenNineZeroSixthSurvivor.actual_four_sixteen_fourteen_zero_sixth_survivor t L d hL hd hp

#check @Actual196NineThirteenNineZeroSixthSurvivor.actual_two_eight_seven_four_thirteen_six_impossible
#print axioms Actual196NineThirteenNineZeroSixthSurvivor.actual_two_eight_seven_four_thirteen_six_impossible
#check @Actual196NineThirteenNineZeroSixthSurvivor.refine_four_sixteen_fourteen_zero_sixth_survivor
#print axioms Actual196NineThirteenNineZeroSixthSurvivor.refine_four_sixteen_fourteen_zero_sixth_survivor
#check @Actual196NineThirteenNineZeroSixthSurvivor.four_sixteen_fourteen_zero_sixth_survivor_preserves
#print axioms Actual196NineThirteenNineZeroSixthSurvivor.four_sixteen_fourteen_zero_sixth_survivor_preserves
#check @Actual196NineThirteenNineZeroSixthSurvivor.actual_four_sixteen_fourteen_zero_sixth_survivor
#print axioms Actual196NineThirteenNineZeroSixthSurvivor.actual_four_sixteen_fourteen_zero_sixth_survivor

#check @Actual196NineThirteenNineZeroSixthSurvivor.actual_two_eight_seven_four_thirteen_six_impossible
#check @Actual196NineThirteenNineZeroSixthSurvivor.refine_four_sixteen_fourteen_zero_sixth_survivor
#check @Actual196NineThirteenNineZeroSixthSurvivor.four_sixteen_fourteen_zero_sixth_survivor_preserves
#check @Actual196NineThirteenNineZeroSixthSurvivor.actual_four_sixteen_fourteen_zero_sixth_survivor
