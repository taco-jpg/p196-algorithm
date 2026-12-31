import P196.Actual196FourSixteenFourteenNineHighSixthEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196FourSixteenFourteenNineHighSixthEarlier

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (K : Nat) (q : Nat → Nat)
    (hK : 6≤K) (ha : Admissible K q)
    (hg : DecimalDigits.carry q K=1)
    (hp : wordPrefix (nextColumns q K) 6=[2,8,7,4,13,8]) :
    TwoEightSevenFourThirteenEightGrowingFrame K q :=
  @Actual196FourSixteenFourteenNineHighSixthEarlier.two_eight_seven_four_thirteen_eight_growing_frame K q hK ha hg hp

#check @Actual196FourSixteenFourteenNineHighSixthEarlier.two_eight_seven_four_thirteen_eight_growing_frame
#print axioms Actual196FourSixteenFourteenNineHighSixthEarlier.two_eight_seven_four_thirteen_eight_growing_frame

example (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,8,7,4,13,8]) :
    ∃ e K,
      Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      TwoEightSevenFourThirteenEightGrowingFrame K (columnSum e K) :=
  @Actual196FourSixteenFourteenNineHighSixthEarlier.actual_two_eight_seven_four_thirteen_eight_growing_predecessor t L d hL hd hp

#check @Actual196FourSixteenFourteenNineHighSixthEarlier.actual_two_eight_seven_four_thirteen_eight_growing_predecessor
#print axioms Actual196FourSixteenFourteenNineHighSixthEarlier.actual_two_eight_seven_four_thirteen_eight_growing_predecessor

example (t L v : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,16,14,9,6,17+v]) :
    FourSixteenNineHighSixthEarlierHistory t L v d :=
  @Actual196FourSixteenFourteenNineHighSixthEarlier.actual_four_sixteen_fourteen_nine_high_sixth_earlier t L v d hL hv hd hp

#check @Actual196FourSixteenFourteenNineHighSixthEarlier.actual_four_sixteen_fourteen_nine_high_sixth_earlier
#print axioms Actual196FourSixteenFourteenNineHighSixthEarlier.actual_four_sixteen_fourteen_nine_high_sixth_earlier

#check @Actual196FourSixteenFourteenNineHighSixthEarlier.two_eight_seven_four_thirteen_eight_growing_frame
#check @Actual196FourSixteenFourteenNineHighSixthEarlier.actual_two_eight_seven_four_thirteen_eight_growing_predecessor
#check @Actual196FourSixteenFourteenNineHighSixthEarlier.actual_four_sixteen_fourteen_nine_high_sixth_earlier
