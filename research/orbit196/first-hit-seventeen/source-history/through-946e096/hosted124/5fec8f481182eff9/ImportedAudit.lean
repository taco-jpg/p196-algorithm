import P196.Actual196NineThirteenNineZeroSixthEarlier

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196NineThirteenNineHighSixthEarlier
open Actual196NineThirteenNineZeroSixthEarlier

example
    (t L w : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hw : w<2) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[2,8,7,2+2*w]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ t-1<t ∧
      K+1=L ∧ nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 :=
  Actual196NineThirteenNineZeroSixthEarlier.actual_two_eight_seven_small_fourth_growing_predecessor t L w d hL hw hd hp

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[4,16,14,4,7,3] ∨
      wordPrefix (columnSum d L) 6=[4,16,14,9,6,13]) :
    FourSixteenFourteenZeroSixthEarlierHistory t L d :=
  Actual196NineThirteenNineZeroSixthEarlier.actual_four_sixteen_fourteen_zero_sixth_earlier t L d hL hd hp

example
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s])
    (old : NineThirteenNineHighSixthEarlierHistory t L v s d) :
    NineThirteenNineZeroSixthEarlierHistory t L v s d :=
  Actual196NineThirteenNineZeroSixthEarlier.refine_nine_thirteen_nine_zero_sixth_earlier t L v s d hL hv hp old

example
    (t L v s : Nat) (d : Nat → Nat)
    (old : NineThirteenNineZeroSixthEarlierHistory t L v s d) :
    NineThirteenNineHighSixthEarlierHistory t L v s d :=
  Actual196NineThirteenNineZeroSixthEarlier.nine_thirteen_nine_zero_sixth_earlier_preserves t L v s d old

example
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) :
    NineThirteenNineZeroSixthEarlierHistory t L v s d :=
  Actual196NineThirteenNineZeroSixthEarlier.actual_nine_thirteen_nine_zero_sixth_earlier t L v s d hL hv hs hd hp

#check @Actual196NineThirteenNineZeroSixthEarlier.actual_two_eight_seven_small_fourth_growing_predecessor
#print axioms Actual196NineThirteenNineZeroSixthEarlier.actual_two_eight_seven_small_fourth_growing_predecessor
#check @Actual196NineThirteenNineZeroSixthEarlier.actual_four_sixteen_fourteen_zero_sixth_earlier
#print axioms Actual196NineThirteenNineZeroSixthEarlier.actual_four_sixteen_fourteen_zero_sixth_earlier
#check @Actual196NineThirteenNineZeroSixthEarlier.refine_nine_thirteen_nine_zero_sixth_earlier
#print axioms Actual196NineThirteenNineZeroSixthEarlier.refine_nine_thirteen_nine_zero_sixth_earlier
#check @Actual196NineThirteenNineZeroSixthEarlier.nine_thirteen_nine_zero_sixth_earlier_preserves
#print axioms Actual196NineThirteenNineZeroSixthEarlier.nine_thirteen_nine_zero_sixth_earlier_preserves
#check @Actual196NineThirteenNineZeroSixthEarlier.actual_nine_thirteen_nine_zero_sixth_earlier
#print axioms Actual196NineThirteenNineZeroSixthEarlier.actual_nine_thirteen_nine_zero_sixth_earlier

#check @Actual196NineThirteenNineZeroSixthEarlier.actual_two_eight_seven_small_fourth_growing_predecessor
#check @Actual196NineThirteenNineZeroSixthEarlier.actual_four_sixteen_fourteen_zero_sixth_earlier
#check @Actual196NineThirteenNineZeroSixthEarlier.refine_nine_thirteen_nine_zero_sixth_earlier
#check @Actual196NineThirteenNineZeroSixthEarlier.nine_thirteen_nine_zero_sixth_earlier_preserves
#check @Actual196NineThirteenNineZeroSixthEarlier.actual_nine_thirteen_nine_zero_sixth_earlier
