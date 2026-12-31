import P196.Actual196NineThirteenZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196NineThirteenZeroObstruction

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (p q : Nat → Nat) (K L : Nat)
    (hK : 4≤K) (ha : Admissible K p) (hq : Admissible L q)
    (hwidth : K+1=L)
    (hcols : ∀ i, i<L → nextColumns p K i=q i)
    (hg : DecimalDigits.carry p K=1)
    (hp : wordPrefix q 3=[1,4,2])
    (hback : DecimalDigits.carry q (L-3)=0) : False :=
  @Actual196NineThirteenZeroObstruction.one_four_two_zero_reverse_growing_impossible p q K L hK ha hq hwidth hcols hg hp hback

#check @Actual196NineThirteenZeroObstruction.one_four_two_zero_reverse_growing_impossible
#print axioms Actual196NineThirteenZeroObstruction.one_four_two_zero_reverse_growing_impossible

example (t L : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3=[9,13,0]) : False :=
  @Actual196NineThirteenZeroObstruction.actual_nine_thirteen_zero_impossible t L d hL hd hp

#check @Actual196NineThirteenZeroObstruction.actual_nine_thirteen_zero_impossible
#print axioms Actual196NineThirteenZeroObstruction.actual_nine_thirteen_zero_impossible

#check @Actual196NineThirteenZeroObstruction.one_four_two_zero_reverse_growing_impossible
#check @Actual196NineThirteenZeroObstruction.actual_nine_thirteen_zero_impossible
