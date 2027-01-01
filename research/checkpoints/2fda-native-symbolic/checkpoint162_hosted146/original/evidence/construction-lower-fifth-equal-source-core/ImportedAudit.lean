import P196.Actual196TwelveTwelveLowerFifthEqualSourceAncestry

set_option autoImplicit false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196TwelveTwelveLowerFifthEqualSourceAncestry

#check @Actual196TwelveTwelveLowerFifthEqualSourceAncestry.actual_fifteen_zero_sixteen_selected_impossible
#print axioms Actual196TwelveTwelveLowerFifthEqualSourceAncestry.actual_fifteen_zero_sixteen_selected_impossible
#check @Actual196TwelveTwelveLowerFifthEqualSourceAncestry.actual_lower_fifth_equal_source_history
#print axioms Actual196TwelveTwelveLowerFifthEqualSourceAncestry.actual_lower_fifth_equal_source_history

example (t L w z : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hw : w<2) (hz : z<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[15,0,16,6+9*w,5+9*z]) : False :=
  Actual196TwelveTwelveLowerFifthEqualSourceAncestry.actual_fifteen_zero_sixteen_selected_impossible
    t L w z d hL hw hz hd hp

example (t L b : Nat) (d : Nat → Nat) (hL : 7≤L) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[12,12,15,7,4,6+2*b]) :
    LowerFifthEqualSourceActualHistory t L b d :=
  Actual196TwelveTwelveLowerFifthEqualSourceAncestry.actual_lower_fifth_equal_source_history
    t L b d hL hb hd hp

#check @Actual196TwelveTwelveLowerFifthEqualSourceAncestry.actual_fifteen_zero_sixteen_selected_impossible
#check @Actual196TwelveTwelveLowerFifthEqualSourceAncestry.actual_lower_fifth_equal_source_history
