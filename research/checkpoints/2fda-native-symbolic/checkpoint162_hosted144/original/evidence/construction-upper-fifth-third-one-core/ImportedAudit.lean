import P196.Actual196TwelveTwelveUpperFifthThirdOneAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196TwelveTwelveLowerBitUpperFifthAncestry
open Actual196TwelveTwelveUpperFifthThirdOneAncestry
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_seven_ten_growing_predecessor
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[7,10]) :
    ∃ e K,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 2=[16,12] ∧ t-1<t := by
  exact @Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_seven_ten_growing_predecessor t L d hL hd hp
#print axioms Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_seven_ten_growing_predecessor

#check @Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_fifteen_zero_two_predecessor_history
example
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 2=[15,0]) :
    FifteenZeroTwoPredecessorHistory t L d := by
  exact @Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_fifteen_zero_two_predecessor_history t L d hL hd hp
#print axioms Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_fifteen_zero_two_predecessor_history

#check @Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_fifteen_zero_seven_six_nine_high_impossible
example
    (t L B : Nat) (d : Nat → Nat) (hL : 6≤L) (hB : 12≤B)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[15,0,7,6,9,B]) :
    False := by
  exact @Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_fifteen_zero_seven_six_nine_high_impossible t L B d hL hB hd hp
#print axioms Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_fifteen_zero_seven_six_nine_high_impossible

#check @Actual196TwelveTwelveUpperFifthThirdOneAncestry.refine_upper_fifth_actual_third_one
example
    (t L b n : Nat) (d : Nat → Nat)
    (old : UpperFifthActualIncomingHistory t L b n d) :
    UpperFifthActualThirdOneHistory t L b n d := by
  exact @Actual196TwelveTwelveUpperFifthThirdOneAncestry.refine_upper_fifth_actual_third_one t L b n d old
#print axioms Actual196TwelveTwelveUpperFifthThirdOneAncestry.refine_upper_fifth_actual_third_one

#check @Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_seven_ten_growing_predecessor
#check @Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_fifteen_zero_two_predecessor_history
#check @Actual196TwelveTwelveUpperFifthThirdOneAncestry.actual_fifteen_zero_seven_six_nine_high_impossible
#check @Actual196TwelveTwelveUpperFifthThirdOneAncestry.refine_upper_fifth_actual_third_one
