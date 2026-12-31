import P196.Actual196FiveSeventeenNineEightEarlier

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196ElevenSixOneHighSixthBits
open Actual196FiveSeventeenNineEightEarlier

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,18,16,15,4,4]) : False :=
  @Actual196FiveSeventeenNineEightEarlier.actual_two_eighteen_sixteen_fifteen_four_four_impossible t L d hL hd hp

#check @Actual196FiveSeventeenNineEightEarlier.actual_two_eighteen_sixteen_fifteen_four_four_impossible
#print axioms Actual196FiveSeventeenNineEightEarlier.actual_two_eighteen_sixteen_fifteen_four_four_impossible

example (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[2,18,16,15,9,3]) :
    TwoEighteenNineThreeEarlierHistory t L d :=
  @Actual196FiveSeventeenNineEightEarlier.actual_two_eighteen_sixteen_fifteen_nine_three_earlier t L d hL hd hp

#check @Actual196FiveSeventeenNineEightEarlier.actual_two_eighteen_sixteen_fifteen_nine_three_earlier
#print axioms Actual196FiveSeventeenNineEightEarlier.actual_two_eighteen_sixteen_fifteen_nine_three_earlier

example (t L : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,17,14,11,9,8]) :
    FiveSeventeenNineEightEarlierHistory t L d :=
  @Actual196FiveSeventeenNineEightEarlier.actual_five_seventeen_nine_eight_earlier t L d hL hd hp

#check @Actual196FiveSeventeenNineEightEarlier.actual_five_seventeen_nine_eight_earlier
#print axioms Actual196FiveSeventeenNineEightEarlier.actual_five_seventeen_nine_eight_earlier

example (t L : Nat) (d : Nat → Nat)
    (old : ElevenFifteenTenNongrowingHistory t L d) :
    ElevenFifteenTenEarlierHistory t L d :=
  @Actual196FiveSeventeenNineEightEarlier.refine_eleven_fifteen_ten_earlier t L d old

#check @Actual196FiveSeventeenNineEightEarlier.refine_eleven_fifteen_ten_earlier
#print axioms Actual196FiveSeventeenNineEightEarlier.refine_eleven_fifteen_ten_earlier

example (t L : Nat) (d : Nat → Nat)
    (h : ElevenFifteenTenEarlierHistory t L d) :
    ElevenFifteenTenNongrowingHistory t L d :=
  @Actual196FiveSeventeenNineEightEarlier.eleven_fifteen_ten_earlier_preserves t L d h

#check @Actual196FiveSeventeenNineEightEarlier.eleven_fifteen_ten_earlier_preserves
#print axioms Actual196FiveSeventeenNineEightEarlier.eleven_fifteen_ten_earlier_preserves

example (t L a b : Nat) (d : Nat → Nat)
    (hL : 7≤L) (ha : a<2) (hb : b<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,6+9*a,1+9*b,3,9,18]) :
    a=1 ∧ b=1 ∧ ElevenFifteenTenEarlierHistory t L d :=
  @Actual196FiveSeventeenNineEightEarlier.actual_eleven_six_one_high_sixth_earlier t L a b d hL ha hb hd hp

#check @Actual196FiveSeventeenNineEightEarlier.actual_eleven_six_one_high_sixth_earlier
#print axioms Actual196FiveSeventeenNineEightEarlier.actual_eleven_six_one_high_sixth_earlier

#check @Actual196FiveSeventeenNineEightEarlier.actual_two_eighteen_sixteen_fifteen_four_four_impossible
#check @Actual196FiveSeventeenNineEightEarlier.actual_two_eighteen_sixteen_fifteen_nine_three_earlier
#check @Actual196FiveSeventeenNineEightEarlier.actual_five_seventeen_nine_eight_earlier
#check @Actual196FiveSeventeenNineEightEarlier.refine_eleven_fifteen_ten_earlier
#check @Actual196FiveSeventeenNineEightEarlier.eleven_fifteen_ten_earlier_preserves
#check @Actual196FiveSeventeenNineEightEarlier.actual_eleven_six_one_high_sixth_earlier
