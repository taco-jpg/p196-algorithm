import P196.Actual196FirstGrowingSixteenTwelveThreeIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonSourceHeadEighteenActualHistory

open Actual196FirstGrowingSixteenTwelveIncoming

open Actual196FirstGrowingSixteenTwelveThreeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingSixteenTwelveThreeIncoming.twelve_three_same_incoming_ports
example
    (r q j i : Nat → Nat) (R K L M c d x y z v w n : Nat)
    (hq : Admissible K q) (hj : Admissible L j) (hi : Admissible M i)
    (hM : 8≤M) (hKL : K+1=L) (hLM : L+1=M)
    (hqmode : DecimalDigits.carry q K=1)
    (hjmode : DecimalDigits.carry j L=1)
    (hQJ : ∀ k, k<L → nextColumns q K k=j k)
    (hJI : ∀ k, k<M → nextColumns j L k=i k)
    (hpJ : wordPrefix j 6=[10,2,4,4,9,8])
    (hpI : wordPrefix i 6=[1,3,6,8,13,17])
    (hi6 : i 6=16) (hi7 : i 7=12) (hi8 : i 8=3)
    (hhead : HeadEighteenGrowingFrame R K c d r q x y z v w n) :
    j 8=9 ∧ DecimalDigits.carry j 9=1 ∧
    DecimalDigits.carry j (L-8)=0 ∧ DecimalDigits.carry j (L-9)=0 ∧
    DecimalDigits.carry i (M-9)=1 :=
  Actual196FirstGrowingSixteenTwelveThreeIncoming.twelve_three_same_incoming_ports r q j i R K L M c d x y z v w n hq hj hi hM hKL hLM hqmode hjmode hQJ hJI hpJ hpI hi6 hi7 hi8 hhead
#print axioms Actual196FirstGrowingSixteenTwelveThreeIncoming.twelve_three_same_incoming_ports

#check @Actual196FirstGrowingSixteenTwelveThreeIncoming.actual_sixteen_twelve_three_reverse_nine_one
example
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) (h7 : columnSum i L 7=12)
    (h8 : columnSum i L 8=3) :
    DecimalDigits.carry (columnSum i L) (L-9)=1 :=
  Actual196FirstGrowingSixteenTwelveThreeIncoming.actual_sixteen_twelve_three_reverse_nine_one t L i hL hi hp h6 h7 h8
#print axioms Actual196FirstGrowingSixteenTwelveThreeIncoming.actual_sixteen_twelve_three_reverse_nine_one

#check @Actual196FirstGrowingSixteenTwelveThreeIncoming.twelve_three_same_incoming_ports
#check @Actual196FirstGrowingSixteenTwelveThreeIncoming.actual_sixteen_twelve_three_reverse_nine_one
