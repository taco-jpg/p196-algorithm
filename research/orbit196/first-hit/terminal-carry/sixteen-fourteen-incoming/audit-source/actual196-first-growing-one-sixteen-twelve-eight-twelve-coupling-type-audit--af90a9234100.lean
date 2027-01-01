import P196.Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196TenTwoFourCommonGrowingSourceFrame
open Actual196OneThreeSixEightThirteenSeventeenUniqueIncoming
open Actual196TenTwoFourCommonGrowingPredecessor
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonSourceHeadEighteenActualHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingOneSixteenFourteenCoupling
open Actual196FirstGrowingOneSixteenTwelveCoupling
open Actual196FirstGrowingOneSixteenTwelveEightTwelveScalar
open Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.twelve_eight_twelve_same_incoming_tenth_lower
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
    (hi6 : i 6=16) (hi7 : i 7=12) (hi8 : i 8=8)
    (hhead : HeadEighteenGrowingFrame R K c d r q x y z v w n)
    (hi9 : i 9=12) :
    9≤i 10 :=
  Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.twelve_eight_twelve_same_incoming_tenth_lower r q j i R K L M c d x y z v w n hq hj hi hM hKL hLM hqmode hjmode hQJ hJI hpJ hpI hi6 hi7 hi8 hhead hi9
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.twelve_eight_twelve_same_incoming_tenth_lower

#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.actual_sixteen_twelve_eight_twelve_tenth_lower
example
    (t L : Nat) (i : Nat → Nat) (hL : 8≤L)
    (hi : Canonical (orbit 196 t) i L)
    (hp : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17])
    (h6 : columnSum i L 6=16) (h7 : columnSum i L 7=12)
    (h8 : columnSum i L 8=8) (h9 : columnSum i L 9=12) :
    9≤columnSum i L 10 :=
  Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.actual_sixteen_twelve_eight_twelve_tenth_lower t L i hL hi hp h6 h7 h8 h9
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.actual_sixteen_twelve_eight_twelve_tenth_lower

#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.twelve_eight_twelve_same_outgoing_tenth_upper
example
    (L N M V : Nat) (I H G F E A P C : Nat → Nat)
    (input : FirstGrowingEighthFrame L N M V 1 I H G F E A P C)
    (hL : 11≤L) (hi8 : I 8=8) (hH8 : H 8=18)
    (hGr9 : DecimalDigits.carry G (L-9)=0) (hi9 : I 9=12) :
    I 10≤8 :=
  Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.twelve_eight_twelve_same_outgoing_tenth_upper L N M V I H G F E A P C input hL hi8 hH8 hGr9 hi9
#print axioms Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.twelve_eight_twelve_same_outgoing_tenth_upper

#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.twelve_eight_twelve_same_incoming_tenth_lower
#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.actual_sixteen_twelve_eight_twelve_tenth_lower
#check @Actual196FirstGrowingOneSixteenTwelveEightTwelveCoupling.twelve_eight_twelve_same_outgoing_tenth_upper
