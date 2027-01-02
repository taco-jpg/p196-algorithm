import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit.refine_sixteen_thirteen_eight_nine_exit
example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13) (hi17 : I 17=8) :
    FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n ∧
    E 16=9 ∧ E 17=9 ∧ E 18=9 ∧
    ∃ k, 19≤k ∧ k+1<L ∧ (I k=10 ∨ I k=14) ∧
      DecimalDigits.carry I k=0 ∧ DecimalDigits.carry H k=1 ∧
      DecimalDigits.carry G k=1 ∧ DecimalDigits.carry F k=1 ∧
      DecimalDigits.carry I (L-k)=1 ∧ DecimalDigits.carry H (L-k)=0 ∧
      DecimalDigits.carry G (L-k)=0 ∧ DecimalDigits.carry F (L-k)=0 ∧
      DecimalDigits.carry E (L-k)=0 ∧
      (∃ B p, (B=1 ∨ B=8) ∧ p<2 ∧ j (k-1)=B+9*p ∧ DecimalDigits.carry j k=p) ∧
      (∀ m, 19≤m → m<k → I m=9 ∧ H m=9 ∧ G m=9 ∧ F m=9 ∧ E m=9 ∧
        DecimalDigits.carry E (L-m)=0) :=
  refine_sixteen_thirteen_eight_nine_exit R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16 hi17

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit.refine_sixteen_thirteen_eight_nine_exit

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit.actual_sixteen_thirteen_eight_nine_exit
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=8) :
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum e L 16=9 ∧ columnSum e L 17=9 ∧ columnSum e L 18=9 ∧
    ∃ k, 19≤k ∧ k+1<L ∧ (columnSum i L k=10 ∨ columnSum i L k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧
      DecimalDigits.carry (columnSum h L) k=1 ∧
      DecimalDigits.carry (columnSum g L) k=1 ∧
      DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 19≤m → m<k →
        columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
        columnSum f L m=9 ∧ columnSum e L m=9 ∧
        DecimalDigits.carry (columnSum e L) (L-m)=0) :=
  actual_sixteen_thirteen_eight_nine_exit t tI L N M V K0 W0 v i h g f e a p c s
    history hi7 hi8 hi9 hi12 hi13 hi16 hi17

#print axioms Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit.actual_sixteen_thirteen_eight_nine_exit

#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit.refine_sixteen_thirteen_eight_nine_exit
#check @Actual196FirstGrowingFifteenEThreeSixteenThirteenEightNineExit.actual_sixteen_thirteen_eight_nine_exit
