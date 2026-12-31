import P196.Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth

open Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh.low_one_eleventh_word
example
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n)
    (hK : 12≤K)
    (hi10 : I 10=1) (hir11 : DecimalDigits.carry I (L-11)=1)
    (hh10 : H 10=4) (hg9 : 10≤G 9)
    (hj9 : j 9=9) (hjl10 : DecimalDigits.carry j 10=0)
    (hjr10 : DecimalDigits.carry j (S-10)=1)
    (hq9 : q 9=8+9*DecimalDigits.carry q (K-9))
    (hmodes : LowOneTenthModes L H G F E) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n ∧
    LowOneEleventhPorts K S L q j I H E :=
  Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh.low_one_eleventh_word R K S L N M V v r q j I H G F E A P C a b c d e f g h x y z v0 w n history hK hi10 hir11 hh10 hg9 hj9 hjl10 hjr10 hq9 hmodes
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh.low_one_eleventh_word

#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh.actual_ten_eighteen_low_one_eleventh_original_ninth
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14)
    (hi10 : columnSum i L 10=1) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum i L 11=9 ∧ DecimalDigits.carry (columnSum i L) (L-12)=1 ∧
    columnSum h L 11=9 ∧
    2≤columnSum e L 10 ∧ columnSum e L 10≤5 ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    5≤columnSum c V 10 ∧ columnSum c V 10≤8 ∧
    K0=V ∧ Canonical (orbit 196 (t+7)) s W0 ∧
    ∃ terminal bb dd rr : Nat → Nat,
      Canonical (orbit 196 (t+3)) terminal V ∧
      Canonical (orbit 196 (t+4)) bb V ∧
      Canonical (orbit 196 (t+5)) dd V ∧
      Canonical (orbit 196 (t+6)) rr V ∧
      (∀ k, k<V → columnSum terminal V k=columnSum c V k) ∧
      OriginalJZeroSuccessorFrame V W0
        (columnSum terminal V) (columnSum bb V) (columnSum dd V)
        (columnSum rr V) (columnSum s W0) ∧
      columnSum rr V 8=3 ∧
      ((columnSum rr V 9=5 ∧ columnSum s W0 9=8) ∨
       (columnSum rr V 9=6 ∧ columnSum s W0 9=9)) :=
  Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh.actual_ten_eighteen_low_one_eleventh_original_ninth t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7 hi10
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh.actual_ten_eighteen_low_one_eleventh_original_ninth

#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh.low_one_eleventh_word
#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneEleventh.actual_ten_eighteen_low_one_eleventh_original_ninth
