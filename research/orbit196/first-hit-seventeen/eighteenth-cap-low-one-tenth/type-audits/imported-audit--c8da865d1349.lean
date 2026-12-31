import P196.Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEightIncoming
open Actual196FirstGrowingFifteenEThreeTenEighteenBoundary
open Actual196FirstGrowingFifteenEThreeTenEighteenDoubleZero
open Actual196FirstGrowingFifteenEThreeTenEighteenTenth
open Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext
open Actual196FirstGrowingFifteenEThreeTenEighteenLowSuccessorTenth
open Actual196FirstGrowingFifteenEThreeTenEighteenLowTwoTenth
open Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 10<V) (hc6 : C 6=9) (hc7 : C 7=14)
    (hc8 : C 8=17) (hc9 : C 9=2)
    (hc10lo : 4≤C 10) (hc10hi : C 10≤9) (hs5 : S 5=8) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    R 8=3 ∧ LowOneOriginalNinthCases (C 10) (R 9) (S 9) :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.original_fourteen_seventeen_small_ninth_cases V W C B D R S history hwidth hc6 hc7 hc8 hc9 hc10lo hc10hi hs5

#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.original_fourteen_seventeen_small_ninth_cases
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.original_fourteen_seventeen_small_ninth_cases

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14)
    (hi10 : columnSum i L 10=1) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    DecimalDigits.carry (columnSum i L) (L-11)=1 ∧ columnSum h L 10=4 ∧
    ((DecimalDigits.carry (columnSum h L) (L-11)=0 ∧ columnSum g L 10=9 ∧
       DecimalDigits.carry (columnSum g L) (L-11)=1 ∧ columnSum f L 10=0 ∧
       columnSum e L 10=1+DecimalDigits.carry (columnSum f L) (L-11)) ∨
     (DecimalDigits.carry (columnSum h L) (L-11)=1 ∧ columnSum g L 10=10 ∧
       columnSum f L 10=1+DecimalDigits.carry (columnSum g L) (L-11) ∧
       columnSum e L 10=3+2*DecimalDigits.carry (columnSum g L) (L-11)+
         DecimalDigits.carry (columnSum f L) (L-11))) ∧
    1≤columnSum e L 10 ∧ columnSum e L 10≤6 ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    4≤columnSum c V 10 ∧ columnSum c V 10≤9 :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.actual_ten_eighteen_low_one_tenth_terminal t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7 hi10

#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.actual_ten_eighteen_low_one_tenth_terminal
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.actual_ten_eighteen_low_one_tenth_terminal

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=14)
    (hi10 : columnSum i L 10=1) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    DecimalDigits.carry (columnSum i L) (L-11)=1 ∧ columnSum h L 10=4 ∧
    ((DecimalDigits.carry (columnSum h L) (L-11)=0 ∧ columnSum g L 10=9 ∧
       DecimalDigits.carry (columnSum g L) (L-11)=1 ∧ columnSum f L 10=0 ∧
       columnSum e L 10=1+DecimalDigits.carry (columnSum f L) (L-11)) ∨
     (DecimalDigits.carry (columnSum h L) (L-11)=1 ∧ columnSum g L 10=10 ∧
       columnSum f L 10=1+DecimalDigits.carry (columnSum g L) (L-11) ∧
       columnSum e L 10=3+2*DecimalDigits.carry (columnSum g L) (L-11)+
         DecimalDigits.carry (columnSum f L) (L-11))) ∧
    1≤columnSum e L 10 ∧ columnSum e L 10≤6 ∧
    columnSum c V 10=columnSum e L 10+3 ∧
    4≤columnSum c V 10 ∧ columnSum c V 10≤9 ∧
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
      LowOneOriginalNinthCases (columnSum c V 10)
        (columnSum rr V 9) (columnSum s W0 9) :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.actual_ten_eighteen_low_one_tenth_original_ninth t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7 hi10

#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.actual_ten_eighteen_low_one_tenth_original_ninth
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.actual_ten_eighteen_low_one_tenth_original_ninth

#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.original_fourteen_seventeen_small_ninth_cases
#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.actual_ten_eighteen_low_one_tenth_terminal
#check @Actual196FirstGrowingFifteenEThreeTenEighteenLowOneTenth.actual_ten_eighteen_low_one_tenth_original_ninth
