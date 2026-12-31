import P196.Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneHighSeventhTerminalEight
open Actual196FirstGrowingFifteenEThreeNinthCoupling
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeTenEighteenOriginalNext

open Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (x a b c e u b9 v d8 d9 w r8 z s8 : Nat)
    (hxlo : 6≤x) (hxhi : x≤10)
    (ha : a<2) (hb : b<2) (hc : c<2) (he : e<2)
    (hu : u=SevenColumn.carry x a)
    (hb9 : b9=SevenColumn.lowDigit x 1+SevenColumn.lowDigit x a)
    (hv : v=SevenColumn.carry b9 b)
    (hd8 : d8=3+2*u+v)
    (hd9 : d9=SevenColumn.lowDigit b9 0+SevenColumn.lowDigit b9 b)
    (hw : w=SevenColumn.carry d9 c)
    (hr8 : r8=2*d8+w)
    (hz : z=SevenColumn.carry r8 e)
    (hs8 : s8=SevenColumn.lowDigit r8 0+SevenColumn.lowDigit 6 z) :
    HighEighthCases u r8 s8 :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.high_eighth_scalar x a b c e u b9 v d8 d9 w r8 z s8 hxlo hxhi ha hb hc he hu hb9 hv hd8 hd9 hw hr8 hz hs8

#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.high_eighth_scalar
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.high_eighth_scalar

example
    (V W : Nat) (C B D R S : Nat → Nat)
    (history : OriginalJZeroSuccessorFrame V W C B D R S)
    (hwidth : 9<V) (hc6 : C 6=9) (hc7 : C 7=15)
    (hc8 : C 8=10) (hc9lo : 6≤C 9) (hc9hi : C 9≤10)
    (hs5 : S 5=8) :
    OriginalJZeroSuccessorFrame V W C B D R S ∧
    S 6=5 ∧ S 7=7 ∧
    HighEighthCases (DecimalDigits.carry C (V-9)) (R 8) (S 8) :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.original_fifteen_ten_eighth V W C B D R S history hwidth hc6 hc7 hc8 hc9lo hc9hi hs5

#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.original_fifteen_ten_eighth
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.original_fifteen_ten_eighth

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8)
    (hi9 : columnSum i L 9=18) (hc7 : columnSum c V 7=15) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum s W0 6=5 ∧ columnSum s W0 7=7 ∧
    (columnSum s W0 8=7 ∨ columnSum s W0 8=13 ∨
      columnSum s W0 8=14 ∨ columnSum s W0 8=15 ∨ columnSum s W0 8=16) :=
  @Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.actual_ten_eighteen_high_eighth t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5 hi9 hc7

#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.actual_ten_eighteen_high_eighth
#print axioms Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.actual_ten_eighteen_high_eighth

#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.high_eighth_scalar
#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.original_fifteen_ten_eighth
#check @Actual196FirstGrowingFifteenEThreeTenEighteenHighEighth.actual_ten_eighteen_high_eighth
