import P196.Actual196FirstGrowingFifteenEThreeTenEightFollowing

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (i h g ri rh rg : Nat)
    (hi : i≤18) (hri : ri≤1) (hrh : rh≤1) (hrg : rg≤1)
    (hIr : SevenColumn.carry i ri=1)
    (hIH : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i ri)
    (hHr : SevenColumn.carry h rh=1)
    (hHG : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h rh)
    (hGr : SevenColumn.carry g rg=1) :
    (i=14 ∧ ri=0 ∧ h=9 ∧ rh=1 ∧ g=9 ∧ rg=1) ∨
    (i=16 ∧ ri=1 ∧ h=14 ∧ rh=1 ∧ g=9 ∧ rg=1) ∨
    (i=17 ∧ ((ri=0 ∧ h=15) ∨ (ri=1 ∧ h=16))) ∨
    (i=18 ∧ ((ri=0 ∧ h=17) ∨ (ri=1 ∧ h=18))) :=
  @Actual196FirstGrowingFifteenEThreeTenEightFollowing.ten_eight_following_scalar i h g ri rh rg hi hri hrh hrg hIr hIH hHr hHG hGr

#check @Actual196FirstGrowingFifteenEThreeTenEightFollowing.ten_eight_following_scalar
#print axioms Actual196FirstGrowingFifteenEThreeTenEightFollowing.ten_eight_following_scalar

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s)
    (hi7 : columnSum i L 7=10) (hs5 : columnSum s W0 5=8) :
    FifteenEThreeNinthActualHistory t tI L N M V K0 W0 v i h g f e a p c s ∧
    ((columnSum i L 9=14 ∧ DecimalDigits.carry (columnSum i L) (L-10)=0 ∧
      columnSum h L 9=9 ∧ DecimalDigits.carry (columnSum h L) (L-10)=1 ∧
      columnSum g L 9=9 ∧ DecimalDigits.carry (columnSum g L) (L-10)=1) ∨
     (columnSum i L 9=16 ∧ DecimalDigits.carry (columnSum i L) (L-10)=1 ∧
      columnSum h L 9=14 ∧ DecimalDigits.carry (columnSum h L) (L-10)=1 ∧
      columnSum g L 9=9 ∧ DecimalDigits.carry (columnSum g L) (L-10)=1) ∨
     (columnSum i L 9=17 ∧
      ((DecimalDigits.carry (columnSum i L) (L-10)=0 ∧ columnSum h L 9=15) ∨
       (DecimalDigits.carry (columnSum i L) (L-10)=1 ∧ columnSum h L 9=16))) ∨
     (columnSum i L 9=18 ∧
      ((DecimalDigits.carry (columnSum i L) (L-10)=0 ∧ columnSum h L 9=17) ∨
       (DecimalDigits.carry (columnSum i L) (L-10)=1 ∧ columnSum h L 9=18)))) :=
  @Actual196FirstGrowingFifteenEThreeTenEightFollowing.actual_ten_terminal_eight_following_cases t tI L N M V K0 W0 v i h g f e a p c s history hi7 hs5

#check @Actual196FirstGrowingFifteenEThreeTenEightFollowing.actual_ten_terminal_eight_following_cases
#print axioms Actual196FirstGrowingFifteenEThreeTenEightFollowing.actual_ten_terminal_eight_following_cases


#check @Actual196FirstGrowingFifteenEThreeTenEightFollowing.ten_eight_following_scalar
#check @Actual196FirstGrowingFifteenEThreeTenEightFollowing.actual_ten_terminal_eight_following_cases
