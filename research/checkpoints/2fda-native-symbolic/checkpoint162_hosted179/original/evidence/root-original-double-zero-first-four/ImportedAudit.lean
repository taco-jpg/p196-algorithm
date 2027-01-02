import P196.Actual196OriginalDoubleZeroFirstFour

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneSameCOriginalSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 29<V) (hC10 : C 10=0) (hC11 : C 11=10)
    (hblock : ∀ j, 12≤j → j≤21 → C j=18)
    (hC22 : C 22=12) (hC23 : C 23=7) (hC24 : C 24=12) (hC25 : C 25=15) :
S 0=10 ∧ S 1=4 ∧ S 2=14 ∧ S 3=16 ∧ S 4=11 ∧
    S 12=13 ∧ S 13=15 ∧ (∀ j, 14≤j → j≤20 → S j=18) ∧
    S 21=16 ∧ S 22=13 ∧ S 23=12 ∧ S 24=11 :=
  Actual196OriginalDoubleZeroFirstFour.same_successor_double_zero_first_four
    V W C B D R S frame hV hC10 hC11 hblock hC22 hC23 hC24 hC25

#print axioms Actual196OriginalDoubleZeroFirstFour.same_successor_double_zero_first_four

#check @Actual196OriginalDoubleZeroFirstFour.same_successor_double_zero_first_four
