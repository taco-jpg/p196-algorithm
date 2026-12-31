import P196.Actual196C2BOneSameCOriginalSuccessor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneSameCOriginalSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s) :
    OriginalActualSuccessorHistory t K W s :=
  Actual196C2BOneSameCOriginalSuccessor.refine_original_fifth_to_sixth_history t L N M V K W v e a p c s actual original

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalActualSuccessorHistory t K W s)
    (hv : v=0) :
    K=V ∧ SameCOriginalSuccessorFrame t V W c s :=
  Actual196C2BOneSameCOriginalSuccessor.original_sixth_same_c_successor_frame t L N M V K W v e a p c s actual original hv

example
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) :
    K=V ∧ SameCOriginalSuccessorFrame t V W c s :=
  Actual196C2BOneSameCOriginalSuccessor.original_fifth_same_c_successor_frame t L N M V K W v e a p c s actual original hv

#check @Actual196C2BOneSameCOriginalSuccessor.refine_original_fifth_to_sixth_history
#print axioms Actual196C2BOneSameCOriginalSuccessor.refine_original_fifth_to_sixth_history
#check @Actual196C2BOneSameCOriginalSuccessor.original_sixth_same_c_successor_frame
#print axioms Actual196C2BOneSameCOriginalSuccessor.original_sixth_same_c_successor_frame
#check @Actual196C2BOneSameCOriginalSuccessor.original_fifth_same_c_successor_frame
#print axioms Actual196C2BOneSameCOriginalSuccessor.original_fifth_same_c_successor_frame

#check @Actual196C2BOneSameCOriginalSuccessor.refine_original_fifth_to_sixth_history
#check @Actual196C2BOneSameCOriginalSuccessor.original_sixth_same_c_successor_frame
#check @Actual196C2BOneSameCOriginalSuccessor.original_fifth_same_c_successor_frame
