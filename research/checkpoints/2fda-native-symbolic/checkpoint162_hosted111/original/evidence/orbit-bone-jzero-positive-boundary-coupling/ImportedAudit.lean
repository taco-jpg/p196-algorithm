import P196.Actual196C2BOneJZeroPositiveBoundaryCoupling

open DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196C2BOneJZeroPositiveBoundaryScalar
open Actual196C2BOneJZeroPositiveBoundaryCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_input : FirstGrowingPositivePortFrame L N M V v I H G F E A P C),
  (C 6=9 ∧ (C 7=10 ∨ C 7=11)) ∨ C 6=10 :=
  Actual196C2BOneJZeroPositiveBoundaryCoupling.first_growing_positive_terminal_cases

#check Actual196C2BOneJZeroPositiveBoundaryCoupling.first_growing_positive_terminal_cases
#print axioms Actual196C2BOneJZeroPositiveBoundaryCoupling.first_growing_positive_terminal_cases

example : ∀ (V W : Nat) (C B D R S : Nat → Nat)
    (_history : OriginalJZeroSuccessorFrame V W C B D R S)
    (_hc : (C 6=9 ∧ (C 7=10 ∨ C 7=11)) ∨ C 6=10),
  False :=
  Actual196C2BOneJZeroPositiveBoundaryCoupling.positive_terminal_successor_contradiction

#check Actual196C2BOneJZeroPositiveBoundaryCoupling.positive_terminal_successor_contradiction
#print axioms Actual196C2BOneJZeroPositiveBoundaryCoupling.positive_terminal_successor_contradiction

example : ∀ (L N M V W v : Nat) (I H G F E A P C B D R S : Nat → Nat)
    (_positive : FirstGrowingPositivePortFrame L N M V v I H G F E A P C)
    (_successors : OriginalJZeroSuccessorFrame V W C B D R S),
  False :=
  Actual196C2BOneJZeroPositiveBoundaryCoupling.first_growing_positive_same_successor_impossible

#check Actual196C2BOneJZeroPositiveBoundaryCoupling.first_growing_positive_same_successor_impossible
#print axioms Actual196C2BOneJZeroPositiveBoundaryCoupling.first_growing_positive_same_successor_impossible

#check @Actual196C2BOneJZeroPositiveBoundaryCoupling.first_growing_positive_terminal_cases
#check @Actual196C2BOneJZeroPositiveBoundaryCoupling.positive_terminal_successor_contradiction
#check @Actual196C2BOneJZeroPositiveBoundaryCoupling.first_growing_positive_same_successor_impossible
