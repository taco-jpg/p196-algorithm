import P196.Direct196Overflow.AZeroProductChoiceCompleteness
open Direct196Overflow
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroFoldedPredecessorExperiment
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
set_option autoImplicit false
set_option Elab.async false
open Direct196Overflow.AZeroProductChoiceCompleteness

#check (stepChoices_complete : ∀ (s t : State) (x y : Nat)
    (_ht : Transition s x t) (_he : emit s x t.high=y),
(x,t) ∈ stepChoices s y)
#print axioms Direct196Overflow.AZeroProductChoiceCompleteness.stepChoices_complete

#check (productStep_complete : ∀ (ss ts : List State) (xs : List Nat) (y : Nat)
    (_h : ProductColumn ss xs ts y),
(xs,ts) ∈ productStep ss y)
#print axioms Direct196Overflow.AZeroProductChoiceCompleteness.productStep_complete
