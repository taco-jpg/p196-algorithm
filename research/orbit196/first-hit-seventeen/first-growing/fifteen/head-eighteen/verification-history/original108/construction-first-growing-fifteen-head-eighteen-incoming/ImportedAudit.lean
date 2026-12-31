import P196.Actual196FirstGrowingFifteenHeadEighteenIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196CommonSourceHeadEighteenActualHistory
open Actual196FirstGrowingFifteenHeadEighteenNextPorts
open Actual196FirstGrowingFifteenHeadEighteenIncoming

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t K N L : Nat) (q j i : Nat → Nat)
    (a b c d e f g h : Nat)
    (_hq : Canonical (orbit 196 t) q K)
    (_hi : FifteenTwoGrowingFrame K N L
      (columnSum q K) (columnSum j N) (columnSum i L) a b c d e f g h),
  FifteenHeadEighteenActualExtension t K N L q j i a b c d e f g h :=
  Actual196FirstGrowingFifteenHeadEighteenIncoming.actual_fifteen_head_eighteen_extension

#check Actual196FirstGrowingFifteenHeadEighteenIncoming.actual_fifteen_head_eighteen_extension
#print axioms Actual196FirstGrowingFifteenHeadEighteenIncoming.actual_fifteen_head_eighteen_extension

example : ∀ (t L : Nat) (i : Nat → Nat) (_history : FifteenIncomingHistory t L i),
  FifteenHeadEighteenIncomingHistory t L i :=
  Actual196FirstGrowingFifteenHeadEighteenIncoming.refine_fifteen_head_eighteen_incoming_history

#check Actual196FirstGrowingFifteenHeadEighteenIncoming.refine_fifteen_head_eighteen_incoming_history
#print axioms Actual196FirstGrowingFifteenHeadEighteenIncoming.refine_fifteen_head_eighteen_incoming_history

example : ∀ (t L : Nat) (i : Nat → Nat)
    (_history : FifteenHeadEighteenIncomingHistory t L i),
  FifteenIncomingHistory t L i :=
  Actual196FirstGrowingFifteenHeadEighteenIncoming.fifteen_head_eighteen_incoming_preserves

#check Actual196FirstGrowingFifteenHeadEighteenIncoming.fifteen_head_eighteen_incoming_preserves
#print axioms Actual196FirstGrowingFifteenHeadEighteenIncoming.fifteen_head_eighteen_incoming_preserves


#check @Actual196FirstGrowingFifteenHeadEighteenIncoming.actual_fifteen_head_eighteen_extension
#check @Actual196FirstGrowingFifteenHeadEighteenIncoming.refine_fifteen_head_eighteen_incoming_history
#check @Actual196FirstGrowingFifteenHeadEighteenIncoming.fifteen_head_eighteen_incoming_preserves
