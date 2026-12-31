import P196.Actual196FirstGrowingFifteenHeadEighteenNextPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenHeadEighteenNextPorts

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (R K S L : Nat) (r q j I : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (_hi : FifteenTwoGrowingFrame K S L q j I a b c d e f g h)
    (_ht : HeadEighteenGrowingFrame R K c d r q x y z v w n),
  FifteenHeadEighteenNextFrame R K S L r q j I
      a b c d e f g h x y z v w n :=
  Actual196FirstGrowingFifteenHeadEighteenNextPorts.refine_fifteen_head_eighteen_next_ports

#check Actual196FirstGrowingFifteenHeadEighteenNextPorts.refine_fifteen_head_eighteen_next_ports
#print axioms Actual196FirstGrowingFifteenHeadEighteenNextPorts.refine_fifteen_head_eighteen_next_ports

example : ∀ (R K S L : Nat) (r q j I : Nat → Nat)
    (a b c d e f g h x y z v w n : Nat)
    (_hs : FifteenHeadEighteenNextFrame R K S L r q j I
      a b c d e f g h x y z v w n),
  FifteenTwoGrowingFrame K S L q j I a b c d e f g h ∧
      HeadEighteenGrowingFrame R K c d r q x y z v w n :=
  Actual196FirstGrowingFifteenHeadEighteenNextPorts.fifteen_head_eighteen_next_preserves

#check Actual196FirstGrowingFifteenHeadEighteenNextPorts.fifteen_head_eighteen_next_preserves
#print axioms Actual196FirstGrowingFifteenHeadEighteenNextPorts.fifteen_head_eighteen_next_preserves


#check @Actual196FirstGrowingFifteenHeadEighteenNextPorts.refine_fifteen_head_eighteen_next_ports
#check @Actual196FirstGrowingFifteenHeadEighteenNextPorts.fifteen_head_eighteen_next_preserves
