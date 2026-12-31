import P196.Actual196FirstGrowingFifteenRemainingCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenRemainingScalar
open Actual196FirstGrowingFifteenRemainingCoupling

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_hs : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (_hi15 : I 6=15), FifteenSixthAlternativesFrame L N M V v I H G F E A P C :=
  @Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_sixth_alternatives

#check @Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_sixth_alternatives
#print axioms Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_sixth_alternatives

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_hs : FirstGrowingEighthRestriction L N M V v I H G F E A P C)
    (_hi15 : I 6=15) (_hne : E 6≠2), FifteenRemainingFrame L N M V v I H G F E A P C :=
  @Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_remaining_frame

#check @Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_remaining_frame
#print axioms Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_remaining_frame

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_hs : FifteenRemainingFrame L N M V v I H G F E A P C), FirstGrowingEighthRestriction L N M V v I H G F E A P C :=
  @Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_frame_preserves

#check @Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_frame_preserves
#print axioms Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_frame_preserves

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_hs : FifteenRemainingFrame L N M V v I H G F E A P C), FifteenRemainingTerminalFrame L N M V v I H G F E A P C :=
  @Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_remaining_terminal_frame

#check @Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_remaining_terminal_frame
#print axioms Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_remaining_terminal_frame

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C)
    (_hselected : E 6=4 ∨ (E 6=3 ∧ I 7=14)), (C 6=9 ∧ (C 7=10 ∨ C 7=11)) ∨ C 6=10 :=
  @Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_selected_terminal_cases

#check @Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_selected_terminal_cases
#print axioms Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_selected_terminal_cases

example : ∀ (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (_hs : FifteenRemainingTerminalFrame L N M V v I H G F E A P C), FifteenRemainingFrame L N M V v I H G F E A P C :=
  @Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_terminal_frame_preserves

#check @Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_terminal_frame_preserves
#print axioms Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_terminal_frame_preserves


#check @Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_sixth_alternatives
#check @Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_remaining_frame
#check @Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_frame_preserves
#check @Actual196FirstGrowingFifteenRemainingCoupling.refine_fifteen_remaining_terminal_frame
#check @Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_selected_terminal_cases
#check @Actual196FirstGrowingFifteenRemainingCoupling.fifteen_remaining_terminal_frame_preserves
