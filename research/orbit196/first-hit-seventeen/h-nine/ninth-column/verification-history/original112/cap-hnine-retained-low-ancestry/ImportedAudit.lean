import P196.Actual196C2BOneHNineRetainedLowAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneHNineParentLowNinth
open Actual196C2BOneHNineRetainedLowAncestry

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_hL : 9≤L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 9=[1,4,6,5,7,15,5,8,12]),
  TerminalTwelveSourceHistory t L d :=
  Actual196C2BOneHNineRetainedLowAncestry.actual_terminal_twelve_source_history

example : prefixPredecessors [9,14,11,5,4,5,9,11,1] =
      [[4,17,5,2,12,2,4,15,10]] ∧
    prefixPredecessors [9,14,11,5,4,5,9,11,2] =
      [[4,17,5,2,12,2,4,15,10]] ∧
    prefixPredecessors [4,17,5,2,12,2,4,15,10] =
      [[2,8,12,10,15,10,11,17,4]] ∧
    prefixPredecessors [2,8,12,10,15,10,11,17,4] =
      [[1,4,6,5,7,15,5,8,12]] :=
  Actual196C2BOneHNineRetainedLowAncestry.retained_low_inverse_rows

example : ∀ (t L x : Nat) (d : Nat → Nat)
    (_hL : 9≤L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,x])
    (_hx : 1≤x ∧ x≤2),
  RetainedLowRootHistory t L x d :=
  Actual196C2BOneHNineRetainedLowAncestry.actual_retained_low_root_history

example : ∀ (t L x : Nat) (d : Nat → Nat)
    (_hL : 9≤L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,x])
    (_hx : 1≤x ∧ x≤2),
  20≤L :=
  Actual196C2BOneHNineRetainedLowAncestry.actual_retained_low_root_width_twenty

#check Actual196C2BOneHNineRetainedLowAncestry.actual_terminal_twelve_source_history
#print axioms Actual196C2BOneHNineRetainedLowAncestry.actual_terminal_twelve_source_history
#check Actual196C2BOneHNineRetainedLowAncestry.retained_low_inverse_rows
#print axioms Actual196C2BOneHNineRetainedLowAncestry.retained_low_inverse_rows
#check Actual196C2BOneHNineRetainedLowAncestry.actual_retained_low_root_history
#print axioms Actual196C2BOneHNineRetainedLowAncestry.actual_retained_low_root_history
#check Actual196C2BOneHNineRetainedLowAncestry.actual_retained_low_root_width_twenty
#print axioms Actual196C2BOneHNineRetainedLowAncestry.actual_retained_low_root_width_twenty

#check @Actual196C2BOneHNineRetainedLowAncestry.actual_terminal_twelve_source_history
#check @Actual196C2BOneHNineRetainedLowAncestry.retained_low_inverse_rows
#check @Actual196C2BOneHNineRetainedLowAncestry.actual_retained_low_root_history
#check @Actual196C2BOneHNineRetainedLowAncestry.actual_retained_low_root_width_twenty
