import P196.Actual196C2BOneHNineParentLowNinth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneHNineParentLowNinth

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : prefixPredecessors [1,4,6,5,7,15,5,8,12] = terminalTwelvePredecessors ∧
    prefixPredecessors [2,8,12,10,15,10,11,17,5] =
      [[1,4,6,5,7,15,5,8,12]] ∧
    prefixPredecessors [4,17,5,2,12,2,4,15,11] =
      [[2,8,12,10,15,10,11,17,5]] ∧
    prefixPredecessors [9,14,11,5,4,5,9,11,3] =
      [[4,17,5,2,12,2,4,15,11]] ∧
    prefixPredecessors [9,14,11,5,4,5,9,11,4] =
      [[4,17,5,2,12,2,4,15,11]] :=
  @Actual196C2BOneHNineParentLowNinth.low_ninth_inverse_rows

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_hL : 9≤L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 9=[1,4,6,5,7,15,5,8,12]),
  DecimalDigits.carry (columnSum d L) (L-9)=0 :=
  @Actual196C2BOneHNineParentLowNinth.actual_terminal_twelve_reverse_nine_zero

example : ∀ (t L : Nat) (d : Nat → Nat)
    (_hL : 9≤L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 9=[2,8,12,10,15,10,11,17,5]),
  False :=
  @Actual196C2BOneHNineParentLowNinth.actual_two_eight_twelve_terminal_five_impossible

example : ∀ (t L x : Nat) (d : Nat → Nat)
    (_hL : 9≤L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,x])
    (_hx : 1≤x ∧ x≤4),
  x≤2 :=
  @Actual196C2BOneHNineParentLowNinth.actual_hnine_parent_low_ninth_at_most_two

#check @Actual196C2BOneHNineParentLowNinth.low_ninth_inverse_rows
#print axioms Actual196C2BOneHNineParentLowNinth.low_ninth_inverse_rows
#check @Actual196C2BOneHNineParentLowNinth.actual_terminal_twelve_reverse_nine_zero
#print axioms Actual196C2BOneHNineParentLowNinth.actual_terminal_twelve_reverse_nine_zero
#check @Actual196C2BOneHNineParentLowNinth.actual_two_eight_twelve_terminal_five_impossible
#print axioms Actual196C2BOneHNineParentLowNinth.actual_two_eight_twelve_terminal_five_impossible
#check @Actual196C2BOneHNineParentLowNinth.actual_hnine_parent_low_ninth_at_most_two
#print axioms Actual196C2BOneHNineParentLowNinth.actual_hnine_parent_low_ninth_at_most_two

#check @Actual196C2BOneHNineParentLowNinth.low_ninth_inverse_rows
#check @Actual196C2BOneHNineParentLowNinth.actual_terminal_twelve_reverse_nine_zero
#check @Actual196C2BOneHNineParentLowNinth.actual_two_eight_twelve_terminal_five_impossible
#check @Actual196C2BOneHNineParentLowNinth.actual_hnine_parent_low_ninth_at_most_two
