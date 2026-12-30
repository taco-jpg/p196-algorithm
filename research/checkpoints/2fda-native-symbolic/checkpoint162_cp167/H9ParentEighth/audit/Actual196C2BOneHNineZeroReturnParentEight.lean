import P196.Actual196C2BOneHNineZeroReturnParentEight

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8ConstrainedEighthExclusions
open Actual196C2BOneHNineZeroReturnParentEight

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (p : List Nat) (_hp : p ∈ excludedZeroReturnParentRoots),
    EightAncestorDead p :=
  Actual196C2BOneHNineZeroReturnParentEight.excluded_zero_return_parent_roots_dead

#check Actual196C2BOneHNineZeroReturnParentEight.excluded_zero_return_parent_roots_dead
#print axioms Actual196C2BOneHNineZeroReturnParentEight.excluded_zero_return_parent_roots_dead

example : ∀ (p : List Nat) (_hbad : p ∈ excludedZeroReturnParentRoots)
    (t L : Nat) (d : Nat → Nat) (_hL : 8≤L)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 8=p),
    False :=
  Actual196C2BOneHNineZeroReturnParentEight.excluded_zero_return_parent_roots_actual_impossible

#check Actual196C2BOneHNineZeroReturnParentEight.excluded_zero_return_parent_roots_actual_impossible
#print axioms Actual196C2BOneHNineZeroReturnParentEight.excluded_zero_return_parent_roots_actual_impossible

example : ∀ (t L a b s : Nat) (d : Nat → Nat)
    (_hL : 8≤L) (_ha : a<2) (_hb : b<2) (_hs : s<2)
    (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 8=
      [9,14,2+9*a,5+9*b,4+9*s,5,9,11]),
    a=1 ∧ (b=1 → s=1) :=
  Actual196C2BOneHNineZeroReturnParentEight.actual_hnine_zero_return_parent_bits

#check Actual196C2BOneHNineZeroReturnParentEight.actual_hnine_zero_return_parent_bits
#print axioms Actual196C2BOneHNineZeroReturnParentEight.actual_hnine_zero_return_parent_bits

