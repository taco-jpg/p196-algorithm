import P196.Actual196C2BOneHNineParentNinthSmall

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Direct196Overflow
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneHNineParentNinthSmall

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (p : List Nat) (_hp : p ∈ excludedNinthRoots),
  NineAncestorDead p :=
  Actual196C2BOneHNineParentNinthSmall.excluded_ninth_roots_dead

example : ∀ {p : List Nat} (_hdead : NineAncestorDead p),
  ∀ (t L : Nat) (d : Nat → Nat), 9≤L →
      Canonical (orbit 196 t) d L →
      wordPrefix (columnSum d L) 9=p → False :=
  Actual196C2BOneHNineParentNinthSmall.nine_ancestor_dead_actual_impossible

example : ∀ (t L x : Nat) (d : Nat → Nat)
    (_hL : 9≤L) (_hd : Canonical (orbit 196 t) d L)
    (_hp : wordPrefix (columnSum d L) 9=[9,14,11,5,4,5,9,11,x])
    (_hx : (1≤x ∧ x≤4) ∨ (10≤x ∧ x≤13)),
  x≤4 :=
  Actual196C2BOneHNineParentNinthSmall.actual_hnine_parent_zero_zero_ninth_small

#check Actual196C2BOneHNineParentNinthSmall.excluded_ninth_roots_dead
#print axioms Actual196C2BOneHNineParentNinthSmall.excluded_ninth_roots_dead
#check Actual196C2BOneHNineParentNinthSmall.nine_ancestor_dead_actual_impossible
#print axioms Actual196C2BOneHNineParentNinthSmall.nine_ancestor_dead_actual_impossible
#check Actual196C2BOneHNineParentNinthSmall.actual_hnine_parent_zero_zero_ninth_small
#print axioms Actual196C2BOneHNineParentNinthSmall.actual_hnine_parent_zero_zero_ninth_small


#check @Actual196C2BOneHNineParentNinthSmall.excluded_ninth_roots_dead
#check @Actual196C2BOneHNineParentNinthSmall.nine_ancestor_dead_actual_impossible
#check @Actual196C2BOneHNineParentNinthSmall.actual_hnine_parent_zero_zero_ninth_small
