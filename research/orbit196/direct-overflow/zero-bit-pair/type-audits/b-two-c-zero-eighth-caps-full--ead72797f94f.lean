import P196.Direct196Overflow.BTwoCZeroEighthCaps
open Lychrel196 DecimalDigits FoldedDecimal SevenColumn SevenColumnProjection
open Direct196Overflow.EighthBoundaryTrace
open Direct196Overflow.BTwoCZeroEighthCaps
set_option autoImplicit false
example (variant : Fin 2) :
    Direct196Overflow.BTwoCZeroEighthCaps.familyHead variant = if variant.val=0 then [14,11,17,18,13,11,14] else [14,11,17,18,4,11,1] := rfl
example (variant : Fin 2) :
    Direct196Overflow.BTwoCZeroEighthCaps.recordedBlocks variant = if variant.val=0 then [[[12,18,18,18,8,13,9], [3,12,18,18,17,12,3], [7,5,18,18,16,5,7], [14,11,17,18,13,11,14]], [[12,18,18,18,17,13,9], [3,12,18,18,17,12,3], [7,5,18,18,16,5,7], [14,11,17,18,13,11,14]]] else [[[12,18,18,18,6,10,9], [3,12,18,18,15,7,0], [7,5,18,18,11,15,0], [14,11,17,18,4,11,1]], [[12,18,18,18,15,10,9], [3,12,18,18,15,7,0], [7,5,18,18,11,15,0], [14,11,17,18,4,11,1]]] := rfl
example (variant : Fin 2) (a b c : List Nat)
    (ha : a ∈ fastPrefixPredecessors (familyHead variant))
    (hb : b ∈ fastPrefixPredecessors a) (hc : c ∈ fastPrefixPredecessors b) :
    [c,b,a,familyHead variant] ∈ recordedBlocks variant :=
  Direct196Overflow.BTwoCZeroEighthCaps.cached_tree_coverage variant a b c ha hb hc
example (variant : Fin 2) (a b c : List Nat)
    (member : [c,b,a,familyHead variant] ∈ recordedBlocks variant) :
    propagate [c,b,a,familyHead variant] (List.range 19)=[] :=
  Direct196Overflow.BTwoCZeroEighthCaps.recorded_empty variant a b c member
example (variant : Fin 2) (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=familyHead variant) : False :=
  Direct196Overflow.BTwoCZeroEighthCaps.actual_czero_two_heads_impossible variant t n d can head
#print axioms Direct196Overflow.BTwoCZeroEighthCaps.familyHead
#print axioms Direct196Overflow.BTwoCZeroEighthCaps.recordedBlocks
#print axioms Direct196Overflow.BTwoCZeroEighthCaps.cached_tree_coverage
#print axioms Direct196Overflow.BTwoCZeroEighthCaps.recorded_empty
#print axioms Direct196Overflow.BTwoCZeroEighthCaps.actual_czero_two_heads_impossible
