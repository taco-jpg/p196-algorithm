import P196.Direct196Overflow.BFourCZeroEighthCaps
open Lychrel196 DecimalDigits FoldedDecimal SevenColumn SevenColumnProjection
open Agent124.CodeCert Agent124.Forward
open Direct196Overflow.EighthBoundaryTrace
open Direct196Overflow.BFourCZeroEighthCaps
set_option autoImplicit false
example (variant : Fin 4) :
    Direct196Overflow.BFourCZeroEighthCaps.familyHead variant = if variant.val=0 then [14,2,8,9,4,11,14] else if variant.val=1 then [14,2,8,18,4,2,5] else if variant.val=2 then [18,7,5,8,13,15,17] else [18,7,5,8,13,6,10] := rfl
example (variant : Fin 4) :
    Direct196Overflow.BFourCZeroEighthCaps.recordedBlocks variant = if variant.val=0 then [[[1,15,5,5,17,15,11], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,4,7,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,4,7,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,4,16,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,4,16,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,13,7,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,13,7,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,13,16,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,7,13,16,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,4,7,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,4,7,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,4,16,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,4,16,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,13,7,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,13,7,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,13,16,8,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]], [[12,16,13,16,17,13,9], [3,10,11,11,15,12,3], [7,1,4,4,12,5,7], [14,2,8,9,4,11,14]]] else if variant.val=1 then [[[1,15,5,7,0,5,5], [3,10,11,14,0,10,10], [7,1,4,9,2,1,2], [14,2,8,18,4,2,5]], [[12,7,4,9,10,18,1], [3,10,11,14,0,10,10], [7,1,4,9,2,1,2], [14,2,8,18,4,2,5]], [[12,7,4,9,10,18,10], [3,10,11,14,0,10,10], [7,1,4,9,2,1,2], [14,2,8,18,4,2,5]], [[12,16,4,9,10,18,1], [3,10,11,14,0,10,10], [7,1,4,9,2,1,2], [14,2,8,18,4,2,5]], [[12,16,4,9,10,18,10], [3,10,11,14,0,10,10], [7,1,4,9,2,1,2], [14,2,8,18,4,2,5]]] else if variant.val=2 then [[[2,5,17,17,13,6,6], [4,11,15,16,7,13,13], [9,3,12,13,16,7,8], [18,7,5,8,13,15,17]], [[13,7,8,17,9,3,9], [4,11,15,16,7,13,13], [9,3,12,13,16,7,8], [18,7,5,8,13,15,17]], [[13,7,17,17,9,3,9], [4,11,15,16,7,13,13], [9,3,12,13,16,7,8], [18,7,5,8,13,15,17]], [[13,16,8,17,9,3,9], [4,11,15,16,7,13,13], [9,3,12,13,16,7,8], [18,7,5,8,13,15,17]], [[13,16,17,17,9,3,9], [4,11,15,16,7,13,13], [9,3,12,13,16,7,8], [18,7,5,8,13,15,17]]] else [[[2,5,17,17,13,5,3], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,7,8,17,9,1,6], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,7,8,17,9,1,15], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,7,17,17,9,1,6], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,7,17,17,9,1,15], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,16,8,17,9,1,6], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,16,8,17,9,1,15], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,16,17,17,9,1,6], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]], [[13,16,17,17,9,1,15], [4,11,15,16,7,11,7], [9,3,12,13,16,2,15], [18,7,5,8,13,6,10]]] := rfl
example (variant : Fin 4) (a b c : List Nat)
    (ha : a ∈ fastPrefixPredecessors (familyHead variant))
    (hb : b ∈ fastPrefixPredecessors a) (hc : c ∈ fastPrefixPredecessors b) :
    [c,b,a,familyHead variant] ∈ recordedBlocks variant :=
  Direct196Overflow.BFourCZeroEighthCaps.cached_tree_coverage variant a b c ha hb hc
example (variant : Fin 4) (a b c : List Nat)
    (member : [c,b,a,familyHead variant] ∈ recordedBlocks variant) :
    ¬ Mem Agent124.FwdW3.fset (c.take 3) ∨
      propagate [c,b,a,familyHead variant] (List.range 19)=[] :=
  Direct196Overflow.BFourCZeroEighthCaps.recorded_case variant a b c member
example (variant : Fin 4) (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=familyHead variant) : False :=
  Direct196Overflow.BFourCZeroEighthCaps.actual_czero_four_heads_impossible variant t n d can head
#print axioms Direct196Overflow.BFourCZeroEighthCaps.familyHead
#print axioms Direct196Overflow.BFourCZeroEighthCaps.recordedBlocks
#print axioms Direct196Overflow.BFourCZeroEighthCaps.cached_tree_coverage
#print axioms Direct196Overflow.BFourCZeroEighthCaps.recorded_case
#print axioms Direct196Overflow.BFourCZeroEighthCaps.actual_czero_four_heads_impossible
