import P196.Direct196Overflow.BFourteenElevenEightNineCap
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Agent124.CodeCert Agent124.Forward
open Direct196Overflow.EighthBoundaryTrace
open Direct196Overflow.BFourteenElevenEightNineCap
set_option autoImplicit false

example : recordedBlocks = [[1,16,7,15,15,5,7],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,7,4,7,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,7,4,16,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,7,13,7,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,7,13,16,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,16,4,7,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,16,4,16,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,16,13,7,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[12,18,16,13,16,4,9],[3,12,16,11,11,11,14],[7,5,14,4,4,4,10],[14,11,8,9,8,9,1]] ::
  [[1,16,7,17,0,2,7],[3,12,16,14,1,4,15],[7,5,14,9,3,9,10],[14,11,8,9,8,9,1]] ::
  [[1,16,7,17,0,3,12],[3,12,16,14,1,7,5],[7,5,14,9,3,14,10],[14,11,8,9,8,9,1]] :: [] := rfl

example (a b c : List Nat)
    (ha : a ∈ fastPrefixPredecessors [14,11,8,9,8,9,1])
    (hb : b ∈ fastPrefixPredecessors a)
    (hc : c ∈ fastPrefixPredecessors b) :
    [c,b,a,[14,11,8,9,8,9,1]] ∈ recordedBlocks :=
  cached_tree_coverage a b c ha hb hc

example (a b c : List Nat)
    (member : [c,b,a,[14,11,8,9,8,9,1]] ∈ recordedBlocks) :
    c.take 3 = [1,16,7] ∨
      propagate [c,b,a,[14,11,8,9,8,9,1]] (List.range 19) = [] :=
  recorded_case a b c member

example : ¬ Mem Agent124.FwdW3.fset [1,16,7] := forbidden_oldest_prefix

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [14,11,8,9,8,9,1]) : False :=
  actual_fourteen_eleven_eight_nine_impossible t n d can head

#print axioms Direct196Overflow.BFourteenElevenEightNineCap.recordedBlocks
#print axioms Direct196Overflow.BFourteenElevenEightNineCap.cached_tree_coverage
#print axioms Direct196Overflow.BFourteenElevenEightNineCap.recorded_case
#print axioms Direct196Overflow.BFourteenElevenEightNineCap.forbidden_oldest_prefix
#print axioms Direct196Overflow.BFourteenElevenEightNineCap.actual_fourteen_eleven_eight_nine_impossible
