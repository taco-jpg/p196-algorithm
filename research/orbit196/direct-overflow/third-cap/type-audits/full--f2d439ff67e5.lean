import P196.Direct196Overflow.BFourteenTwoEightNineCap
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.EighthBoundaryTrace
open Direct196Overflow.BFourteenTwoEightNineCap
set_option autoImplicit false

example : oldestCandidates = [[1,15,5,5,18,6,7],
    [12,7,4,7,9,4,9],
    [12,7,4,7,18,4,9],
    [12,7,4,16,18,4,9],
    [12,7,13,7,9,4,9],
    [12,7,13,7,18,4,9],
    [12,7,13,16,18,4,9],
    [12,16,4,7,9,4,9],
    [12,16,4,7,18,4,9],
    [12,16,4,16,18,4,9],
    [12,16,13,7,9,4,9],
    [12,16,13,7,18,4,9],
    [12,16,13,16,18,4,9]] := rfl

example : (∀ w : List Nat, w ∈ fastPrefixPredecessors [14,2,8,9,8,18,1] →
      w ∈ [[7,1,4,4,14,8,10]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [7,1,4,4,14,8,10] →
      w ∈ [[3,10,11,11,16,13,14]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [3,10,11,11,16,13,14] →
      w ∈ oldestCandidates) :=
  cached_raw_rows

example (w : List Nat) (member : w ∈ oldestCandidates) :
    w.take 3 = [1,15,5] ∨
      propagate [w, [3,10,11,11,16,13,14], [7,1,4,4,14,8,10],
        [14,2,8,9,8,18,1]] (List.range 19) = [] :=
  oldest_candidate_alternative w member

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [14,2,8,9,8,18,1]) : False :=
  actual_fourteen_two_eight_nine_impossible t n d can head

#print axioms Direct196Overflow.BFourteenTwoEightNineCap.oldestCandidates
#print axioms Direct196Overflow.BFourteenTwoEightNineCap.cached_raw_rows
#print axioms Direct196Overflow.BFourteenTwoEightNineCap.oldest_candidate_alternative
#print axioms Direct196Overflow.BFourteenTwoEightNineCap.actual_fourteen_two_eight_nine_impossible
