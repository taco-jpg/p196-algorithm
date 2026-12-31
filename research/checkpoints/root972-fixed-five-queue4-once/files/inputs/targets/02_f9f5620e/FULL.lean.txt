import P196.Direct196Overflow.BTwoCompleteEighthCaps
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.EighthBoundaryTrace
open Direct196Overflow.BTwoCompleteEighthCaps
set_option autoImplicit false

example : firstCandidates = [[12,18,18,18,6,1,8], [12,18,18,18,6,1,17], [12,18,18,18,6,10,8], [12,18,18,18,6,10,17], [12,18,18,18,15,1,8], [12,18,18,18,15,1,17], [12,18,18,18,15,10,8], [12,18,18,18,15,10,17]] := rfl

example : forbiddenBlocks = firstCandidates.map (fun c =>
    [c, [3,12,18,18,15,7,9], [7,5,18,18,11,15,18], [14,11,17,18,4,12,17]]) ++
  [[[12,18,18,18,18,4,9], [3,12,18,18,18,13,14],
    [7,5,18,18,18,8,10], [14,11,17,18,17,18,1]]] := rfl

example :
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [14,11,17,18,4,12,17] →
      w ∈ [[7,5,18,18,11,15,18]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [7,5,18,18,11,15,18] →
      w ∈ [[3,12,18,18,15,7,9]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [3,12,18,18,15,7,9] →
      w ∈ firstCandidates) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [14,11,17,18,17,18,1] →
      w ∈ [[7,5,18,18,18,8,10]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [7,5,18,18,18,8,10] →
      w ∈ [[3,12,18,18,18,13,14]]) ∧
    (∀ w : List Nat, w ∈ fastPrefixPredecessors [3,12,18,18,18,13,14] →
      w ∈ [[12,18,18,18,18,4,9]]) :=
  cached_raw_rows

example
    (heads : List (List Nat)) (member : heads ∈ forbiddenBlocks) :
    propagate heads (List.range 19) = [] :=
  recorded_blocks_empty heads member

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [14,11,17,18,4,12,17]) : False :=
  actual_fourteen_eleven_seventeen_four_twelve_impossible t n d can head

example
    (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7 = [14,11,17,18,17,18,1]) : False :=
  actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible t n d can head

#print axioms Direct196Overflow.BTwoCompleteEighthCaps.firstCandidates
#print axioms Direct196Overflow.BTwoCompleteEighthCaps.forbiddenBlocks
#print axioms Direct196Overflow.BTwoCompleteEighthCaps.cached_raw_rows
#print axioms Direct196Overflow.BTwoCompleteEighthCaps.recorded_blocks_empty
#print axioms Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_four_twelve_impossible
#print axioms Direct196Overflow.BTwoCompleteEighthCaps.actual_fourteen_eleven_seventeen_seventeen_eighteen_impossible
