import P196.Direct196Overflow.BGrowingYEightObstruction
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroMinimalPrefixCarryProduct
open Direct196Overflow.AZeroProductChoiceCompleteness
open Direct196Overflow.BFiveMinimalGapParity
open Direct196Overflow.BGrowingYEightObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

#check (ten_column_prefix_empty : eightPrefix 8=[])
#print axioms Direct196Overflow.BGrowingYEightObstruction.ten_column_prefix_empty

#check (short_minimal_centres_rejected : shortCentreCheck=true)
#print axioms Direct196Overflow.BGrowingYEightObstruction.short_minimal_centres_rejected

#check (literal_product_prefix_member : ∀ (p : Nat → List State) (xs : Nat → List Nat)
    (word : List Nat) (j : Nat) (ss : List (List State))
    (_hstep : ∀ i, i<word.length →
      (xs (j+i),p (j+i+1))∈productStep (p (j+i)) (word.getD i 0))
    (_hp : p j∈ss),
p (j+word.length)∈runOutputs word ss)
#print axioms Direct196Overflow.BGrowingYEightObstruction.literal_product_prefix_member

#check (long_zero_prefix_empty : ∀ (m : Nat) (_hm : 8≤m),
eightPrefix m=[])
#print axioms Direct196Overflow.BGrowingYEightObstruction.long_zero_prefix_empty

#check (minimal_gap_growing_y_impossible : ∀ (m : Nat) (s : List State) (z : List Nat × List State)
    (_hm : 4≤m) (_hr : s∈eightPrefix m)
    (_hz : z∈productStep s 11) (_hc : growingYCentre z.2=true),
False)
#print axioms Direct196Overflow.BGrowingYEightObstruction.minimal_gap_growing_y_impossible
