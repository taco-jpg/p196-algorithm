import P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction

open SevenColumn
set_option autoImplicit false
set_option Elab.async false

example : ∀ (a b c d : Nat), a < 19 → b < 19 → c < 19 → d < 19 →
    ¬ ([7,13,12,11,14,b] ∈ prefixPredecessors [15,7,6,4,9,a] ∧
       [16,15,15,5,9,c] ∈ prefixPredecessors [7,13,12,11,14,b] ∧
       [8,7,17,12,9,d] ∈ prefixPredecessors [16,15,15,5,9,c]) :=
  P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction.no_cycle_fragment

#print axioms P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction.no_cycle_fragment

example : ∀ (a b c d : Nat), a < 19 → b < 19 → c < 19 → d < 19 →
    ¬ ([4,11,15,10,11,b] ∈ prefixPredecessors [9,3,12,2,3,a] ∧
       [13,7,8,2,9,c] ∈ prefixPredecessors [4,11,15,10,11,b] ∧
       [6,13,13,10,14,d] ∈ prefixPredecessors [13,7,8,2,9,c]) :=
  P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction.no_entry_fragment

#print axioms P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction.no_entry_fragment

example : ∀ (s : Nat → Nat), ¬
    ((∀ i, i < 22 → s i < 19) ∧
     (∀ i, i + 1 < 22 →
       (([[1,7,15,10,9],[10,6,9,1,17],[9,16,11,9,7],[18,7,4,5,2],[9,3,12,2,1],[4,11,15,10,10],[13,7,8,2,8],[6,13,13,10,13],[15,7,6,4,9],[7,13,12,11,14],[16,15,15,5,9],[8,7,17,12,9],[17,9,7,14,4],[8,14,13,6,12],[17,15,16,9,2],[8,17,17,14,0],[4,8,18,16,9],[2,4,9,8,4],[11,2,7,10,3],[5,11,3,5,1],[2,15,11,2,0],[1,7,15,10,9]] : List (List Nat))[i + 1]! ++ [s (i + 1)]) ∈
         prefixPredecessors (([[1,7,15,10,9],[10,6,9,1,17],[9,16,11,9,7],[18,7,4,5,2],[9,3,12,2,1],[4,11,15,10,10],[13,7,8,2,8],[6,13,13,10,13],[15,7,6,4,9],[7,13,12,11,14],[16,15,15,5,9],[8,7,17,12,9],[17,9,7,14,4],[8,14,13,6,12],[17,15,16,9,2],[8,17,17,14,0],[4,8,18,16,9],[2,4,9,8,4],[11,2,7,10,3],[5,11,3,5,1],[2,15,11,2,0],[1,7,15,10,9]] : List (List Nat))[i]! ++ [s i]))) :=
  P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction.no_saved_cycle_lift

#print axioms P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction.no_saved_cycle_lift

example : ∀ (s : Nat → Nat), ¬
    ((∀ i, i < 22 → s i < 19) ∧
     (∀ i, i + 1 < 22 →
       (([[1,7,15,11,4],[10,6,9,2,2],[9,16,11,9,11],[18,7,4,5,6],[9,3,12,2,3],[4,11,15,10,11],[13,7,8,2,9],[6,13,13,10,14],[15,7,6,4,9],[7,13,12,11,14],[16,15,15,5,9],[8,7,17,12,9],[17,9,7,14,4],[8,14,13,6,12],[17,15,16,9,2],[8,17,17,14,0],[4,8,18,16,9],[2,4,9,8,4],[11,2,7,10,3],[5,11,3,5,1],[2,15,11,2,0],[1,7,15,10,9]] : List (List Nat))[i + 1]! ++ [s (i + 1)]) ∈
         prefixPredecessors (([[1,7,15,11,4],[10,6,9,2,2],[9,16,11,9,11],[18,7,4,5,6],[9,3,12,2,3],[4,11,15,10,11],[13,7,8,2,9],[6,13,13,10,14],[15,7,6,4,9],[7,13,12,11,14],[16,15,15,5,9],[8,7,17,12,9],[17,9,7,14,4],[8,14,13,6,12],[17,15,16,9,2],[8,17,17,14,0],[4,8,18,16,9],[2,4,9,8,4],[11,2,7,10,3],[5,11,3,5,1],[2,15,11,2,0],[1,7,15,10,9]] : List (List Nat))[i]! ++ [s i]))) :=
  P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction.no_saved_entry_lift

#print axioms P196.Direct196Nongrowth.NeighborSixFixedCycleObstruction.no_saved_entry_lift
