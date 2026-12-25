import P196.Actual196NongrowthAdjacency.TenEightTenExpandedFrontierEscape
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

#check (P196.Actual196NongrowthAdjacency.TenEightTenExpandedFrontierEscape.eighteen_step_path_reaches_expanded_frontier :
    (P : Nat → List Nat) → (x : Fin 19) →
    P 0 = [1,4,5,9,15] ++ [x.val] →
    (∀ i : Nat, i < 18 → LongCompatible (P i) (P (i + 1))) →
    ∃ j : Nat, 2 ≤ j ∧ j ≤ 11 ∧
      (P j).take 5 ∈ ([[2, 11, 2, 11, 15], [4, 17, 3, 0, 6], [4, 17, 7, 9, 16], [4, 17, 7, 10, 1], [4, 17, 7, 10, 5], [4, 17, 7, 14, 15], [5, 1, 11, 3, 8], [5, 1, 11, 7, 14], [5, 1, 11, 7, 18], [5, 1, 15, 13, 3], [5, 1, 15, 13, 8], [5, 1, 15, 17, 13], [5, 1, 15, 17, 18], [5, 2, 6, 3, 16], [5, 2, 6, 8, 1], [5, 2, 6, 8, 6], [5, 6, 1, 3, 14], [5, 6, 1, 3, 18], [5, 6, 1, 8, 4], [5, 6, 1, 8, 8], [5, 6, 5, 13, 13], [5, 6, 5, 13, 18], [5, 6, 5, 18, 3], [5, 6, 5, 18, 8], [5, 6, 11, 13, 1], [5, 6, 11, 13, 5], [5, 6, 11, 17, 11], [5, 6, 11, 17, 15], [5, 6, 16, 3, 1], [5, 6, 16, 3, 6], [5, 6, 16, 7, 11], [5, 6, 16, 7, 16], [9, 13, 7, 0, 8], [9, 13, 7, 0, 17], [9, 13, 7, 9, 8], [9, 13, 7, 18, 8], [9, 13, 7, 18, 9], [9, 13, 7, 18, 17], [9, 13, 16, 0, 8], [9, 13, 16, 0, 17], [9, 13, 16, 9, 17], [9, 13, 16, 18, 8], [9, 13, 16, 18, 9], [9, 13, 16, 18, 17], [9, 14, 7, 9, 3], [9, 14, 7, 18, 3], [9, 14, 7, 18, 12], [9, 14, 16, 18, 3], [9, 14, 16, 18, 12]] : List (List Nat)))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenExpandedFrontierEscape.eighteen_step_path_reaches_expanded_frontier
