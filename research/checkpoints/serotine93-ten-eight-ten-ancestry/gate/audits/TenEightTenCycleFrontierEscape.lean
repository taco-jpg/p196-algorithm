import P196.Actual196NongrowthAdjacency.TenEightTenCycleFrontierEscape
set_option autoImplicit false
set_option Elab.async false
#check (P196.Actual196NongrowthAdjacency.TenEightTenCycleFrontierEscape.eighteen_step_path_reaches_frontier :
  ∀ (P : Nat → List Nat) (x : Fin 19),
    P 0 = [1,4,5,9,15] ++ [x.val] →
    (∀ i : Nat, i < 18 → SevenColumn.LongCompatible (P i) (P (i + 1))) →
    ∃ j : Nat, 1 ≤ j ∧ j ≤ 10 ∧ (P j).take 5 ∈ [[1,4,5,14,14],[5,2,6,3,11],[9,14,7,0,12],[9,14,16,0,3],[9,14,16,0,12],[9,14,16,9,12],[10,3,2,7,17],[10,3,2,16,8],[10,3,2,16,17],[10,3,11,7,8],[10,3,11,7,17],[10,3,11,16,8],[10,3,11,16,17],[10,4,12,7,12],[10,4,12,16,3],[10,4,12,16,12],[10,12,2,7,8],[10,12,2,7,17],[10,12,2,16,8],[10,12,2,16,17],[10,12,11,7,8],[10,12,11,7,17],[10,12,11,16,8],[10,12,11,16,17],[10,13,3,7,3],[10,13,3,7,12],[10,13,3,16,3],[10,13,3,16,12],[10,13,12,7,3],[10,13,12,7,12],[10,13,12,16,3],[10,13,12,16,12]])
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenCycleFrontierEscape.eighteen_step_path_reaches_frontier
