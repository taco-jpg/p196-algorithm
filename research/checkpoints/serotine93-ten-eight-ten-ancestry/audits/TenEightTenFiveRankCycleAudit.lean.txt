import P196.Actual196NongrowthAdjacency.TenEightTenFiveRankCycle

/-!
UNCOMPILED imported expected-type audit for the exact282/285 entry paths,
positive9-edge closed cycle, and every-rank obstruction.
The full original CheckedRows relation is retained. No physical realization
or actual196 membership premise or conclusion is introduced.
-/
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.TenEightTenFiveRankCycle.reachable_cycle_blocks_checked_ranks :
    BackPath (fun p q : List Nat => q ∈ prefixPredecessors p) 282 [9,9,0,17,11] [1,4,5,9,15] ∧
    BackPath (fun p q : List Nat => q ∈ prefixPredecessors p) 285 [10,8,10,8,17] [1,4,5,9,15] ∧
    BackPath (fun p q : List Nat => q ∈ prefixPredecessors p) 9 [1,4,5,9,15] [1,4,5,9,15] ∧
    (∀ (tree : RankTree), CheckedRows tree prefixPredecessors →
      lookup tree [9,9,0,17,11] = none ∧
      lookup tree [10,8,10,8,17] = none ∧
      ∀ bound : Nat,
        checkInitial tree bound [9,9,0,17,11] = false ∧
        checkInitial tree bound [10,8,10,8,17] = false))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFiveRankCycle.reachable_cycle_blocks_checked_ranks
