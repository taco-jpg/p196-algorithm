import P196.Actual196NongrowthAdjacency.TenEightTenFiveRankFrontier

/-!
Expanded imported expected type for the source-only bounded rank frontier.
This audit is also uncompiled.  No rank closure, cycle, or actual-orbit
realization is asserted.
-/
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.TenEightTenFiveRankFrontier.bounded_rank_frontier :
    prefixPredecessors [10,8,10,8,17] =
      [[5,4,5,4,8],[9,18,1,7,9],[9,18,10,7,9]] ∧
    prefixPredecessors [9,9,0,17,11] =
      [[4,9,10,8,5],[4,14,9,18,5]] ∧
    BackPath (fun p q : List Nat => q ∈ prefixPredecessors p) 3 [10,8,10,8,17] [9,9,0,17,11] ∧
    BackPath (fun p q : List Nat => q ∈ prefixPredecessors p) 52 [9,9,0,17,11] [1,16,2,2,15] ∧
    (∀ (tree : RankTree), CheckedRows tree prefixPredecessors →
      (∀ r : Nat, lookup tree [9,9,0,17,11] = some r → 52 ≤ r) ∧
      (∀ r : Nat, lookup tree [10,8,10,8,17] = some r →
        55 ≤ r ∧
        ∃ s : Nat, lookup tree [9,9,0,17,11] = some s ∧ 3 + s ≤ r)))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFiveRankFrontier.bounded_rank_frontier
