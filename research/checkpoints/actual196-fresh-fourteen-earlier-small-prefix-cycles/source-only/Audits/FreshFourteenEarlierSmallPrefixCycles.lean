import P196.Actual196NongrowthAdjacency.FreshFourteenEarlierSmallPrefixCycles

open SevenColumn SevenColumn.Certificate
open P196.Actual196NongrowthAdjacency.FreshFourteenEarlierSmallPrefixCycles

set_option autoImplicit false
set_option Elab.async false

example (a n : Nat) (small : a=4 ∨ a=5) :
    ∃ q, BackPath (LongEdge 4) n [3,10,17,a] q :=
  @three_ten_seventeen_small_arbitrary_back_paths a n small

example (a : Nat) (small : a=4 ∨ a=5) :
    ¬ ∃ bound : Nat, ∀ (n : Nat) (q : Word),
      BackPath (LongEdge 4) n [3,10,17,a] q → n≤bound :=
  @three_ten_seventeen_small_no_finite_back_bound a small

example (a : Nat) (small : a=4 ∨ a=5)
    (tree : RankTree) (rank : Nat)
    (checked : CheckedRows tree (fastLongPred 4)) :
    lookup tree [3,10,17,a] ≠ some rank :=
  @three_ten_seventeen_small_not_in_checked_rank_tree a small tree rank checked

example (n : Nat) : ∃ q, BackPath (LongEdge 4) n [3,10,17,4] q :=
  @three_ten_seventeen_small_arbitrary_back_paths 4 n (Or.inl rfl)

example (n : Nat) : ∃ q, BackPath (LongEdge 4) n [3,10,17,5] q :=
  @three_ten_seventeen_small_arbitrary_back_paths 5 n (Or.inr rfl)

#check @P196.Actual196NongrowthAdjacency.FreshFourteenEarlierSmallPrefixCycles.three_ten_seventeen_small_arbitrary_back_paths
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenEarlierSmallPrefixCycles.three_ten_seventeen_small_arbitrary_back_paths
#check @P196.Actual196NongrowthAdjacency.FreshFourteenEarlierSmallPrefixCycles.three_ten_seventeen_small_no_finite_back_bound
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenEarlierSmallPrefixCycles.three_ten_seventeen_small_no_finite_back_bound
#check @P196.Actual196NongrowthAdjacency.FreshFourteenEarlierSmallPrefixCycles.three_ten_seventeen_small_not_in_checked_rank_tree
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenEarlierSmallPrefixCycles.three_ten_seventeen_small_not_in_checked_rank_tree
