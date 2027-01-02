import P196.Actual196NongrowthAdjacency.NonfullBSecondLowCarryInverseRankBound

open SevenColumn SevenColumn.Certificate
open P196.Actual196NongrowthAdjacency.NonfullBSecondLowCarryInverseRankBound
set_option autoImplicit false

example (n a : Nat) (q : List Nat)
    (choice : a=3 ∨ a=4 ∨ a=5 ∨ a=12 ∨ a=13 ∨ a=14)
    (path : BackPath (LongEdge 7) n [10,12,18,11,16,15,a] q) : n≤3 :=
  second_low_carry_seventh_paths_bound n a q choice path

#check P196.Actual196NongrowthAdjacency.NonfullBSecondLowCarryInverseRankBound.second_low_carry_seventh_paths_bound
#print axioms P196.Actual196NongrowthAdjacency.NonfullBSecondLowCarryInverseRankBound.second_low_carry_seventh_paths_bound
