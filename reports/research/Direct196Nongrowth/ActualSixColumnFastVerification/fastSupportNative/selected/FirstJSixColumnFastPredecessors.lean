import P196.Agent104P620Witness.FastInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FirstJSixColumnFastPredecessors
open SevenColumn

def frontierRows : List (List Nat × List (List Nat)) :=
[
  ([6, 13, 13, 10, 14, 0], [[3, 6, 16, 14, 16, 9], [15, 7, 6, 4, 9, 10], [15, 7, 15, 4, 9, 10], [15, 16, 6, 4, 9, 10], [15, 16, 15, 4, 9, 10]]),
  ([6, 13, 13, 10, 14, 1], [[3, 6, 16, 14, 16, 10], [15, 7, 6, 4, 9, 11], [15, 7, 15, 4, 9, 11], [15, 16, 6, 4, 9, 11], [15, 16, 15, 4, 9, 11]]),
  ([6, 13, 13, 10, 14, 2], [[3, 6, 16, 14, 16, 10], [15, 7, 6, 4, 9, 12], [15, 7, 15, 4, 9, 12], [15, 16, 6, 4, 9, 12], [15, 16, 15, 4, 9, 12]]),
  ([6, 13, 13, 10, 14, 3], [[3, 6, 16, 14, 16, 11], [15, 7, 6, 4, 9, 13], [15, 7, 15, 4, 9, 13], [15, 16, 6, 4, 9, 13], [15, 16, 15, 4, 9, 13]]),
  ([6, 13, 13, 10, 14, 4], [[3, 6, 16, 14, 16, 11], [15, 7, 6, 4, 9, 14], [15, 7, 15, 4, 9, 14], [15, 16, 6, 4, 9, 14], [15, 16, 15, 4, 9, 14]]),
  ([6, 13, 13, 10, 14, 5], [[3, 6, 16, 14, 16, 12], [15, 7, 6, 4, 9, 15], [15, 7, 15, 4, 9, 15], [15, 16, 6, 4, 9, 15], [15, 16, 15, 4, 9, 15]]),
  ([6, 13, 13, 10, 14, 6], [[3, 6, 16, 14, 16, 12], [15, 7, 6, 4, 9, 16], [15, 7, 15, 4, 9, 16], [15, 16, 6, 4, 9, 16], [15, 16, 15, 4, 9, 16]]),
  ([6, 13, 13, 10, 14, 7], [[3, 6, 16, 14, 16, 13], [15, 7, 6, 4, 9, 17], [15, 7, 15, 4, 9, 17], [15, 16, 6, 4, 9, 17], [15, 16, 15, 4, 9, 17]]),
  ([6, 13, 13, 10, 14, 8], [[3, 6, 16, 14, 16, 13], [15, 7, 6, 4, 9, 18], [15, 7, 15, 4, 9, 18], [15, 16, 6, 4, 9, 18], [15, 16, 15, 4, 9, 18]]),
  ([6, 13, 13, 10, 14, 9], [[3, 6, 16, 14, 16, 14], [15, 7, 6, 4, 9, 9], [15, 7, 15, 4, 9, 9], [15, 16, 6, 4, 9, 9], [15, 16, 15, 4, 9, 9]])
]

def frontierTargets : List (List Nat) := frontierRows.map Prod.fst

def frontierPairs : List (List Nat × List Nat) :=
  frontierRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))

private theorem kernel_coverage_row_0 :
    (fastPrefixPredecessors [6, 13, 13, 10, 14, 0]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 9], [15, 7, 6, 4, 9, 10], [15, 7, 15, 4, 9, 10], [15, 16, 6, 4, 9, 10], [15, 16, 15, 4, 9, 10]])) = true := by
  decide +kernel

#check kernel_coverage_row_0

private theorem kernel_coverage_row_1 :
    (fastPrefixPredecessors [6, 13, 13, 10, 14, 1]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 10], [15, 7, 6, 4, 9, 11], [15, 7, 15, 4, 9, 11], [15, 16, 6, 4, 9, 11], [15, 16, 15, 4, 9, 11]])) = true := by
  decide +kernel

#check kernel_coverage_row_1

private theorem kernel_coverage_row_2 :
    (fastPrefixPredecessors [6, 13, 13, 10, 14, 2]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 10], [15, 7, 6, 4, 9, 12], [15, 7, 15, 4, 9, 12], [15, 16, 6, 4, 9, 12], [15, 16, 15, 4, 9, 12]])) = true := by
  decide +kernel

#check kernel_coverage_row_2

private theorem kernel_coverage_row_3 :
    (fastPrefixPredecessors [6, 13, 13, 10, 14, 3]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 11], [15, 7, 6, 4, 9, 13], [15, 7, 15, 4, 9, 13], [15, 16, 6, 4, 9, 13], [15, 16, 15, 4, 9, 13]])) = true := by
  decide +kernel

#check kernel_coverage_row_3

private theorem kernel_coverage_row_4 :
    (fastPrefixPredecessors [6, 13, 13, 10, 14, 4]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 11], [15, 7, 6, 4, 9, 14], [15, 7, 15, 4, 9, 14], [15, 16, 6, 4, 9, 14], [15, 16, 15, 4, 9, 14]])) = true := by
  decide +kernel

#check kernel_coverage_row_4

private theorem kernel_coverage_row_5 :
    (fastPrefixPredecessors [6, 13, 13, 10, 14, 5]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 12], [15, 7, 6, 4, 9, 15], [15, 7, 15, 4, 9, 15], [15, 16, 6, 4, 9, 15], [15, 16, 15, 4, 9, 15]])) = true := by
  decide +kernel

#check kernel_coverage_row_5

private theorem kernel_coverage_row_6 :
    (fastPrefixPredecessors [6, 13, 13, 10, 14, 6]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 12], [15, 7, 6, 4, 9, 16], [15, 7, 15, 4, 9, 16], [15, 16, 6, 4, 9, 16], [15, 16, 15, 4, 9, 16]])) = true := by
  decide +kernel

#check kernel_coverage_row_6

private theorem kernel_coverage_row_7 :
    (fastPrefixPredecessors [6, 13, 13, 10, 14, 7]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 13], [15, 7, 6, 4, 9, 17], [15, 7, 15, 4, 9, 17], [15, 16, 6, 4, 9, 17], [15, 16, 15, 4, 9, 17]])) = true := by
  decide +kernel

#check kernel_coverage_row_7

private theorem kernel_coverage_row_8 :
    (fastPrefixPredecessors [6, 13, 13, 10, 14, 8]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 13], [15, 7, 6, 4, 9, 18], [15, 7, 15, 4, 9, 18], [15, 16, 6, 4, 9, 18], [15, 16, 15, 4, 9, 18]])) = true := by
  decide +kernel

#check kernel_coverage_row_8

private theorem kernel_coverage_row_9 :
    (fastPrefixPredecessors [6, 13, 13, 10, 14, 9]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 14], [15, 7, 6, 4, 9, 9], [15, 7, 15, 4, 9, 9], [15, 16, 6, 4, 9, 9], [15, 16, 15, 4, 9, 9]])) = true := by
  decide +kernel

#check kernel_coverage_row_9

theorem checked_coverage :
    frontierRows.all (fun row =>
      (fastPrefixPredecessors row.1).all (fun q => decide (q ∈ row.2))) = true := by
  change ((fastPrefixPredecessors [6, 13, 13, 10, 14, 0]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 9], [15, 7, 6, 4, 9, 10], [15, 7, 15, 4, 9, 10], [15, 16, 6, 4, 9, 10], [15, 16, 15, 4, 9, 10]])) && ((fastPrefixPredecessors [6, 13, 13, 10, 14, 1]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 10], [15, 7, 6, 4, 9, 11], [15, 7, 15, 4, 9, 11], [15, 16, 6, 4, 9, 11], [15, 16, 15, 4, 9, 11]])) && ((fastPrefixPredecessors [6, 13, 13, 10, 14, 2]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 10], [15, 7, 6, 4, 9, 12], [15, 7, 15, 4, 9, 12], [15, 16, 6, 4, 9, 12], [15, 16, 15, 4, 9, 12]])) && ((fastPrefixPredecessors [6, 13, 13, 10, 14, 3]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 11], [15, 7, 6, 4, 9, 13], [15, 7, 15, 4, 9, 13], [15, 16, 6, 4, 9, 13], [15, 16, 15, 4, 9, 13]])) && ((fastPrefixPredecessors [6, 13, 13, 10, 14, 4]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 11], [15, 7, 6, 4, 9, 14], [15, 7, 15, 4, 9, 14], [15, 16, 6, 4, 9, 14], [15, 16, 15, 4, 9, 14]])) && ((fastPrefixPredecessors [6, 13, 13, 10, 14, 5]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 12], [15, 7, 6, 4, 9, 15], [15, 7, 15, 4, 9, 15], [15, 16, 6, 4, 9, 15], [15, 16, 15, 4, 9, 15]])) && ((fastPrefixPredecessors [6, 13, 13, 10, 14, 6]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 12], [15, 7, 6, 4, 9, 16], [15, 7, 15, 4, 9, 16], [15, 16, 6, 4, 9, 16], [15, 16, 15, 4, 9, 16]])) && ((fastPrefixPredecessors [6, 13, 13, 10, 14, 7]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 13], [15, 7, 6, 4, 9, 17], [15, 7, 15, 4, 9, 17], [15, 16, 6, 4, 9, 17], [15, 16, 15, 4, 9, 17]])) && ((fastPrefixPredecessors [6, 13, 13, 10, 14, 8]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 13], [15, 7, 6, 4, 9, 18], [15, 7, 15, 4, 9, 18], [15, 16, 6, 4, 9, 18], [15, 16, 15, 4, 9, 18]])) && ((fastPrefixPredecessors [6, 13, 13, 10, 14, 9]).all (fun q => decide (q ∈ [[3, 6, 16, 14, 16, 14], [15, 7, 6, 4, 9, 9], [15, 7, 15, 4, 9, 9], [15, 16, 6, 4, 9, 9], [15, 16, 15, 4, 9, 9]])) && true)))))))))) = true
  rw [kernel_coverage_row_0, kernel_coverage_row_1, kernel_coverage_row_2, kernel_coverage_row_3, kernel_coverage_row_4, kernel_coverage_row_5, kernel_coverage_row_6, kernel_coverage_row_7, kernel_coverage_row_8, kernel_coverage_row_9]
  all_goals decide +kernel

#check checked_coverage

theorem predecessor_supported (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ frontierPairs := by
  change p ∈ frontierRows.map Prod.fst at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hFast : q ∈ fastPrefixPredecessors row.1 :=
    (fastPrefixPredecessors_mem_iff (p := row.1) (s := q)).mpr hq
  have hRow := (List.all_eq_true.mp checked_coverage) row hrow
  have hMember : q ∈ row.2 :=
    of_decide_eq_true ((List.all_eq_true.mp hRow) q hFast)
  change (row.1, q) ∈ frontierRows.flatMap (fun r => r.2.map (fun z => (r.1, z)))
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩

private theorem checked_parent_outer :
    frontierPairs.all (fun pq => decide (pq.2.headD 0 ∈ [3, 15])) = true := by
  decide +kernel

theorem parent_outer_allowed (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 ∈ [3, 15] := by
  have hPair := predecessor_supported p q hp hq
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)

end Direct196Nongrowth.FirstJSixColumnFastPredecessors
