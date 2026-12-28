import P196.Agent104P620Witness.PrefixInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FourEarlierSixtySevenPredecessors
open SevenColumn

def frontierRows : List (List Nat × List (List Nat)) :=
[
  ([1, 13, 7, 17, 7], []),
  ([7, 13, 12, 11, 14], [[3, 16, 15, 15, 6], [16, 6, 6, 5, 9], [16, 6, 6, 5, 18], [16, 6, 6, 14, 18], [16, 6, 15, 5, 9], [16, 6, 15, 5, 18], [16, 6, 15, 14, 18], [16, 15, 6, 5, 9], [16, 15, 6, 5, 18], [16, 15, 6, 14, 18], [16, 15, 15, 5, 9], [16, 15, 15, 5, 18], [16, 15, 15, 14, 18]]),
  ([7, 13, 17, 1, 9], [[3, 16, 18, 0, 4]]),
  ([7, 13, 17, 1, 14], [[3, 16, 18, 0, 7]]),
  ([7, 18, 2, 12, 4], []),
  ([7, 18, 2, 12, 9], []),
  ([7, 18, 7, 2, 4], []),
  ([1, 13, 7, 17, 8], []),
  ([1, 13, 7, 18, 11], []),
  ([7, 13, 12, 18, 14], [[3, 16, 15, 18, 16]]),
  ([7, 13, 17, 8, 9], [[3, 16, 18, 3, 9], [3, 16, 18, 3, 14]]),
  ([7, 13, 17, 8, 14], [[3, 16, 18, 3, 17]]),
  ([7, 18, 7, 9, 4], []),
  ([1, 9, 10, 17, 5], []),
  ([1, 14, 10, 7, 5], []),
  ([1, 9, 10, 17, 6], []),
  ([1, 14, 10, 7, 7], []),
  ([1, 14, 10, 7, 6], []),
  ([1, 9, 10, 18, 8], []),
  ([1, 14, 10, 8, 9], []),
  ([1, 14, 11, 9, 15], []),
  ([1, 14, 11, 9, 14], []),
  ([1, 14, 11, 9, 16], []),
  ([5, 1, 4, 2, 12], [[2, 10, 11, 10, 15]]),
  ([9, 12, 5, 0, 5], [[4, 16, 2, 0, 2]]),
  ([9, 12, 5, 0, 14], [[4, 16, 2, 0, 7]]),
  ([9, 12, 14, 0, 5], [[4, 16, 6, 10, 2]]),
  ([9, 12, 14, 0, 14], [[4, 16, 6, 10, 6]]),
  ([9, 12, 14, 9, 14], [[4, 16, 6, 9, 17], [4, 16, 6, 14, 16]]),
  ([5, 1, 4, 2, 17], [[2, 10, 11, 10, 18]]),
  ([5, 1, 4, 7, 2], [[2, 10, 11, 13, 0]]),
  ([5, 1, 4, 7, 7], [[2, 10, 11, 13, 3]]),
  ([9, 12, 5, 9, 5], [[4, 16, 2, 4, 12]]),
  ([9, 12, 5, 18, 5], [[4, 16, 2, 9, 2]]),
  ([9, 12, 5, 18, 14], [[4, 16, 2, 9, 7]]),
  ([9, 12, 14, 18, 5], []),
  ([9, 12, 14, 18, 14], []),
  ([5, 1, 8, 12, 12], [[2, 10, 13, 15, 15]]),
  ([5, 1, 8, 12, 16], [[2, 10, 13, 15, 17]]),
  ([5, 1, 8, 17, 2], [[2, 10, 13, 18, 0]]),
  ([5, 1, 8, 17, 6], [[2, 10, 13, 18, 2]]),
  ([5, 5, 14, 2, 2], [[2, 12, 16, 10, 10]]),
  ([5, 5, 14, 2, 7], [[2, 12, 16, 10, 13]]),
  ([5, 5, 14, 6, 12], [[2, 12, 16, 12, 15]]),
  ([5, 5, 14, 6, 17], [[2, 12, 16, 12, 18]]),
  ([5, 5, 18, 12, 2], [[2, 12, 18, 15, 10]]),
  ([5, 5, 18, 12, 6], [[2, 12, 18, 15, 12]]),
  ([5, 5, 18, 16, 12], [[2, 12, 18, 17, 15]]),
  ([5, 5, 18, 16, 16], [[2, 12, 18, 17, 17]]),
  ([5, 1, 4, 2, 13], [[2, 10, 11, 10, 16]]),
  ([9, 12, 5, 0, 6], [[4, 16, 2, 0, 3]]),
  ([9, 12, 5, 0, 15], [[4, 16, 2, 0, 7]]),
  ([9, 12, 14, 0, 6], [[4, 16, 6, 10, 2]]),
  ([9, 12, 14, 0, 15], [[4, 16, 6, 10, 7]]),
  ([9, 12, 14, 9, 15], [[4, 16, 6, 9, 17], [4, 16, 6, 14, 17]]),
  ([5, 1, 4, 7, 3], [[2, 10, 11, 13, 1]]),
  ([9, 12, 5, 9, 6], [[4, 16, 2, 4, 13], [18, 3, 2, 16, 9], [18, 3, 11, 16, 9], [18, 12, 2, 16, 9], [18, 12, 11, 16, 9]]),
  ([9, 12, 5, 18, 6], [[4, 16, 2, 9, 3]]),
  ([9, 12, 5, 18, 15], [[4, 16, 2, 9, 7]]),
  ([9, 12, 14, 18, 6], []),
  ([9, 12, 14, 18, 15], []),
  ([5, 1, 8, 12, 17], [[2, 10, 13, 15, 18]]),
  ([5, 1, 8, 17, 7], [[2, 10, 13, 18, 3]]),
  ([5, 5, 14, 2, 3], [[2, 12, 16, 10, 11]]),
  ([5, 5, 14, 6, 13], [[2, 12, 16, 12, 16]]),
  ([5, 5, 18, 12, 7], [[2, 12, 18, 15, 13]]),
  ([5, 5, 18, 16, 17], [[2, 12, 18, 17, 18]])
]

def frontierTargets : List (List Nat) := frontierRows.map Prod.fst

def frontierPairs : List (List Nat × List Nat) :=
  frontierRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))

theorem checked_rows :
    frontierRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  decide

theorem predecessor_supported (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ frontierPairs := by
  change p ∈ frontierRows.map Prod.fst at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hExact := of_decide_eq_true ((List.all_eq_true.mp checked_rows) row hrow)
  have hMember : q ∈ row.2 := by
    rw [← hExact]
    exact hq
  change (row.1, q) ∈ frontierRows.flatMap (fun r => r.2.map (fun z => (r.1, z)))
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩

private theorem checked_parent_outer :
    frontierPairs.all (fun pq => decide (pq.2.headD 0 ∈ [2, 3, 4, 16, 18])) = true := by
  decide

theorem parent_outer_allowed (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 ∈ [2, 3, 4, 16, 18] := by
  have hPair := predecessor_supported p q hp hq
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)

end Direct196Nongrowth.FourEarlierSixtySevenPredecessors
