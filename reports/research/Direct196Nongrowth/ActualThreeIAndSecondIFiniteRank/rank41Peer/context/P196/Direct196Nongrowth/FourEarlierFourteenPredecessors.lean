import P196.Agent104P620Witness.PrefixInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FourEarlierFourteenPredecessors
open SevenColumn

def fourteenRows : List (List Nat × List (List Nat)) :=
[
  ([6, 13, 13, 10, 14], [[3, 6, 16, 14, 16], [15, 7, 6, 4, 9], [15, 7, 15, 4, 9], [15, 16, 6, 4, 9], [15, 16, 15, 4, 9]]),
  ([6, 13, 13, 10, 18], [[3, 6, 16, 14, 18]]),
  ([6, 13, 13, 15, 8], [[3, 6, 16, 17, 3], [15, 7, 6, 18, 9], [15, 7, 15, 18, 9], [15, 16, 6, 18, 9], [15, 16, 15, 18, 9]]),
  ([6, 13, 18, 0, 9], []),
  ([6, 13, 18, 0, 14], []),
  ([6, 13, 18, 5, 9], []),
  ([6, 18, 3, 11, 4], [[3, 9, 1, 15, 11]]),
  ([6, 18, 3, 11, 9], [[3, 9, 1, 15, 14]]),
  ([6, 18, 3, 11, 8], [[3, 9, 1, 15, 13]]),
  ([6, 18, 3, 15, 18], [[3, 9, 1, 17, 18]]),
  ([6, 18, 8, 1, 4], [[3, 9, 4, 0, 12]]),
  ([6, 18, 8, 1, 9], [[3, 9, 4, 0, 9], [3, 9, 4, 0, 14]]),
  ([1, 3, 10, 13, 10], [[10, 2, 8, 5, 5], [10, 2, 8, 5, 14], [10, 2, 8, 14, 5], [10, 2, 8, 14, 14], [10, 2, 17, 5, 5], [10, 2, 17, 5, 14], [10, 2, 17, 14, 5], [10, 2, 17, 14, 14], [10, 11, 8, 5, 5], [10, 11, 8, 5, 14], [10, 11, 8, 14, 5], [10, 11, 8, 14, 14], [10, 11, 17, 5, 5], [10, 11, 17, 5, 14], [10, 11, 17, 14, 5], [10, 11, 17, 14, 14]]),
  ([1, 3, 10, 13, 11], [[10, 2, 8, 5, 6], [10, 2, 8, 5, 15], [10, 2, 8, 14, 6], [10, 2, 8, 14, 15], [10, 2, 17, 5, 6], [10, 2, 17, 5, 15], [10, 2, 17, 14, 6], [10, 2, 17, 14, 15], [10, 11, 8, 5, 6], [10, 11, 8, 5, 15], [10, 11, 8, 14, 6], [10, 11, 8, 14, 15], [10, 11, 17, 5, 6], [10, 11, 17, 5, 15], [10, 11, 17, 14, 6], [10, 11, 17, 14, 15]])
]

def fourteenTargets : List (List Nat) := fourteenRows.map Prod.fst

def fourteenPairs : List (List Nat × List Nat) :=
  fourteenRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))

theorem checked_rows :
    fourteenRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  decide

theorem predecessor_supported (p q : List Nat)
    (hp : p ∈ fourteenTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ fourteenPairs := by
  change p ∈ fourteenRows.map Prod.fst at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hExact := of_decide_eq_true ((List.all_eq_true.mp checked_rows) row hrow)
  have hMember : q ∈ row.2 := by
    rw [← hExact]
    exact hq
  change (row.1, q) ∈ fourteenRows.flatMap (fun r => r.2.map (fun z => (r.1, z)))
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩

private theorem checked_parent_outer :
    fourteenPairs.all (fun pq => decide (pq.2.headD 0 = 3 ∨ pq.2.headD 0 = 10 ∨ pq.2.headD 0 = 15)) = true := by
  decide

theorem parent_outer_three_ten_or_fifteen (p q : List Nat)
    (hp : p ∈ fourteenTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 3 ∨ q.headD 0 = 10 ∨ q.headD 0 = 15 := by
  have hPair := predecessor_supported p q hp hq
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)

end Direct196Nongrowth.FourEarlierFourteenPredecessors
