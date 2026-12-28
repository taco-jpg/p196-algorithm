import P196.Agent104P620Witness.PrefixInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FourEarlierFiftyPredecessors
open SevenColumn

def fiftyRows : List (List Nat × List (List Nat)) :=
[
  ([3, 6, 16, 14, 16], [[1, 13, 7, 17, 7]]),
  ([15, 7, 6, 4, 9], [[7, 13, 12, 11, 14]]),
  ([15, 7, 15, 4, 9], [[7, 13, 17, 1, 9], [7, 13, 17, 1, 14]]),
  ([15, 16, 6, 4, 9], [[7, 18, 2, 12, 4], [7, 18, 2, 12, 9]]),
  ([15, 16, 15, 4, 9], [[7, 18, 7, 2, 4]]),
  ([3, 6, 16, 14, 18], [[1, 13, 7, 17, 8]]),
  ([3, 6, 16, 17, 3], [[1, 13, 7, 18, 11]]),
  ([15, 7, 6, 18, 9], [[7, 13, 12, 18, 14]]),
  ([15, 7, 15, 18, 9], [[7, 13, 17, 8, 9], [7, 13, 17, 8, 14]]),
  ([15, 16, 6, 18, 9], []),
  ([15, 16, 15, 18, 9], [[7, 18, 7, 9, 4]]),
  ([3, 9, 1, 15, 11], [[1, 9, 10, 17, 5], [1, 14, 10, 7, 5]]),
  ([3, 9, 1, 15, 14], [[1, 9, 10, 17, 6], [1, 14, 10, 7, 7]]),
  ([3, 9, 1, 15, 13], [[1, 9, 10, 17, 6], [1, 14, 10, 7, 6]]),
  ([3, 9, 1, 17, 18], [[1, 9, 10, 18, 8], [1, 14, 10, 8, 9]]),
  ([3, 9, 4, 0, 12], [[1, 14, 11, 9, 15]]),
  ([3, 9, 4, 0, 9], [[1, 14, 11, 9, 14]]),
  ([3, 9, 4, 0, 14], [[1, 14, 11, 9, 16]]),
  ([10, 2, 8, 5, 5], [[5, 1, 4, 2, 12], [9, 12, 5, 0, 5], [9, 12, 5, 0, 14], [9, 12, 14, 0, 5], [9, 12, 14, 0, 14], [9, 12, 14, 9, 14]]),
  ([10, 2, 8, 5, 14], [[5, 1, 4, 2, 17]]),
  ([10, 2, 8, 14, 5], [[5, 1, 4, 7, 2]]),
  ([10, 2, 8, 14, 14], [[5, 1, 4, 7, 7], [9, 12, 5, 9, 5], [9, 12, 5, 18, 5], [9, 12, 5, 18, 14], [9, 12, 14, 18, 5], [9, 12, 14, 18, 14]]),
  ([10, 2, 17, 5, 5], [[5, 1, 8, 12, 12]]),
  ([10, 2, 17, 5, 14], [[5, 1, 8, 12, 16]]),
  ([10, 2, 17, 14, 5], [[5, 1, 8, 17, 2]]),
  ([10, 2, 17, 14, 14], [[5, 1, 8, 17, 6]]),
  ([10, 11, 8, 5, 5], [[5, 5, 14, 2, 2]]),
  ([10, 11, 8, 5, 14], [[5, 5, 14, 2, 7]]),
  ([10, 11, 8, 14, 5], [[5, 5, 14, 6, 12]]),
  ([10, 11, 8, 14, 14], [[5, 5, 14, 6, 17]]),
  ([10, 11, 17, 5, 5], [[5, 5, 18, 12, 2]]),
  ([10, 11, 17, 5, 14], [[5, 5, 18, 12, 6]]),
  ([10, 11, 17, 14, 5], [[5, 5, 18, 16, 12]]),
  ([10, 11, 17, 14, 14], [[5, 5, 18, 16, 16]]),
  ([10, 2, 8, 5, 6], [[5, 1, 4, 2, 13], [9, 12, 5, 0, 6], [9, 12, 5, 0, 15], [9, 12, 14, 0, 6], [9, 12, 14, 0, 15], [9, 12, 14, 9, 15]]),
  ([10, 2, 8, 5, 15], [[5, 1, 4, 2, 17]]),
  ([10, 2, 8, 14, 6], [[5, 1, 4, 7, 3]]),
  ([10, 2, 8, 14, 15], [[5, 1, 4, 7, 7], [9, 12, 5, 9, 6], [9, 12, 5, 18, 6], [9, 12, 5, 18, 15], [9, 12, 14, 18, 6], [9, 12, 14, 18, 15]]),
  ([10, 2, 17, 5, 6], [[5, 1, 8, 12, 12]]),
  ([10, 2, 17, 5, 15], [[5, 1, 8, 12, 17]]),
  ([10, 2, 17, 14, 6], [[5, 1, 8, 17, 2]]),
  ([10, 2, 17, 14, 15], [[5, 1, 8, 17, 7]]),
  ([10, 11, 8, 5, 6], [[5, 5, 14, 2, 3]]),
  ([10, 11, 8, 5, 15], [[5, 5, 14, 2, 7]]),
  ([10, 11, 8, 14, 6], [[5, 5, 14, 6, 13]]),
  ([10, 11, 8, 14, 15], [[5, 5, 14, 6, 17]]),
  ([10, 11, 17, 5, 6], [[5, 5, 18, 12, 2]]),
  ([10, 11, 17, 5, 15], [[5, 5, 18, 12, 7]]),
  ([10, 11, 17, 14, 6], [[5, 5, 18, 16, 12]]),
  ([10, 11, 17, 14, 15], [[5, 5, 18, 16, 17]])
]

def fiftyTargets : List (List Nat) := fiftyRows.map Prod.fst

def fiftyPairs : List (List Nat × List Nat) :=
  fiftyRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))

theorem checked_rows :
    fiftyRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  decide

theorem predecessor_supported (p q : List Nat)
    (hp : p ∈ fiftyTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ fiftyPairs := by
  change p ∈ fiftyRows.map Prod.fst at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hExact := of_decide_eq_true ((List.all_eq_true.mp checked_rows) row hrow)
  have hMember : q ∈ row.2 := by
    rw [← hExact]
    exact hq
  change (row.1, q) ∈ fiftyRows.flatMap (fun r => r.2.map (fun z => (r.1, z)))
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩

private theorem checked_parent_outer :
    fiftyPairs.all (fun pq => decide (pq.2.headD 0 = 1 ∨ pq.2.headD 0 = 5 ∨ pq.2.headD 0 = 7 ∨ pq.2.headD 0 = 9)) = true := by
  decide

theorem parent_outer_one_five_seven_or_nine (p q : List Nat)
    (hp : p ∈ fiftyTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 1 ∨ q.headD 0 = 5 ∨ q.headD 0 = 7 ∨ q.headD 0 = 9 := by
  have hPair := predecessor_supported p q hp hq
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)

end Direct196Nongrowth.FourEarlierFiftyPredecessors
