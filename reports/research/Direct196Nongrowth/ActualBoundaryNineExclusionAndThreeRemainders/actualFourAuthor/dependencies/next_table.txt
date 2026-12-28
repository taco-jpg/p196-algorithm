import P196.Agent104P620Witness.PrefixInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FourGrowingPredecessors
open SevenColumn

def growingRows : List (List Nat × List (List Nat)) :=
[
  ([18, 7, 4, 5, 6], [[9, 3, 12, 2, 3]]),
  ([18, 7, 4, 5, 15], [[9, 3, 12, 2, 7]]),
  ([18, 7, 4, 14, 6], [[9, 3, 12, 6, 13]]),
  ([18, 7, 4, 14, 15], [[9, 3, 12, 6, 17]]),
  ([18, 7, 13, 5, 6], [[9, 3, 16, 12, 2]]),
  ([18, 7, 13, 5, 15], [[9, 3, 16, 12, 7]]),
  ([18, 7, 13, 14, 6], [[9, 3, 16, 16, 12]]),
  ([18, 7, 13, 14, 15], [[9, 3, 16, 16, 17]]),
  ([18, 16, 4, 5, 6], [[9, 8, 2, 2, 13]]),
  ([18, 16, 4, 5, 15], [[9, 8, 2, 2, 17]]),
  ([18, 16, 4, 14, 6], [[9, 8, 2, 7, 3]]),
  ([18, 16, 4, 14, 15], [[9, 8, 2, 7, 7]]),
  ([18, 16, 13, 5, 6], [[9, 8, 6, 12, 12]]),
  ([18, 16, 13, 5, 15], [[9, 8, 6, 12, 17]]),
  ([18, 16, 13, 14, 6], [[9, 8, 6, 17, 2]]),
  ([18, 16, 13, 14, 15], [[9, 8, 6, 17, 7]])
]

def growingTargets : List (List Nat) := growingRows.map Prod.fst

def growingPairs : List (List Nat × List Nat) :=
  growingRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))

theorem checked_rows :
    growingRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  decide

theorem predecessor_supported (p q : List Nat)
    (hp : p ∈ growingTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ growingPairs := by
  change p ∈ growingRows.map Prod.fst at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hExact := of_decide_eq_true ((List.all_eq_true.mp checked_rows) row hrow)
  have hMember : q ∈ row.2 := by
    rw [← hExact]
    exact hq
  change (row.1, q) ∈ growingRows.flatMap (fun r => r.2.map (fun z => (r.1, z)))
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩

private theorem checked_parent_outer :
    growingPairs.all (fun pq => decide (pq.2.headD 0 = 9)) = true := by
  decide

theorem parent_outer_nine (p q : List Nat)
    (hp : p ∈ growingTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 9 := by
  have hPair := predecessor_supported p q hp hq
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)

end Direct196Nongrowth.FourGrowingPredecessors
