import P196.Agent104P620Witness.PrefixInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FourEarlierPredecessors
open SevenColumn

def earlierRows : List (List Nat × List (List Nat)) :=
[
  ([9, 3, 12, 2, 3], [[4, 11, 15, 10, 11]]),
  ([9, 8, 6, 12, 12], [[4, 14, 2, 16, 5]]),
  ([9, 8, 6, 12, 17], [[4, 14, 2, 16, 8]])
]

def earlierTargets : List (List Nat) := earlierRows.map Prod.fst

def earlierPairs : List (List Nat × List Nat) :=
  earlierRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))

theorem checked_rows :
    earlierRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  decide

theorem predecessor_supported (p q : List Nat)
    (hp : p ∈ earlierTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ earlierPairs := by
  change p ∈ earlierRows.map Prod.fst at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hExact := of_decide_eq_true ((List.all_eq_true.mp checked_rows) row hrow)
  have hMember : q ∈ row.2 := by
    rw [← hExact]
    exact hq
  change (row.1, q) ∈ earlierRows.flatMap (fun r => r.2.map (fun z => (r.1, z)))
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩

private theorem checked_parent_outer :
    earlierPairs.all (fun pq => decide (pq.2.headD 0 = 4)) = true := by
  decide

theorem parent_outer_four (p q : List Nat)
    (hp : p ∈ earlierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 4 := by
  have hPair := predecessor_supported p q hp hq
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)

end Direct196Nongrowth.FourEarlierPredecessors
