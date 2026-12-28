import P196.Agent104P620Witness.PrefixInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors
open SevenColumn

def frontierRows : List (List Nat × List (List Nat)) :=
[
  ([1, 18, 7, 9, 8], []),
  ([1, 18, 8, 11, 14], []),
  ([1, 18, 8, 11, 16], []),
  ([1, 18, 8, 11, 18], [])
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
    frontierPairs.all (fun pq => decide (pq.2.headD 0 ∈ [])) = true := by
  decide

theorem parent_outer_allowed (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 ∈ [] := by
  have hPair := predecessor_supported p q hp hq
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)

end Direct196Nongrowth.FourEarlierSecondIFocusedPredecessors
