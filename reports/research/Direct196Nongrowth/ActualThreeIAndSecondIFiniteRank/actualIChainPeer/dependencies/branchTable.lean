import P196.Agent104P620Witness.PrefixInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FourEarlierBranchPredecessors
open SevenColumn

def branchRows : List (List Nat × List (List Nat)) :=
[
  ([4, 11, 15, 10, 11], [[2, 5, 17, 14, 15], [13, 7, 8, 2, 9], [13, 7, 8, 2, 18], [13, 7, 8, 11, 18], [13, 7, 17, 2, 9], [13, 7, 17, 2, 18], [13, 7, 17, 11, 18], [13, 16, 8, 2, 9], [13, 16, 8, 2, 18], [13, 16, 8, 11, 18], [13, 16, 17, 2, 9], [13, 16, 17, 2, 18], [13, 16, 17, 11, 18]]),
  ([4, 14, 2, 16, 5], [[2, 7, 1, 8, 2]]),
  ([4, 14, 2, 16, 8], [[2, 7, 1, 8, 4]])
]

def branchTargets : List (List Nat) := branchRows.map Prod.fst

def branchPairs : List (List Nat × List Nat) :=
  branchRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))

theorem checked_rows :
    branchRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  decide

theorem predecessor_supported (p q : List Nat)
    (hp : p ∈ branchTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ branchPairs := by
  change p ∈ branchRows.map Prod.fst at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hExact := of_decide_eq_true ((List.all_eq_true.mp checked_rows) row hrow)
  have hMember : q ∈ row.2 := by
    rw [← hExact]
    exact hq
  change (row.1, q) ∈ branchRows.flatMap (fun r => r.2.map (fun z => (r.1, z)))
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩

private theorem checked_parent_outer :
    branchPairs.all (fun pq => decide (pq.2.headD 0 = 2 ∨ pq.2.headD 0 = 13)) = true := by
  decide

theorem parent_outer_two_or_thirteen (p q : List Nat)
    (hp : p ∈ branchTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 2 ∨ q.headD 0 = 13 := by
  have hPair := predecessor_supported p q hp hq
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)

end Direct196Nongrowth.FourEarlierBranchPredecessors
