import P196.Agent104P620Witness.PrefixInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FifthBoundaryPredecessors
open SevenColumn

def boundaryRows : List (List Nat × List (List Nat)) :=
[
  ([9, 16, 2, 0, 2], [[4, 18, 0, 10, 0]]),
  ([9, 16, 2, 0, 11], [[4, 18, 0, 10, 5]]),
  ([9, 16, 11, 0, 2], [[4, 18, 5, 0, 1]]),
  ([9, 16, 11, 0, 11], [[4, 18, 5, 0, 5]]),
  ([9, 16, 11, 9, 11], [[4, 18, 5, 4, 15], [18, 7, 4, 5, 6], [18, 7, 4, 5, 15], [18, 7, 4, 14, 6], [18, 7, 4, 14, 15], [18, 7, 13, 5, 6], [18, 7, 13, 5, 15], [18, 7, 13, 14, 6], [18, 7, 13, 14, 15], [18, 16, 4, 5, 6], [18, 16, 4, 5, 15], [18, 16, 4, 14, 6], [18, 16, 4, 14, 15], [18, 16, 13, 5, 6], [18, 16, 13, 5, 15], [18, 16, 13, 14, 6], [18, 16, 13, 14, 15]]),
  ([9, 16, 2, 0, 7], [[4, 18, 0, 10, 3]]),
  ([9, 16, 2, 0, 16], [[4, 18, 0, 10, 7]]),
  ([9, 16, 11, 0, 7], [[4, 18, 5, 0, 3]]),
  ([9, 16, 11, 0, 16], [[4, 18, 5, 0, 8]]),
  ([9, 16, 11, 9, 16], [[4, 18, 5, 4, 18]])
]

def boundaryTargets : List (List Nat) := boundaryRows.map Prod.fst

def nineTargets : List (List Nat) :=
[[9, 16, 2, 0, 7], [9, 16, 2, 0, 16], [9, 16, 11, 0, 7], [9, 16, 11, 0, 16], [9, 16, 11, 9, 16]]

def boundaryPairs : List (List Nat × List Nat) :=
  boundaryRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))

theorem checked_rows :
    boundaryRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  decide

theorem predecessor_supported (p q : List Nat)
    (hp : p ∈ boundaryTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ boundaryPairs := by
  change p ∈ boundaryRows.map Prod.fst at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hExact := of_decide_eq_true ((List.all_eq_true.mp checked_rows) row hrow)
  have hMember : q ∈ row.2 := by
    rw [← hExact]
    exact hq
  change (row.1, q) ∈ boundaryRows.flatMap (fun r => r.2.map (fun z => (r.1, z)))
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩

private theorem checked_nine_targets :
    nineTargets.all (fun p => decide (p ∈ boundaryTargets)) = true := by
  decide

private theorem checked_nine_outer :
    boundaryPairs.all (fun pq => decide (pq.1 ∈ nineTargets → pq.2.headD 0 = 4)) = true := by
  decide

theorem nine_parent_outer_four (p q : List Nat)
    (hp : p ∈ nineTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 4 := by
  have hTarget : p ∈ boundaryTargets := of_decide_eq_true
    ((List.all_eq_true.mp checked_nine_targets) p hp)
  have hPair := predecessor_supported p q hTarget hq
  have hOuter := of_decide_eq_true
    ((List.all_eq_true.mp checked_nine_outer) (p, q) hPair)
  exact hOuter hp

end Direct196Nongrowth.FifthBoundaryPredecessors
