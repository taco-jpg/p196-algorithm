import P196.Agent104P620Witness.PrefixInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FourEarlierFifteenPredecessors
open SevenColumn

def fifteenRows : List (List Nat × List (List Nat)) :=
[
  ([2, 5, 17, 14, 15], [[1, 2, 18, 16, 17]]),
  ([13, 7, 8, 2, 9], [[6, 13, 13, 10, 14]]),
  ([13, 7, 8, 2, 18], [[6, 13, 13, 10, 18]]),
  ([13, 7, 8, 11, 18], [[6, 13, 13, 15, 8]]),
  ([13, 7, 17, 2, 9], [[6, 13, 18, 0, 9], [6, 13, 18, 0, 14]]),
  ([13, 7, 17, 2, 18], []),
  ([13, 7, 17, 11, 18], [[6, 13, 18, 5, 9]]),
  ([13, 16, 8, 2, 9], [[6, 18, 3, 11, 4], [6, 18, 3, 11, 9]]),
  ([13, 16, 8, 2, 18], [[6, 18, 3, 11, 8]]),
  ([13, 16, 8, 11, 18], [[6, 18, 3, 15, 18]]),
  ([13, 16, 17, 2, 9], [[6, 18, 8, 1, 4]]),
  ([13, 16, 17, 2, 18], [[6, 18, 8, 1, 9]]),
  ([13, 16, 17, 11, 18], []),
  ([2, 7, 1, 8, 2], [[1, 3, 10, 13, 10]]),
  ([2, 7, 1, 8, 4], [[1, 3, 10, 13, 11]])
]

def fifteenTargets : List (List Nat) := fifteenRows.map Prod.fst

def fifteenPairs : List (List Nat × List Nat) :=
  fifteenRows.flatMap (fun row => row.2.map (fun q => (row.1, q)))

theorem checked_rows :
    fifteenRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  decide

theorem predecessor_supported (p q : List Nat)
    (hp : p ∈ fifteenTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ fifteenPairs := by
  change p ∈ fifteenRows.map Prod.fst at hp
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hExact := of_decide_eq_true ((List.all_eq_true.mp checked_rows) row hrow)
  have hMember : q ∈ row.2 := by
    rw [← hExact]
    exact hq
  change (row.1, q) ∈ fifteenRows.flatMap (fun r => r.2.map (fun z => (r.1, z)))
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map.mpr ⟨q, hMember, rfl⟩⟩

private theorem checked_parent_outer :
    fifteenPairs.all (fun pq => decide (pq.2.headD 0 = 1 ∨ pq.2.headD 0 = 6)) = true := by
  decide

theorem parent_outer_one_or_six (p q : List Nat)
    (hp : p ∈ fifteenTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 = 1 ∨ q.headD 0 = 6 := by
  have hPair := predecessor_supported p q hp hq
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)

end Direct196Nongrowth.FourEarlierFifteenPredecessors
