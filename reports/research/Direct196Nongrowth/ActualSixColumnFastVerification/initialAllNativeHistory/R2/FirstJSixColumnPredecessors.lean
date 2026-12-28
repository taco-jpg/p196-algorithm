import P196.Agent104P620Witness.PrefixInverse

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.FirstJSixColumnPredecessors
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

private theorem native_row_0 :
    prefixPredecessors [6, 13, 13, 10, 14, 0] = [[3, 6, 16, 14, 16, 9], [15, 7, 6, 4, 9, 10], [15, 7, 15, 4, 9, 10], [15, 16, 6, 4, 9, 10], [15, 16, 15, 4, 9, 10]] := by
  decide

private theorem native_row_1 :
    prefixPredecessors [6, 13, 13, 10, 14, 1] = [[3, 6, 16, 14, 16, 10], [15, 7, 6, 4, 9, 11], [15, 7, 15, 4, 9, 11], [15, 16, 6, 4, 9, 11], [15, 16, 15, 4, 9, 11]] := by
  decide

private theorem native_row_2 :
    prefixPredecessors [6, 13, 13, 10, 14, 2] = [[3, 6, 16, 14, 16, 10], [15, 7, 6, 4, 9, 12], [15, 7, 15, 4, 9, 12], [15, 16, 6, 4, 9, 12], [15, 16, 15, 4, 9, 12]] := by
  decide

private theorem native_row_3 :
    prefixPredecessors [6, 13, 13, 10, 14, 3] = [[3, 6, 16, 14, 16, 11], [15, 7, 6, 4, 9, 13], [15, 7, 15, 4, 9, 13], [15, 16, 6, 4, 9, 13], [15, 16, 15, 4, 9, 13]] := by
  decide

private theorem native_row_4 :
    prefixPredecessors [6, 13, 13, 10, 14, 4] = [[3, 6, 16, 14, 16, 11], [15, 7, 6, 4, 9, 14], [15, 7, 15, 4, 9, 14], [15, 16, 6, 4, 9, 14], [15, 16, 15, 4, 9, 14]] := by
  decide

private theorem native_row_5 :
    prefixPredecessors [6, 13, 13, 10, 14, 5] = [[3, 6, 16, 14, 16, 12], [15, 7, 6, 4, 9, 15], [15, 7, 15, 4, 9, 15], [15, 16, 6, 4, 9, 15], [15, 16, 15, 4, 9, 15]] := by
  decide

private theorem native_row_6 :
    prefixPredecessors [6, 13, 13, 10, 14, 6] = [[3, 6, 16, 14, 16, 12], [15, 7, 6, 4, 9, 16], [15, 7, 15, 4, 9, 16], [15, 16, 6, 4, 9, 16], [15, 16, 15, 4, 9, 16]] := by
  decide

private theorem native_row_7 :
    prefixPredecessors [6, 13, 13, 10, 14, 7] = [[3, 6, 16, 14, 16, 13], [15, 7, 6, 4, 9, 17], [15, 7, 15, 4, 9, 17], [15, 16, 6, 4, 9, 17], [15, 16, 15, 4, 9, 17]] := by
  decide

private theorem native_row_8 :
    prefixPredecessors [6, 13, 13, 10, 14, 8] = [[3, 6, 16, 14, 16, 13], [15, 7, 6, 4, 9, 18], [15, 7, 15, 4, 9, 18], [15, 16, 6, 4, 9, 18], [15, 16, 15, 4, 9, 18]] := by
  decide

private theorem native_row_9 :
    prefixPredecessors [6, 13, 13, 10, 14, 9] = [[3, 6, 16, 14, 16, 14], [15, 7, 6, 4, 9, 9], [15, 7, 15, 4, 9, 9], [15, 16, 6, 4, 9, 9], [15, 16, 15, 4, 9, 9]] := by
  decide

theorem checked_rows :
    frontierRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  change (decide (prefixPredecessors [6, 13, 13, 10, 14, 0] = [[3, 6, 16, 14, 16, 9], [15, 7, 6, 4, 9, 10], [15, 7, 15, 4, 9, 10], [15, 16, 6, 4, 9, 10], [15, 16, 15, 4, 9, 10]]) && (decide (prefixPredecessors [6, 13, 13, 10, 14, 1] = [[3, 6, 16, 14, 16, 10], [15, 7, 6, 4, 9, 11], [15, 7, 15, 4, 9, 11], [15, 16, 6, 4, 9, 11], [15, 16, 15, 4, 9, 11]]) && (decide (prefixPredecessors [6, 13, 13, 10, 14, 2] = [[3, 6, 16, 14, 16, 10], [15, 7, 6, 4, 9, 12], [15, 7, 15, 4, 9, 12], [15, 16, 6, 4, 9, 12], [15, 16, 15, 4, 9, 12]]) && (decide (prefixPredecessors [6, 13, 13, 10, 14, 3] = [[3, 6, 16, 14, 16, 11], [15, 7, 6, 4, 9, 13], [15, 7, 15, 4, 9, 13], [15, 16, 6, 4, 9, 13], [15, 16, 15, 4, 9, 13]]) && (decide (prefixPredecessors [6, 13, 13, 10, 14, 4] = [[3, 6, 16, 14, 16, 11], [15, 7, 6, 4, 9, 14], [15, 7, 15, 4, 9, 14], [15, 16, 6, 4, 9, 14], [15, 16, 15, 4, 9, 14]]) && (decide (prefixPredecessors [6, 13, 13, 10, 14, 5] = [[3, 6, 16, 14, 16, 12], [15, 7, 6, 4, 9, 15], [15, 7, 15, 4, 9, 15], [15, 16, 6, 4, 9, 15], [15, 16, 15, 4, 9, 15]]) && (decide (prefixPredecessors [6, 13, 13, 10, 14, 6] = [[3, 6, 16, 14, 16, 12], [15, 7, 6, 4, 9, 16], [15, 7, 15, 4, 9, 16], [15, 16, 6, 4, 9, 16], [15, 16, 15, 4, 9, 16]]) && (decide (prefixPredecessors [6, 13, 13, 10, 14, 7] = [[3, 6, 16, 14, 16, 13], [15, 7, 6, 4, 9, 17], [15, 7, 15, 4, 9, 17], [15, 16, 6, 4, 9, 17], [15, 16, 15, 4, 9, 17]]) && (decide (prefixPredecessors [6, 13, 13, 10, 14, 8] = [[3, 6, 16, 14, 16, 13], [15, 7, 6, 4, 9, 18], [15, 7, 15, 4, 9, 18], [15, 16, 6, 4, 9, 18], [15, 16, 15, 4, 9, 18]]) && (decide (prefixPredecessors [6, 13, 13, 10, 14, 9] = [[3, 6, 16, 14, 16, 14], [15, 7, 6, 4, 9, 9], [15, 7, 15, 4, 9, 9], [15, 16, 6, 4, 9, 9], [15, 16, 15, 4, 9, 9]]) && true)))))))))) = true
  rw [native_row_0, native_row_1, native_row_2, native_row_3, native_row_4, native_row_5, native_row_6, native_row_7, native_row_8, native_row_9]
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
    frontierPairs.all (fun pq => decide (pq.2.headD 0 ∈ [3, 15])) = true := by
  decide

theorem parent_outer_allowed (p q : List Nat)
    (hp : p ∈ frontierTargets) (hq : q ∈ prefixPredecessors p) :
    q.headD 0 ∈ [3, 15] := by
  have hPair := predecessor_supported p q hp hq
  exact of_decide_eq_true
    ((List.all_eq_true.mp checked_parent_outer) (p, q) hPair)

end Direct196Nongrowth.FirstJSixColumnPredecessors
