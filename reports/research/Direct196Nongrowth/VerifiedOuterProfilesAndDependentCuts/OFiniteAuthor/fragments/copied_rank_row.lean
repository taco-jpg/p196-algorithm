private theorem copied_rank_row
    (oldTree newTree : RankTree) (p : Word) (r : Nat)
    (hRows : CheckedRows oldTree SevenColumn.prefixPredecessors)
    (hLookup : lookup oldTree p = some r)
    (hPreserve : oldTree.All (fun q s => lookup newTree q = some s)) :
    checkRow newTree SevenColumn.fastPrefixPredecessors p r = true := by
  unfold checkRow
  apply List.all_eq_true.mpr
  intro q hq
  have hqOld : q ∈ SevenColumn.prefixPredecessors p :=
    (SevenColumn.fastPrefixPredecessors_mem_iff).mp hq
  obtain ⟨s, hs, hlt⟩ := checkedRows_closed hRows hLookup hqOld
  have hsNew : lookup newTree q = some s := lookup_all hPreserve hs
  unfold checkBelow
  rw [hsNew]
  exact decide_eq_true hlt
