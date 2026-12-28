private theorem rank_zero_row_copy
    (old new : RankTree) (p : Word)
    (hRows : CheckedRows old SevenColumn.prefixPredecessors)
    (hLookup : lookup old p = some 0) :
    checkRow new SevenColumn.fastPrefixPredecessors p 0 = true := by
  unfold checkRow
  apply List.all_eq_true.mpr
  intro q hq
  have hOld : checkRow old SevenColumn.prefixPredecessors p 0 = true :=
    lookup_all hRows hLookup
  have hOriginal : q ∈ SevenColumn.prefixPredecessors p :=
    (SevenColumn.fastPrefixPredecessors_mem_iff).mp hq
  obtain ⟨r, hr, hlt⟩ := checkRow_sound hOld hOriginal
  exact (Nat.not_lt_zero r hlt).elim
