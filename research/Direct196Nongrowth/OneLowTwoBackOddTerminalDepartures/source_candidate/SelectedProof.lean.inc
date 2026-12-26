  have hParent := selected_odd_eight_one_ten_corridor e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit
  refine ⟨hParent,?_⟩
  intro _hEight _hNextStrict
  let m := ((i+1)+1)+1
  change ∀ count, OddOneTenStop e u E L m selected count →
    ((m+2*count)+1)<selected →
    OddTerminalSuccessor e u E L ((m+2*count)+1) selected
  intro count hStop hStrict
  let p := (m+2*count)+1
  obtain ⟨_hFrame,_hStopLe,_hStopRoom,hNotNine,hIncoming,_hRecords,_hAllNine,
    _hPosition⟩ := hStop
  have hAtIncoming : OddOneTenIncoming e u E L p := hIncoming
  have hAtNotNine : u p≠9 := hNotNine
  have hStart : i≤p := stop_after_start i m count (original_start_before_m i)
  have hAtPrefix : ∀ j, p≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9 := by
    intro j hj hBeforeSelected
    exact hPrefix j (Nat.le_trans hStart hj) hBeforeSelected
  exact physical_strict_odd_terminal_successor e u E L p selected
    he hu hEL heg heu hU0 hT0 hR0 hAtIncoming hAtNotNine hStrict hSelectedRoom hAtPrefix hExit
