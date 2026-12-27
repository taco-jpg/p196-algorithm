  have hParent := selected_odd_one_ten_terminal_departures e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hEight hNextStrict
  let m := ((i+1)+1)+1
  change ∀ count, OddOneTenStop e u E L m selected count →
    ((m+2*count)+1)<selected → u ((m+2*count)+1)=5 →
    OddFiveTerminalProgress e u E L ((m+2*count)+1) selected
  intro count hStop hStrict hFive
  let p := (m+2*count)+1
  have hSuccessor : OddTerminalSuccessor e u E L p selected :=
    hParent.2 hEight hNextStrict count hStop hStrict
  have hFollowing := following_five_of_successor e u E L p selected hSuccessor hFive
  have hStart : i≤p := stop_after_start i m count (original_start_before_m i)
  have hAtPrefix : ∀ q, p≤q → q<selected →
      nextColumns (nextColumns (nextColumns u L) L) L q=9 := by
    intro q hPQ hQSelected
    exact hPrefix q (Nat.le_trans hStart hPQ) hQSelected
  exact physical_odd_five_terminal_return e u E L p selected
    he hu hEL heg heu hU0 hT0 hR0 hFollowing hSelectedRoom hAtPrefix hExit
