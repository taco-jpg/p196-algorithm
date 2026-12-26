  have hParent := selected_eight_three_seven_four_return e u E L start i selected he hu hEL heg heu hi0 hi
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro hkBefore hSeven
  have hReturn := hParent.2 hkBefore hSeven
  have hkThree : 3≤i+3 := three_below_offset i
  have hkStart : start≤i+3 := start_three_flat start i hStart
  exact physical_seven_four_nine_ten_links e u E L start (i+3) selected he hu hEL heg heu
    hU0 hT0 hR0 hFirst hkThree hkStart hReturn.1 hReturn.2.1 hSelectedL hExit hPrefix

