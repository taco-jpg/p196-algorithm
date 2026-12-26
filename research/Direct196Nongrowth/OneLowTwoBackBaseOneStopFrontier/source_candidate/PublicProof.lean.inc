  have hParent := selected_base_one_stop_return e u E L origin currentStop selected
    he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0 hOrigin hLe hSelectedRoom
    hFrame hCases hEqual hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hFirst hFour
  have hBefore : currentStop<selected := by
    by_cases hSame : currentStop=selected
    · have hEight : u currentStop=8 := hEqual hSame
      exact False.elim ((by decide : (4:Nat)≠8) (hFour.symm.trans hEight))
    · omega
  obtain ⟨hPrevious,hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hFrame
  have hAdvanced : BaseOneAdvancedComplete e u E L currentStop selected :=
    selected_odd_seven_eight_with_first e u E L currentStop selected
      he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0
      hUL hUB hTL hTB hRL hRB hPrevious hELow
      hFour hBefore hSelectedRoom hPrefix hExit hFirst
  exact ⟨hAdvanced,existing_advanced_frontier e u E L currentStop selected hAdvanced,
    existing_advanced_endpoint e u E L currentStop selected hAdvanced⟩

