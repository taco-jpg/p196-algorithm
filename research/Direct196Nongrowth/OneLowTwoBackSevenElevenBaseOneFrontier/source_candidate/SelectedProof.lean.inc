  have hParent := selected_eight_three_seven_eleven_base_one_stop
    e u E L start i selected he hu hEL heg heu hi0 hi hU0 hT0 hR0
    hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro currentStop hLater hLe hCurrentE hFrame hCases hEqual
  have hCurrent0 : 0<currentStop := later_stop_positive i currentStop hLater
  have hOrigin : i<currentStop := original_before_later_stop i currentStop hLater
  have hCurrentPrefix : ∀ v, currentStop≤v → v<selected →
      MirroredThirdRow u L v=9 := by
    intro v hCurrent hBefore
    exact hPrefix v
      (prefix_start_before_later_stop start i currentStop v hStart hLater hCurrent) hBefore
  have hFrontier := selected_base_one_stop_frontier e u E L i currentStop selected
    he hu hEL heg heu hCurrent0 hCurrentE hU0 hT0 hR0
    hOrigin hLe hSelectedL hFrame hCases hEqual hCurrentPrefix hExit
  exact ⟨hFrontier.1,hFrontier.2 hFirst⟩

