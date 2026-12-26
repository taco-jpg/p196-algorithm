theorem selected_eight_three_seven_eleven_base_one_frontier






    (e u : Nat → Nat) (E L start i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hMatched : carry e i=carry e (E-(i-1)))
    (hEight : u i=8)
    (hFirst : u 0=1)
    (hStart : start≤i) (hBetween : i≤selected) (hSelectedL : selected<L)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    SevenElevenBaseOneFrontierProgress e u E L start i selected := by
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


