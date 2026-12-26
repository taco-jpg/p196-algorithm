theorem selected_base_one_stop_frontier
    (e u : Nat → Nat) (E L origin currentStop selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ v, v<L → nextColumns e E v=u v)
    (hCurrent0 : 0<currentStop) (hCurrentE : currentStop<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hOrigin : origin<currentStop)
    (hLe : currentStop≤selected) (hSelectedRoom : selected<L)
    (hFrame : Frame e u E L currentStop 1)
    (hCases : u currentStop=4 ∨ u currentStop=6 ∨ u currentStop=8)
    (hEqual : currentStop=selected → u currentStop=8)
    (hPrefix : ∀ v, currentStop≤v → v<selected → MirroredThirdRow u L v=9)
    (hExit : MirroredThirdRow u L selected=10 ∨
      MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14) :
    BaseOneStopFrontier e u E L origin currentStop selected := by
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


