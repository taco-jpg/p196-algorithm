theorem selected_eight_three_seven_four_return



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
    SevenFourReturnSelectedProgress e u E L start i selected := by
  have hParent := selected_eight_three_seven_advance e u E L start i selected he hu hEL heg heu hi0 hi
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro hkBefore hSeven
  let k := i+3
  let ell := k+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hjBefore : i+2<selected := Nat.lt_trans (Nat.lt_succ_self (i+2)) hkBefore
  have hStep := hParent.2 hjBefore hSeven
  rcases hStep with ⟨hFull,_hkLe,_hOldRank,hCases⟩
  have hkE : k<E := hFull.2.2.2.2.1
  rcases hCases with
    ⟨_hkStrict,_hU7,_hT14,_hR9,_hQ9,hUBNext,hTBNext,hRBNext,
      hULNext,hTLNext,hRLNext,hEThree,hEMatch⟩ | ⟨hEqual,_hExitRows⟩
  · have hReturn := physical_three_twelve_low_zero_one_one_return e u E L k he hu hEL heg heu
      hkE hFirst hU0 hT0 hR0 hULNext hUBNext hTLNext hTBNext hRLNext hRBNext hEThree hEMatch
    have hQNine : Q ell=9 := hReturn.2.2.2.2.2.2.1
    have hEllLe : ell≤selected := Nat.succ_le_of_lt hkBefore
    have hEllStrict := nine_is_strict Q ell selected hEllLe hQNine hExit
    have hRank := rank_after_one k selected hkBefore
    exact ⟨hReturn,hEllStrict,hRank⟩
  · exact False.elim (equal_k_not_before k selected hEqual hkBefore)


