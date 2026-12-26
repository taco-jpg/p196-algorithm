  have hParent := selected_eight_three_advance e u E L start i selected he hu hEL heg heu hi0 hi
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro hjBefore hFour
  let j := i+2
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hFourAt : u j=4 := hFour
  have hpBefore : i+1<selected := by omega
  have hAdvance := (hParent.2 hpBefore).1
  rcases hAdvance with ⟨_,_,_,_,hjE,_,_,_,_,_,_,_,_,hRows,hEJ,hEMatch,hOutU,hOutT,hOutR⟩
  obtain ⟨hT9,hR9,_hQ9,hUBK,hTBK,hRBK⟩ :=
    four_row_fields (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hFour
  have hULK : carry u k=0 := by
    have hAtU : carry u k=u j/10 := hOutU
    simpa only [hFourAt] using hAtU
  have hTLK : carry T k=0 := by
    have hAtT : carry T k=T j/10 := hOutT
    simpa only [hT9] using hAtT
  have hRLK : carry R k=1 := by
    have hAtR : carry R k=(R j+1)/10 := hOutR
    simpa only [hR9] using hAtR
  have hEOne : e j=1+9*carry e (E-j) := by
    have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ
    simpa only [hFourAt] using hAtE
  have hNineStep := physical_one_ten_back_one_one_zero_nine e u E L j he hu hEL heg heu hjE
    hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hEOne hEMatch
  have hQNine : Q k=9 := hNineStep.2.2.2.2.2.1
  have hkLe : k≤selected := Nat.succ_le_of_lt hjBefore
  have hkBefore := nine_is_strict Q k selected hkLe hQNine hExit
  have hRank : selected-k<selected-j := rank_after_one j selected hjBefore
  exact ⟨hNineStep,hkBefore,hRank⟩

