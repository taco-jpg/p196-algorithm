  have hParent := selected_eight_departure e u E L start i selected he hu hEL heg heu hi0 hi
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro hpBefore
  let p := i+1
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  rcases hParent with ⟨_,_,_,_,_,_,_,hCases⟩
  rcases hCases with ⟨hEqual,_⟩ | ⟨_hiBefore,_hpLe,hpE,_hOldRank,hDeparture,_hOldPosition⟩
  · exact False.elim (equal_selected_not_before i selected hEqual hpBefore)
  · rcases hDeparture with ⟨_,_,_,_,hUBP,hTBP,hRBP,hULP,hTLP,hRLP,_,_,_,_,_,_,hEP,hEMatch,_,_⟩
    have hpStart : start≤p := Nat.le_trans hStart (Nat.le_succ i)
    have hjStart : start≤j := Nat.le_trans hpStart (Nat.le_succ p)
    have hjLe : j≤selected := Nat.succ_le_of_lt hpBefore
    have hNineP : Q p=9 := hPrefix p hpStart hpBefore
    have hCoverJ : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 := by
      by_cases hEqual : j=selected
      · exact Or.inr (by simpa only [hEqual] using hExit)
      · exact Or.inl (hPrefix j hjStart (by omega))
    have hAdvance := physical_three_advance e u E L p he hu hEL heg heu hpE
      hU0 hT0 hR0 hULP hUBP hTLP hTBP hRLP hRBP hEP hEMatch hNineP hCoverJ
    have hFull := hAdvance
    rcases hAdvance with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hRows,hEJ,_hEJMatched,hOutU,hOutT,hOutR⟩
    have hRank : selected-j<selected-p := by omega
    refine ⟨hFull,hjLe,hRank,?_⟩
    by_cases hEqual : j=selected
    · have hAt : Q j=10 ∨ Q j=11 ∨ Q j=14 := by simpa only [hEqual] using hExit
      exact Or.inr ⟨hEqual,three_selected (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hAt⟩
    · have hjBefore : j<selected := by omega
      have hAt : Q j=9 := hPrefix j hjStart hjBefore
      have hStrict := three_strict (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hAt
      have hShort : u j=6 → j+1=selected ∧ selected=E ∧
          u (j+1)=1 ∧ T (j+1)=2 ∧ R (j+1)=5 ∧ Q (j+1)=10 := by
        intro hSix
        obtain ⟨hT12,hR4,hUBNext,hTBNext,hRBNext⟩ :=
          three_six_fields (u j) (T j) (R j) (Q j)
            (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hSix hAt
        have hULNext : carry u (j+1)=0 := by
          have hAtU : carry u (j+1)=u j/10 := hOutU
          simpa only [hSix] using hAtU
        have hTLNext : carry T (j+1)=1 := by
          have hAtT : carry T (j+1)=T j/10 := hOutT
          simpa only [hT12] using hAtT
        have hRLNext : carry R (j+1)=0 := by
          have hAtR : carry R (j+1)=(R j+1)/10 := hOutR
          simpa only [hR4] using hAtR
        have hEThree : e j=3+9*carry e (E-j) := by
          have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ
          simpa only [hSix] using hAtE
        have hNextLe : j+1≤selected := Nat.succ_le_of_lt hjBefore
        have hNextStart : start≤j+1 := Nat.le_trans hjStart (Nat.le_succ j)
        have hNextCover : Q (j+1)=9 ∨ Q (j+1)=10 ∨ Q (j+1)=11 ∨ Q (j+1)=14 := by
          by_cases hNextEqual : j+1=selected
          · exact Or.inr (by simpa only [hNextEqual] using hExit)
          · exact Or.inl (hPrefix (j+1) hNextStart (by omega))
        exact six_tail_boundary e u E L j selected he hu hEL heg heu hU0 hT0 hR0
          hEThree hULNext hUBNext hTLNext hTBNext hRLNext hRBNext hNextLe hSelectedL hNextCover
      have hExclude : u 1=7 → u j≠6 := by
        intro hSecond hSix
        have hBoundary := hShort hSix
        have hEnd : j+1=E := hBoundary.1.trans hBoundary.2.1
        exact six_end_excluded_by_second u E L j hu hEL hEnd hSix hSecond
      exact Or.inl ⟨hjBefore,hAt,hStrict,hShort,hExclude⟩
