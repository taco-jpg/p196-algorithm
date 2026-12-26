theorem selected_eight_three_seven_advance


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
    SevenSelectedProgress e u E L start i selected := by
  have hParent := selected_eight_three_four_nine e u E L start i selected he hu hEL heg heu hi0 hi
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst
    hStart hBetween hSelectedL hExit hPrefix
  refine ⟨hParent,?_⟩
  intro hjBefore hSeven
  let j := i+2
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hSevenAt : u j=7 := hSeven
  have hpBefore : i+1<selected := by omega
  have hAdvance := (hParent.1.2 hpBefore).1
  rcases hAdvance with ⟨_,_,_,_,hjE,_,_,hULJ,hTLJ,hRLJ,hUBJ,hTBJ,hRBJ,_,hEJ,hEMatch,_,_,_⟩
  have hEFour : e j=4+9*carry e (E-j) := by
    have hAtE : e j=(u j-3)+9*carry e (E-j) := hEJ
    simpa only [hSevenAt] using hAtE
  have hjStart : start≤j := by omega
  have hkStart : start≤k := Nat.le_trans hjStart (Nat.le_succ j)
  have hkLe : k≤selected := Nat.succ_le_of_lt hjBefore
  have hNineJ : Q j=9 := hPrefix j hjStart hjBefore
  have hCoverK : Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 := by
    by_cases hEqual : k=selected
    · exact Or.inr (by simpa only [hEqual] using hExit)
    · exact Or.inl (hPrefix k hkStart (by omega))
  have hSevenStep := physical_seven_advance e u E L j he hu hEL heg heu hjE hFirst
    hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hEFour hEMatch hSevenAt hNineJ hCoverK
  have hFull := hSevenStep
  rcases hSevenStep with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hRows,hEK,hEKMatched,hOutU,hOutT,hOutR⟩
  have hRank : selected-k<selected-j := by omega
  refine ⟨hFull,hkLe,hRank,?_⟩
  by_cases hEqual : k=selected
  · have hAt : Q k=10 ∨ Q k=11 ∨ Q k=14 := by simpa only [hEqual] using hExit
    exact Or.inr ⟨hEqual,seven_selected (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRows hAt⟩
  · have hkBefore : k<selected := by omega
    have hAt : Q k=9 := hPrefix k hkStart hkBefore
    have hStrict := seven_strict (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRows hAt
    rcases hStrict with hFive | hSevenK
    · obtain ⟨hT11,hR4,hUBNext,hTBNext,_hRBNext⟩ :=
        seven_five_fields (u k) (T k) (R k) (Q k)
          (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRows hFive hAt
      have hULNext : carry u (k+1)=0 := by
        have hAtU : carry u (k+1)=u k/10 := hOutU
        simpa only [hFive] using hAtU
      have hTLNext : carry T (k+1)=1 := by
        have hAtT : carry T (k+1)=(T k+1)/10 := hOutT
        simpa only [hT11] using hAtT
      have hRLNext : carry R (k+1)=0 := by
        have hAtR : carry R (k+1)=(R k+1)/10 := hOutR
        simpa only [hR4] using hAtR
      have hEOne : e k=1+9*carry e (E-k) := by
        have hAtE : e k=(u k-4)+9*carry e (E-k) := hEK
        simpa only [hFive] using hAtE
      have hNextLe : k+1≤selected := Nat.succ_le_of_lt hkBefore
      have hNextL : k+1<L := Nat.lt_of_le_of_lt hNextLe hSelectedL
      have hNextStart : start≤k+1 := Nat.le_trans hkStart (Nat.le_succ k)
      have hNextCover : Q (k+1)=9 ∨ Q (k+1)=10 ∨ Q (k+1)=11 ∨ Q (k+1)=14 := by
        by_cases hNextEqual : k+1=selected
        · exact Or.inr (by simpa only [hNextEqual] using hExit)
        · exact Or.inl (hPrefix (k+1) hNextStart (by omega))
      have hSmall := one_ten_zero_one_zero_q_small e u E L k he hu hEL heg heu hNextL
        hU0 hT0 hR0 hULNext hUBNext hTLNext hTBNext hRLNext hEOne
      exact False.elim (small_not_cover (Q (k+1)) hSmall hNextCover)
    · obtain ⟨hT14,hR9,hQ9,hUBNext,hTBNext,hRBNext⟩ :=
        seven_seven_fields (u k) (T k) (R k) (Q k)
          (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hRows hSevenK
      have hULNext : carry u (k+1)=0 := by
        have hAtU : carry u (k+1)=u k/10 := hOutU
        simpa only [hSevenK] using hAtU
      have hTLNext : carry T (k+1)=1 := by
        have hAtT : carry T (k+1)=(T k+1)/10 := hOutT
        simpa only [hT14] using hAtT
      have hRLNext : carry R (k+1)=1 := by
        have hAtR : carry R (k+1)=(R k+1)/10 := hOutR
        simpa only [hR9] using hAtR
      have hEThree : e k=3+9*carry e (E-k) := by
        have hAtE : e k=(u k-4)+9*carry e (E-k) := hEK
        simpa only [hSevenK] using hAtE
      exact Or.inl ⟨hkBefore,hSevenK,hT14,hR9,hQ9,hUBNext,hTBNext,hRBNext,
        hULNext,hTLNext,hRLNext,hEThree,hEKMatched⟩


