theorem selected_eight_three_four_nine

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
    ThreeFourNineSelectedProgress e u E L start i selected := by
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
  have hpBefore : i+1<selected := by omega
  have hAdvance := (hParent.2 hpBefore).1
  rcases hAdvance with ⟨_,_,_,_,hjE,_,_,_,_,_,_,_,_,hRows,hEJ,hEMatch,hOutU,hOutT,hOutR⟩
  obtain ⟨hT9,hR9,_hQ9,hUBK,hTBK,hRBK⟩ :=
    four_row_fields (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hFour
  have hULK : carry u k=0 := by simpa only [hFour] using hOutU
  have hTLK : carry T k=0 := by simpa only [hT9] using hOutT
  have hRLK : carry R k=1 := by simpa only [hR9] using hOutR
  have hEOne : e j=1+9*carry e (E-j) := by simpa only [hFour] using hEJ
  have hNineStep := physical_one_ten_back_one_one_zero_nine e u E L j he hu hEL heg heu hjE
    hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hEOne hEMatch
  have hQNine : Q k=9 := hNineStep.2.2.2.2.2.1
  have hkLe : k≤selected := Nat.succ_le_of_lt hjBefore
  have hkBefore := nine_is_strict Q k selected hkLe hQNine hExit
  have hRank : selected-k<selected-j := rank_after_one j selected hjBefore
  exact ⟨hNineStep,hkBefore,hRank⟩


