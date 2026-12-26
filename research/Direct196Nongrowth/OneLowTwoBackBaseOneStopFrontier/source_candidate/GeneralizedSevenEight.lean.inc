private theorem selected_odd_seven_eight_with_first
    (e u : Nat → Nat) (E L i selected : Nat)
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
    (hPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<L)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hFirst : u 0=1) :
  ((let j := i+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i<selected ∧ selected<L ∧
      (∀ k, i≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L i ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))) ∧
  (u (i+1)=4 → OddFourFourNineProgress e u E L i selected)) ∧
  (u (i+1)=7 → OddSevenFollowing e u E L i selected) ∧
  (i+1<selected → u (i+1)=8 → OddEightFollowing e u E L i selected) := by
  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hParent := selected_odd_four_four_nine_with_first e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit hFirst
  have hFollowing : FourFollowing e u E L i := hParent.1.2.1
  obtain ⟨_hECurrent,_hCurrentMatched,_hJE,hRows,hEJ,hEMatched,hOutU,hOutT,hOutR⟩ := hFollowing
  have hRowsAt : FourNextRows (u j) (T j) (R j) (Q j)
      (carry u (L-k)) (carry T (L-k)) (carry R (L-k)) := hRows
  have hEJAt : e j=(u j-3)+9*carry e (E-j) := hEJ
  have hMatchedAt : carry e k=carry e (E-j) := hEMatched
  have hOutUAt : carry u k=u j/10 := hOutU
  have hOutTAt : carry T k=T j/10 := hOutT
  have hOutRAt : carry R k=R j/10 := hOutR
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hPrefixAt : ∀ n, i≤n → n<selected → Q n=9 := hPrefix
  have hJLe : j≤selected := Nat.succ_le_of_lt hBefore
  have hIK : i≤k := after_two_ge i
  have hELt : E<L := grown_width_lt E L hEL
  have hPred : k-1=j := predecessor_successor j
  refine ⟨hParent,?_,?_⟩
  · intro hSeven
    have hSevenAt : u j=7 := hSeven
    obtain ⟨hTJ,hRJ,hQJ,hUBK,hTBK,hRBK⟩ := four_seven_fields
      (u j) (T j) (R j) (Q j)
      (carry u (L-k)) (carry T (L-k)) (carry R (L-k)) hRowsAt hSevenAt
    have hJStrict : j<selected := nine_before_selected Q j selected hJLe hQJ hExitAt
    have hKLe : k≤selected := Nat.succ_le_of_lt hJStrict
    have hKE : k<E := one_or_successor_back_is_interior u E L k hu hEL
      hU0 hFirst (by omega) (Or.inr hTBK)
    have hKL : k<L := Nat.lt_trans hKE hELt
    have hK0 : 0<k := Nat.zero_lt_succ j
    have hULK : carry u k=0 := calc
      carry u k=u j/10 := hOutUAt
      _=0 := by rw [hSevenAt]
    have hTLK : carry T k=1 := calc
      carry T k=T j/10 := hOutTAt
      _=1 := by rw [hTJ]
    have hRLK : carry R k=0 := calc
      carry R k=R j/10 := hOutRAt
      _=0 := by rw [hRJ]
    have hCover : Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 :=
      same_selected_cover Q i k selected hIK hKLe hPrefixAt hExitAt
    have hPoint := actual_low_zero_one_zero_back_zero_one_one u L k hu hKL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hCover
    have hPointCopy := hPoint
    obtain ⟨hNextRows,_hUNext,_hTNext,_hRNext⟩ := hPointCopy
    have hBounds := seven_bounds (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows
    have hEJFour : e j=4+9*carry e (E-j) := calc
      e j=(u j-3)+9*carry e (E-j) := hEJAt
      _=4+9*carry e (E-j) := by rw [hSevenAt]
    have hPreviousK : e (k-1)=4+9*carry e (E-(k-1)) := by
      rw [hPred]
      exact hEJFour
    have hLowK : carry e k=carry e (E-(k-1)) := by
      rw [hPred]
      exact hMatchedAt
    have hOffset := seven_offset (u k) hBounds.1 hBounds.2
    have hIncoming := matched_incoming e u E L k 4 (u k-4)
      he hEL heg heu hK0 hKE hPreviousK hLowK hOffset.1 hOffset.2.1 hOffset.2.2
    have hPosition :
        (k<selected ∧ Q k=9 ∧ (u k=7 ∨ u k=8)) ∨
        (k=selected ∧
          ((u k=8 ∧ Q k=10) ∨ (u k=8 ∧ Q k=11) ∨ (u k=9 ∧ Q k=14))) := by
      by_cases hEqual : k=selected
      · have hAt : Q k=10 ∨ Q k=11 ∨ Q k=14 := by
          simpa only [hEqual] using hExitAt
        exact Or.inr ⟨hEqual,seven_exit_values (u k) (T k) (R k) (Q k)
          (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows hAt⟩
      · have hStrict : k<selected := strict_of_le_ne k selected hKLe hEqual
        have hNine : Q k=9 := hPrefixAt k hIK hStrict
        exact Or.inl ⟨hStrict,hNine,seven_strict_values (u k) (T k) (R k) (Q k)
          (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows hNine⟩
    exact ⟨hJStrict,hKLe,hKE,successor_rank i selected hJStrict,
      hSevenAt,hTJ,hRJ,hQJ,hULK,hTLK,hRLK,hUBK,hTBK,hRBK,
      hEJFour,hMatchedAt,hBounds.1,hBounds.2,hPoint,hIncoming.1,hIncoming.2,hPosition⟩
  · intro hBeforeEight hEight
    have hJStrict : j<selected := hBeforeEight
    have hEightAt : u j=8 := hEight
    have hIJ : i≤j := Nat.le_succ i
    have hQJ : Q j=9 := hPrefixAt j hIJ hJStrict
    obtain ⟨hTJ,hRJ,hUBK,hTBK,hRBK⟩ := four_eight_strict_fields
      (u j) (T j) (R j) (Q j)
      (carry u (L-k)) (carry T (L-k)) (carry R (L-k)) hRowsAt hEightAt hQJ
    have hKLe : k≤selected := Nat.succ_le_of_lt hJStrict
    have hKE : k<E := one_or_successor_back_is_interior u E L k hu hEL
      hU0 hFirst (by omega) (Or.inl hUBK)
    have hKL : k<L := Nat.lt_trans hKE hELt
    have hK0 : 0<k := Nat.zero_lt_succ j
    have hULK : carry u k=0 := calc
      carry u k=u j/10 := hOutUAt
      _=0 := by rw [hEightAt]
    have hTLK : carry T k=1 := calc
      carry T k=T j/10 := hOutTAt
      _=1 := by rw [hTJ]
    have hRLK : carry R k=1 := calc
      carry R k=R j/10 := hOutRAt
      _=1 := by rw [hRJ]
    have hCover : Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 :=
      same_selected_cover Q i k selected hIK hKLe hPrefixAt hExitAt
    have hPoint := actual_low_zero_one_one_back_one_zero_one u L k hu hKL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hCover
    have hPointCopy := hPoint
    obtain ⟨hNextRows,_hUNext,_hTNext,_hRNext⟩ := hPointCopy
    have hThirteen : u k=13 := eight_value (u k) (T k) (R k) (Q k)
      (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1))) hNextRows
    have hEJFive : e j=5+9*carry e (E-j) := calc
      e j=(u j-3)+9*carry e (E-j) := hEJAt
      _=5+9*carry e (E-j) := by rw [hEightAt]
    have hPreviousK : e (k-1)=5+9*carry e (E-(k-1)) := by
      rw [hPred]
      exact hEJFive
    have hLowK : carry e k=carry e (E-(k-1)) := by
      rw [hPred]
      exact hMatchedAt
    have hIncoming := matched_incoming e u E L k 5 8
      he hEL heg heu hK0 hKE hPreviousK hLowK hThirteen (by decide) (by decide)
    have hBackBound := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
    have hAliases := eight_aliases (e k) (carry e (E-k)) (carry e (k+1))
      hBackBound hIncoming.1 hIncoming.2
    have hPosition : (k<selected ∧ Q k=9) ∨
        (k=selected ∧ (Q k=10 ∨ Q k=11 ∨ Q k=14)) := by
      by_cases hEqual : k=selected
      · exact Or.inr ⟨hEqual,by simpa only [hEqual] using hExitAt⟩
      · have hStrict : k<selected := strict_of_le_ne k selected hKLe hEqual
        exact Or.inl ⟨hStrict,hPrefixAt k hIK hStrict⟩
    exact ⟨hJStrict,hKLe,hKE,successor_rank i selected hJStrict,
      hEightAt,hTJ,hRJ,hQJ,hULK,hTLK,hRLK,hUBK,hTBK,hRBK,
      hEJFive,hMatchedAt,hThirteen,hPoint,hIncoming.1,hIncoming.2,hAliases,hPosition⟩



