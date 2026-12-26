private theorem selected_odd_four_four_nine_with_first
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
  (let j := i+1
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
  (u (i+1)=4 → OddFourFourNineProgress e u E L i selected) := by

  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hSelectedExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hSelectedL : selected<L := hSelectedRoom
  have hParent := selected_matched_one_four_following e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedL hPrefix hExit
  refine ⟨hParent,?_⟩
  intro hFourJ
  obtain ⟨hECurrent,hLowCurrent,hJE,hRows,hEJ,hEJLow,hOutU,hOutT,hOutR⟩ := hParent.2.1
  have hFourAt : u j=4 := hFourJ
  have hRowsAt : FourNextRows (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hRows
  have hFields : T j=9 ∧ R j=9 ∧ Q j=9 ∧
      carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 := by
    rcases hRowsAt with h | h | h | h | h | h <;> omega
  obtain ⟨hTNineJ,hRNineJ,hQNineJ,hUBK,hTBK,hRBK⟩ := hFields
  have hJLe : j≤selected := by dsimp [j]; omega
  have hJStrict : j<selected := by
    by_cases hEq : j=selected
    · have hAt : Q selected=9 := by simpa only [hEq] using hQNineJ
      rcases hSelectedExit with h | h | h <;> omega
    · omega
  have hKLe : k≤selected := by dsimp [k]; omega
  have hKE : k<E := one_or_successor_back_is_interior u E L k hu hEL
    hU0 hFirst (by omega) (Or.inl hUBK)
  have hKL : k<L := by omega
  have hULK : carry u k=0 := calc
    carry u k=u j/10 := hOutU
    _=0 := by rw [hFourJ]
  have hTLK : carry T k=0 := calc
    carry T k=T j/10 := hOutT
    _=0 := by rw [hTNineJ]
  have hRLK : carry R k=0 := calc
    carry R k=R j/10 := hOutR
    _=0 := by rw [hRNineJ]
  have hEJOne : e j=1+9*carry e (E-j) := by
    rw [hFourJ] at hEJ
    exact hEJ
  have hPred : k-1=j := by dsimp [k]
  have hGrowth := growth_identity e E k he heg (by dsimp [k]; omega) hKE
  rw [heu k hKL,hPred,hEJOne] at hGrowth
  have hDigit : output e k<10 := by
    change (e k+carry e k)%10<10
    exact Nat.mod_lt _ (by decide)
  have hBeta := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
  have hUpper : u k≤11 := by omega
  obtain ⟨hUNine,hTNine,hRNine,hQNine,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩ :=
    actual_low_zero_zero_zero_back_one_one_one u L k hu hKL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hUpper
  have hKStrict : k<selected := by
    by_cases hEq : k=selected
    · have hAt : Q selected=9 := by simpa only [hEq] using hQNine
      rcases hSelectedExit with h | h | h <;> omega
    · omega
  have hRank : selected-k<selected-i := by dsimp [k,j] at *; omega
  have hColumn := column_equation e k
  have hMatched : carry e k=carry e (E-j) := hEJLow
  rw [hMatched] at hColumn
  rw [hUNine] at hGrowth
  have hBalance : e k+carry e (E-k)=8+10*carry e (k+1) := by omega
  have hBack := back_equation e E k he hKE
  have hDelta := carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le _ _)
  have hLowBound := carry_bounded e E he.2.2.1 (k+1) (by omega)
  have hNext : e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k) := by
    have hCases : carry e (k+1)=0 ∨ carry e (k+1)=1 := by omega
    rcases hCases with hZero | hOne <;> constructor <;> omega
  exact ⟨hJStrict,hKStrict,hKE,hRank,hUpper,hUNine,hTNine,hRNine,hQNine,
    hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext,hEJOne,hMatched,hNext.1,hNext.2⟩


