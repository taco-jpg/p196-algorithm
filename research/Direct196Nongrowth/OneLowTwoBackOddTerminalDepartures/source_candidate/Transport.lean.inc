theorem physical_strict_odd_terminal_successor
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hIncoming : OddOneTenIncoming e u E L p) (hNotNine : u p≠9)
    (hStrict : p<selected) (hSelected : selected<E)
    (hPrefix : ∀ j, p≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    OddTerminalSuccessor e u E L p selected := by
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  obtain ⟨hJLe,hJE,hRank⟩ := successor_room p selected E hStrict hSelected
  have hjLe : j≤selected := hJLe
  have hjE : j<E := hJE
  have hjL : j<L := Nat.lt_trans hjE (grown_width_lt E L hEL)
  have hj0 : 0<j := Nat.zero_lt_succ p
  have hStart : p≤j := Nat.le_succ p
  have hPrefixAt : ∀ k, p≤k → k<selected → Q k=9 := hPrefix
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hQP : Q p=9 := hPrefixAt p (Nat.le_refl p) hStrict
  have hCover : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 :=
    same_selected_cover Q p j selected hStart hjLe hPrefixAt hExitAt
  have hIncomingCopy := hIncoming
  obtain ⟨hOldPoint,_hOldLower,_hOldUpper,_hOldBound,_hBackBound,_hInnerBound,
    _hLowBound,_hOldGrowth,_hOldBalance,hOldValue,hOldLow,_hCase4,_hCase5,_hCase6,
    _hCase9⟩ := hIncomingCopy
  obtain ⟨hOldRows,hOutU,hOutT,hOutR⟩ := hOldPoint
  have hRowsAt : OddOneTenRows (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) := hOldRows
  have hOutTAt : carry T (p+1)=T p/10 := hOutT
  have hOutRAt : carry R (p+1)=(R p+1)/10 := hOutR
  have hCurrentLow : carry e j=carry e (E-(j-1)) := by
    simpa only [j,predecessor_successor] using hOldLow
  have hEBackJ := carry_bounded e E he.2.2.1 (E-j) (Nat.sub_le _ _)
  have hStrictRows := strict_departure_rows (u p) (T p) (R p) (Q p)
    (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1)))
    hRowsAt hQP hNotNine
  refine ⟨hIncoming,hStrict,hJLe,hJE,hRank,?_⟩
  rcases hStrictRows with hFour | hFive | hSix
  · obtain ⟨hUP,hTP,hRP,hEtaP,hThetaP,hPhiP⟩ := hFour
    have hPreviousAt : e p=3+9*carry e (E-p) := calc
      e p=(u p-1)+9*carry e (E-p) := hOldValue
      _=3+9*carry e (E-p) := by rw [hUP]
    have hPrevious : e (j-1)=3+9*carry e (E-(j-1)) := by
      simpa only [j,predecessor_successor] using hPreviousAt
    have hULJ : carry u j=0 := calc
      carry u j=(u p+1)/10 := hOutU
      _=0 := by rw [hUP]
    have hTLJ : carry T j=0 := calc
      carry T j=T p/10 := hOutTAt
      _=0 := by rw [hTP]
    have hRLJ : carry R j=1 := calc
      carry R j=(R p+1)/10 := hOutRAt
      _=1 := by rw [hRP]
    have hUBJ : carry u (L-j)=0 := hEtaP
    have hTBJ : carry T (L-j)=1 := hThetaP
    have hRBJ : carry R (L-j)=0 := hPhiP
    have hPoint : OddFourTerminalPoint u L j :=
      OneLowTwoBackThreeAdvance.actual_low_zero_zero_one_back_zero_one_zero
        u L j hu hjL hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hCover
    have hRows : ThreeNextRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hPoint.1
    obtain ⟨hLower,hUpper⟩ := three_range (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows
    obtain ⟨hC1,hC8,hValue⟩ := three_offset (u j) hLower hUpper
    have hMatch := matched_incoming e u E L j 3 (u j-3) he hEL heg heu hj0 hjE
      hPrevious hCurrentLow hValue hC1 hC8
    have hAliases := matched_cases (e j) (carry e (E-j)) (carry e (j+1))
      (u j-3) hEBackJ hMatch.1 hMatch.2
    apply Or.inl
    refine ⟨hUP,hTP,hRP,hQP,hPreviousAt,hOldLow,hULJ,hTLJ,hRLJ,
      hUBJ,hTBJ,hRBJ,hPoint,hMatch.1,hMatch.2,hAliases,?_⟩
    by_cases hEqual : j=selected
    · have hAtExit : Q j=10 ∨ Q j=11 ∨ Q j=14 := by
        simpa only [hEqual] using hExitAt
      exact Or.inr ⟨hEqual,three_selected (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hAtExit⟩
    · have hBefore := strict_of_le_ne j selected hjLe hEqual
      have hQJ := hPrefixAt j hStart hBefore
      exact Or.inl ⟨hBefore,hQJ,three_strict (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hQJ⟩
  · obtain ⟨hUP,hTP,hRP,hEtaP,hThetaP,hPhiP⟩ := hFive
    have hPreviousAt : e p=4+9*carry e (E-p) := calc
      e p=(u p-1)+9*carry e (E-p) := hOldValue
      _=4+9*carry e (E-p) := by rw [hUP]
    have hPrevious : e (j-1)=4+9*carry e (E-(j-1)) := by
      simpa only [j,predecessor_successor] using hPreviousAt
    have hULJ : carry u j=0 := calc
      carry u j=(u p+1)/10 := hOutU
      _=0 := by rw [hUP]
    have hTLJ : carry T j=1 := calc
      carry T j=T p/10 := hOutTAt
      _=1 := by rw [hTP]
    have hRLJ : carry R j=0 := calc
      carry R j=(R p+1)/10 := hOutRAt
      _=0 := by rw [hRP]
    have hUBJ : carry u (L-j)=1 := hEtaP
    have hTBJ : carry T (L-j)=0 := hThetaP
    have hRBJ : carry R (L-j)=0 := hPhiP
    have hPoint := actual_low_zero_one_zero_back_one_zero_zero u L j hu hjL
      hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hCover
    have hRows : OddFiveTerminalRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hPoint.1
    obtain ⟨hLower,hUpper⟩ := five_row_range (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows
    obtain ⟨hC1,hC8,hValue⟩ := four_offset (u j) hLower hUpper
    have hMatch := matched_incoming e u E L j 4 (u j-4) he hEL heg heu hj0 hjE
      hPrevious hCurrentLow hValue hC1 hC8
    have hAliases := matched_cases (e j) (carry e (E-j)) (carry e (j+1))
      (u j-4) hEBackJ hMatch.1 hMatch.2
    apply Or.inr
    apply Or.inl
    refine ⟨hUP,hTP,hRP,hQP,hPreviousAt,hOldLow,hULJ,hTLJ,hRLJ,
      hUBJ,hTBJ,hRBJ,hPoint,hMatch.1,hMatch.2,hAliases,?_⟩
    by_cases hEqual : j=selected
    · have hAtExit : Q j=10 ∨ Q j=11 ∨ Q j=14 := by
        simpa only [hEqual] using hExitAt
      have hEleven := five_row_selected (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hAtExit
      exact Or.inr ⟨hEqual,hEleven,hAtExit⟩
    · have hBefore := strict_of_le_ne j selected hjLe hEqual
      have hQJ := hPrefixAt j hStart hBefore
      have hTen := five_row_strict (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hQJ
      exact Or.inl ⟨hBefore,hQJ,hTen⟩
  · obtain ⟨hUP,hTP,hRP,hEtaP,hThetaP,hPhiP⟩ := hSix
    have hPreviousAt : e p=5+9*carry e (E-p) := calc
      e p=(u p-1)+9*carry e (E-p) := hOldValue
      _=5+9*carry e (E-p) := by rw [hUP]
    have hPrevious : e (j-1)=5+9*carry e (E-(j-1)) := by
      simpa only [j,predecessor_successor] using hPreviousAt
    have hULJ : carry u j=0 := calc
      carry u j=(u p+1)/10 := hOutU
      _=0 := by rw [hUP]
    have hTLJ : carry T j=1 := calc
      carry T j=T p/10 := hOutTAt
      _=1 := by rw [hTP]
    have hRLJ : carry R j=1 := calc
      carry R j=(R p+1)/10 := hOutRAt
      _=1 := by rw [hRP]
    have hUBJ : carry u (L-j)=1 := hEtaP
    have hTBJ : carry T (L-j)=1 := hThetaP
    have hRBJ : carry R (L-j)=0 := hPhiP
    have hGrowth := growth_identity e E j he heg hj0 hjE
    rw [heu j hjL,hPrevious] at hGrowth
    have hOutput := output_bounded e j
    have hUpper := five_previous_upper (u j) (output e j)
      (carry e (E-(j-1))) (carry e (E-j)) hOutput hEBackJ hGrowth
    have hPoint := actual_low_zero_one_one_back_one_one_zero u L j hu hjL
      hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hUpper hCover
    have hPointCopy := hPoint
    obtain ⟨hNewRows,hNewOutU,hNewOutT,hNewOutR⟩ := hPointCopy
    have hRows : OddSixTerminalRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hNewRows
    obtain ⟨hUJ,hTJ,hRJ,hEtaJ,hThetaJ⟩ := six_row_common (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows
    have hAtOutT : carry T (j+1)=(T j+1)/10 := hNewOutT
    have hAtOutR : carry R (j+1)=(R j+1)/10 := hNewOutR
    have hULNext : carry u (j+1)=1 := calc
      carry u (j+1)=u j/10 := hNewOutU
      _=1 := by rw [hUJ]
    have hTLNext : carry T (j+1)=1 := calc
      carry T (j+1)=(T j+1)/10 := hAtOutT
      _=1 := by rw [hTJ]
    have hRLNext : carry R (j+1)=0 := calc
      carry R (j+1)=(R j+1)/10 := hAtOutR
      _=0 := by rw [hRJ]
    have hOldBack := carry_bounded e E he.2.2.1 (E-(j-1)) (Nat.sub_le _ _)
    have hEInner := carry_bounded e E he.2.2.1 (E-(j+1)) (Nat.sub_le _ _)
    have hColumn := column_equation e j
    rw [hCurrentLow] at hColumn
    have hBackEquation := back_equation e E j he hjE
    rw [hUJ] at hGrowth
    obtain ⟨hOldZero,hBackOne,hDigitNine,hENine,hNextZero,hInnerOne⟩ :=
      five_fifteen_mismatch (e j) (carry e (E-(j-1))) (carry e (E-j))
        (carry e (E-(j+1))) (carry e (j+1)) (output e j)
        (he.2.2.1 j hjE) hOldBack hEBackJ hEInner hOutput hGrowth hColumn hBackEquation
    have hOldZeroAt : carry e (E-p)=0 := by
      simpa only [j,predecessor_successor] using hOldZero
    have hEFive : e p=5 := by
      simpa only [hOldZeroAt,Nat.mul_zero,Nat.add_zero] using hPreviousAt
    have hELowZero : carry e j=0 := hOldLow.trans hOldZeroAt
    have hEqual : j=selected := by
      apply Classical.byContradiction
      intro hNotEqual
      have hBefore := strict_of_le_ne j selected hjLe hNotEqual
      let k := j+1
      have hkLe : k≤selected := Nat.succ_le_of_lt hBefore
      have hkE : k<E := Nat.lt_of_le_of_lt hkLe hSelected
      have hkL : k<L := Nat.lt_trans hkE (grown_width_lt E L hEL)
      have hk0 : 0<k := Nat.zero_lt_succ j
      have hPrevNine : e (k-1)=9 := by
        simpa only [k,predecessor_successor] using hENine
      have hPrevBackOne : carry e (E-(k-1))=1 := by
        simpa only [k,predecessor_successor] using hBackOne
      have hNextGrowth := growth_identity e E k he heg hk0 hkE
      rw [heu k hkL,hPrevNine,hPrevBackOne,Nat.mul_one] at hNextGrowth
      have hNextBack := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
      have hSmall := mismatch_nine_upper (u k) (output e k) (carry e (E-k))
        (output_bounded e k) hNextBack hNextGrowth
      have hLarge := ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen
        u L k hu hkL hU0 hULNext hEtaJ hThetaJ
      exact fourteen_not_upper_nine (u k) hLarge hSmall
    have hAtExit : Q j=10 ∨ Q j=11 ∨ Q j=14 := by
      simpa only [hEqual] using hExitAt
    obtain ⟨hQTen,hPhiOne⟩ := six_row_selected (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hAtExit
    exact Or.inr (Or.inr ⟨hUP,hTP,hRP,hQP,hPreviousAt,hOldLow,hULJ,hTLJ,hRLJ,
      hUBJ,hTBJ,hRBJ,hPoint,hEqual,hQTen,hUJ,hTJ,hRJ,hEtaJ,hThetaJ,hPhiOne,
      hULNext,hTLNext,hRLNext,hEFive,hOldZeroAt,hELowZero,hENine,hDigitNine,
      hBackOne,hInnerOne,hNextZero⟩)
