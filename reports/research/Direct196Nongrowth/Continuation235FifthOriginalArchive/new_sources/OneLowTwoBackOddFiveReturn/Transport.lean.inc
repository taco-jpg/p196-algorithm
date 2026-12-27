theorem physical_odd_five_terminal_return
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFollowing : OddFiveTerminalFollowing e u E L p selected)
    (hSelectedRoom : selected<E)
    (hPrefix : ∀ j, p≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    OddFiveTerminalProgress e u E L p selected := by
  let j := p+1
  let k := j+1
  let n := k+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hPrefixAt : ∀ q, p≤q → q<selected → Q q=9 := hPrefix
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hCopy := hFollowing
  obtain ⟨_hUP,_hTP,_hRP,_hQP,_hEP,_hOldLow,_hULJ,_hTLJ,_hRLJ,
    _hUBJ,_hTBJ,_hRBJ,hPointJ,hEJ,hELowK,_hAliasesJ,hPosition⟩ := hCopy
  have hPositionAt : (j<selected ∧ Q j=9 ∧ u j=10) ∨
      (j=selected ∧ u j=11 ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14)) := hPosition
  change OddFiveTerminalFollowing e u E L p selected ∧ _
  refine ⟨hFollowing,?_⟩
  rcases hPositionAt with ⟨hJStrict,hQJ,hUJ⟩ | hSelected
  · have hkLe : k≤selected := Nat.succ_le_of_lt hJStrict
    have hkE : k<E := Nat.lt_of_le_of_lt hkLe hSelectedRoom
    have hkL : k<L := Nat.lt_trans hkE (grown_width_lt E L hEL)
    have hk0 : 0<k := Nat.zero_lt_succ j
    have hPointJCopy := hPointJ
    obtain ⟨hRowsJ,hOutUJ,hOutTJ,hOutRJ⟩ := hPointJCopy
    have hRowsJAt : OddFiveTerminalRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hRowsJ
    obtain ⟨hTJ,hRJ,_hQJAgain,hEtaJ,hThetaJ,hPhiJ⟩ :=
      five_ten_row (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRowsJAt hUJ
    have hOutTJAt : carry T (j+1)=(T j+1)/10 := hOutTJ
    have hOutRJAt : carry R (j+1)=R j/10 := hOutRJ
    have hULK : carry u k=1 := calc
      carry u k=u j/10 := hOutUJ
      _=1 := by rw [hUJ]
    have hTLK : carry T k=0 := calc
      carry T k=(T j+1)/10 := hOutTJAt
      _=0 := by rw [hTJ]
    have hRLK : carry R k=0 := calc
      carry R k=R j/10 := hOutRJAt
      _=0 := by rw [hRJ]
    have hUBK : carry u (L-k)=1 := hEtaJ
    have hTBK : carry T (L-k)=1 := hThetaJ
    have hRBK : carry R (L-k)=1 := hPhiJ
    have hPreviousAt : e j=6+9*carry e (E-j) := calc
      e j=(u j-4)+9*carry e (E-j) := hEJ
      _=6+9*carry e (E-j) := by rw [hUJ]
    have hPrevious : e (k-1)=6+9*carry e (E-(k-1)) := by
      simpa only [k,predecessor_successor] using hPreviousAt
    have hCurrentLow : carry e k=carry e (E-(k-1)) := by
      simpa only [k,predecessor_successor] using hELowK
    have hGrowth := growth_identity e E k he heg hk0 hkE
    rw [heu k hkL,hPrevious] at hGrowth
    have hBackBound := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
    have hOutput := output_bounded e k
    have hUpper := six_previous_upper (u k) (output e k)
      (carry e (E-(k-1))) (carry e (E-k)) hOutput hBackBound hGrowth
    have hPointK := actual_low_one_zero_zero_back_one_one_one u L k hu hkL
      hU0 hT0 hR0 hULK hUBK hTLK hTBK hRLK hRBK hUpper
    have hPointKCopy := hPointK
    obtain ⟨hRK,hQK,hThetaK,hPhiK,hULN,hRLN,hCasesK⟩ := hPointKCopy
    have hQKAt : Q k=9 := hQK
    have hKStrict : k<selected := nine_before_selected Q k selected hkLe hQKAt hExitAt
    have hnLe : n≤selected := Nat.succ_le_of_lt hKStrict
    have hnE : n<E := Nat.lt_of_le_of_lt hnLe hSelectedRoom
    have hnL : n<L := Nat.lt_trans hnE (grown_width_lt E L hEL)
    have hn0 : 0<n := Nat.zero_lt_succ k
    have hReturnCase : u k=14 ∧ T k=9 ∧
        carry u (L-(k+1))=0 ∧ carry T (k+1)=0 := by
      rcases hCasesK with hFourteen | hSixteen
      · exact hFourteen
      · have hUKSixteen : u k=16 := hSixteen.1
        have hEtaOne : carry u (L-(k+1))=1 := hSixteen.2.2.1
        have hOldBack := carry_bounded e E he.2.2.1 (E-(k-1)) (Nat.sub_le _ _)
        have hInner := carry_bounded e E he.2.2.1 (E-(k+1)) (Nat.sub_le _ _)
        have hColumn := column_equation e k
        rw [hCurrentLow] at hColumn
        have hEBack := back_equation e E k he hkE
        rw [hUKSixteen] at hGrowth
        obtain ⟨_hOldZero,hBackOne,_hDigitNine,hENine,_hNextZero,_hInnerOne⟩ :=
          six_sixteen_mismatch (e k) (carry e (E-(k-1))) (carry e (E-k))
            (carry e (E-(k+1))) (carry e (k+1)) (output e k)
            (he.2.2.1 k hkE) hOldBack hBackBound hInner hOutput hGrowth hColumn hEBack
        have hPrevNine : e (n-1)=9 := by
          simpa only [n,predecessor_successor] using hENine
        have hPrevBack : carry e (E-(n-1))=1 := by
          simpa only [n,predecessor_successor] using hBackOne
        have hNextGrowth := growth_identity e E n he heg hn0 hnE
        rw [heu n hnL,hPrevNine,hPrevBack,Nat.mul_one] at hNextGrowth
        have hNextBack := carry_bounded e E he.2.2.1 (E-n) (Nat.sub_le _ _)
        have hSmall := mismatch_nine_upper (u n) (output e n) (carry e (E-n))
          (output_bounded e n) hNextBack hNextGrowth
        have hLarge := ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen
          u L n hu hnL hU0 hULN hEtaOne hThetaK
        exact False.elim (fourteen_not_upper_nine (u n) hLarge hSmall)
    obtain ⟨hUK,hTK,hEtaK,hTLN⟩ := hReturnCase
    have hMatch := matched_incoming e u E L k 6 8 he hEL heg heu hk0 hkE
      hPrevious hCurrentLow hUK (by decide) (by decide)
    have hAliases := matched_cases (e k) (carry e (E-k)) (carry e (k+1))
      8 hBackBound hMatch.1 hMatch.2
    have hFramePrevious : e (n-1)=8+9*carry e (E-(n-1)) := by
      simpa only [n,predecessor_successor] using hMatch.1
    have hFrameLow : carry e n=carry e (E-(n-1)) := by
      simpa only [n,predecessor_successor] using hMatch.2
    have hFrame : Frame e u E L n 8 :=
      ⟨hFramePrevious,hFrameLow,hULN,hEtaK,hTLN,hThetaK,hRLN,hPhiK⟩
    have hPN : p<n :=
      Nat.lt_trans (Nat.lt_succ_self p)
        (Nat.lt_trans (Nat.lt_succ_self j) (Nat.lt_succ_self k))
    have hRank := smaller_selected_distance p n selected hPN hnLe
    have hBefore : ∀ q, n≤q → q<selected → Q q=9 := by
      intro q hNQ hQSelected
      exact hPrefixAt q (Nat.le_trans (Nat.le_of_lt hPN) hNQ) hQSelected
    have hFrontier : OddFiveReturnFrontier e u E L n selected :=
      OneLowTwoBackFirstDeparture.first_non_nine_reduced e u E L n selected
        he hu hEL heg heu hn0 hnLe hSelectedRoom hU0 hT0 hR0 hFrame hBefore hExitAt
    apply Or.inr
    exact ⟨hFollowing,hJStrict,hUJ,hTJ,hRJ,hQJ,hPreviousAt,hELowK,
      hULK,hTLK,hRLK,hUBK,hTBK,hRBK,hkLe,hkE,hPointK,hUK,hTK,hRK,hQKAt,
      hEtaK,hThetaK,hPhiK,hMatch.1,hMatch.2,hAliases,hKStrict,hnLe,hnE,hRank,hFrame,hFrontier⟩
  · exact Or.inl hSelected
