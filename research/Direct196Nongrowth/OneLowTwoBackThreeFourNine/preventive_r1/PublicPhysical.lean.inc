theorem physical_one_ten_back_one_one_zero_nine
    (e u : Nat → Nat) (E L j : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ k, k<L → nextColumns e E k=u k)
    (hj : j<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (j+1)=0) (hUB : carry u (L-(j+1))=1)
    (hTL : carry (nextColumns u L) (j+1)=0)
    (hTB : carry (nextColumns u L) (L-(j+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (j+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(j+1))=0)
    (hECurrent : e j=1+9*carry e (E-j))
    (hEMatched : carry e (j+1)=carry e (E-j)) :
    OneTenOneOneZeroNineProfile e u E L j := by
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hkL : k<L := by omega
  have hWU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hTAdm : Admissible L T := by
    simpa only [hWU] using NormalizationBridge.admissible_next u L hu
  have hkNext := room_from_zero_low_one_back T L k hTAdm hkL hT0 hTL hTB
  have hkE : k<E := by omega
  have hPred : k-1=j := Nat.add_sub_cancel j 1
  have hGrowth := growth_identity e E k he heg (Nat.zero_lt_succ j) hkE
  rw [heu k hkL,hPred,hECurrent] at hGrowth
  have hBeta := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
  have hUpper := one_growth_upper (u k) (output e k)
    (carry e (E-j)) (carry e (E-k)) (output_bounded e k) hBeta hGrowth
  obtain ⟨hUNine,hTNine,hRNine,hQNine,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩ :=
    actual_low_zero_zero_one_back_one_one_zero u L k hu hkL
      hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper
  have hPrevious : e (k-1)=1+9*carry e (E-(k-1)) := by
    rw [hPred]
    exact hECurrent
  have hLow : carry e k=carry e (E-(k-1)) := by
    rw [hPred]
    exact hEMatched
  have hNext : nextColumns e E k=1+8 := (heu k hkL).trans hUNine
  have hNextE := matched_e_step e E k 1 8 he (Nat.zero_lt_succ j) hkE heg
    (by decide) (by decide) hPrevious hLow hNext
  exact ⟨hkE,hUpper,hUNine,hTNine,hRNine,hQNine,hUBNext,hTBNext,hRBNext,
    hULNext,hTLNext,hRLNext,hECurrent,hEMatched,hNextE.1,hNextE.2⟩

