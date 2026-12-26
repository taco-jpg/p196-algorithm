theorem actual_low_zero_one_zero_back_one_zero_zero
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u) (hj : j<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u j=0) (hUB : carry u (L-j)=1)
    (hTL : carry (nextColumns u L) j=1)
    (hTB : carry (nextColumns u L) (L-j)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) j=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-j)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14) :
    OddFiveTerminalPoint u L j := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTLow : carry T j=1 := hTL
  have hTBackAt : carry T (L-j)=0 := hTB
  have hRLow : carry R j=0 := hRL
  have hRBackAt : carry R (L-j)=0 := hRB
  have hWU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hWT : nextWidth T L=L := by
    unfold nextWidth
    exact if_pos (show carry T L=0 from hTNG)
  have hTAdm : Admissible L T := by
    simpa only [hWU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [hWT] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hUBack := back_equation u L j hu hj
  have hTBack := back_equation T L j hTAdm hj
  have hRBack := back_equation R L j hRAdm hj
  rw [hUB] at hUBack
  rw [hTBackAt] at hTBack
  rw [hRBackAt] at hRBack
  have hIndex : L-1-j=L-(j+1) := by omega
  have hTF := folded_emission_no_overflow u L j hj hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L j hj hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L j hj hRAdm.2.2.2.1 hRNG
  rw [hIndex,hUL,Nat.add_zero] at hTF
  rw [hIndex,hTLow] at hRF
  rw [hIndex,hRLow,Nat.add_zero] at hQF
  have hCoverAt : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 := hCover
  have hRows := five_terminal_scalar (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))
    hEta hTheta hPhi hUBack hTBack hRBack hTF hRF hQF hCoverAt
  refine ⟨hRows,?_,?_,?_⟩
  · change (u j+carry u j)/10=u j/10
    rw [hUL,Nat.add_zero]
  · change (T j+carry T j)/10=(T j+1)/10
    rw [hTLow]
  · change (R j+carry R j)/10=R j/10
    rw [hRLow,Nat.add_zero]

theorem actual_low_zero_one_one_back_one_one_zero
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u) (hj : j<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u j=0) (hUB : carry u (L-j)=1)
    (hTL : carry (nextColumns u L) j=1)
    (hTB : carry (nextColumns u L) (L-j)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) j=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-j)=0)
    (hUpper : u j≤15)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14) :
    OddSixTerminalPoint u L j := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTLow : carry T j=1 := hTL
  have hTBackAt : carry T (L-j)=1 := hTB
  have hRLow : carry R j=1 := hRL
  have hRBackAt : carry R (L-j)=0 := hRB
  have hWU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hWT : nextWidth T L=L := by
    unfold nextWidth
    exact if_pos (show carry T L=0 from hTNG)
  have hTAdm : Admissible L T := by
    simpa only [hWU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [hWT] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hUBack := back_equation u L j hu hj
  have hTBack := back_equation T L j hTAdm hj
  have hRBack := back_equation R L j hRAdm hj
  rw [hUB] at hUBack
  rw [hTBackAt] at hTBack
  rw [hRBackAt] at hRBack
  have hIndex : L-1-j=L-(j+1) := by omega
  have hTF := folded_emission_no_overflow u L j hj hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L j hj hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L j hj hRAdm.2.2.2.1 hRNG
  rw [hIndex,hUL,Nat.add_zero] at hTF
  rw [hIndex,hTLow] at hRF
  rw [hIndex,hRLow] at hQF
  have hCoverAt : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 := hCover
  have hRows := six_terminal_scalar (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))
    hUpper hEta hTheta hPhi hUBack hTBack hRBack hTF hRF hQF hCoverAt
  refine ⟨hRows,?_,?_,?_⟩
  · change (u j+carry u j)/10=u j/10
    rw [hUL,Nat.add_zero]
  · change (T j+carry T j)/10=(T j+1)/10
    rw [hTLow]
  · change (R j+carry R j)/10=(R j+1)/10
    rw [hRLow]
