theorem actual_low_one_zero_zero_back_one_one_one
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hkL : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=1) (hUB : carry u (L-k)=1)
    (hTL : carry (nextColumns u L) k=0)
    (hTB : carry (nextColumns u L) (L-k)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) k=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hUpper : u k≤16) : OddFiveReturnPoint u L k := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(k+1))
  let theta := carry T (L-(k+1))
  let phi := carry R (L-(k+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTWidth : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hRWidth : nextWidth T L=L := by
    unfold nextWidth
    exact if_pos (show carry T L=0 from hTNG)
  have hTAdm : Admissible L T := by
    simpa only [hTWidth] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [hRWidth] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 :=
    carry_bounded u L hu.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hTheta : theta≤1 :=
    carry_bounded T L hTAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hPhi : phi≤1 :=
    carry_bounded R L hRAdm.2.2.1 (L-(k+1)) (Nat.sub_le L (k+1))
  have hUBack := back_equation u L k hu hkL
  have hTBack := back_equation T L k hTAdm hkL
  have hRBack := back_equation R L k hRAdm hkL
  have hTBAt : carry T (L-k)=1 := hTB
  have hRBAt : carry R (L-k)=1 := hRB
  rw [hUB] at hUBack
  rw [hTBAt] at hTBack
  rw [hRBAt] at hRBack
  have hind : L-1-k=L-(k+1) := by omega
  have hT := folded_emission_no_overflow u L k hkL hu.2.2.2.1 hU0
  have hR := folded_emission_no_overflow T L k hkL hTAdm.2.2.2.1 hTNG
  have hQ := folded_emission_no_overflow R L k hkL hRAdm.2.2.2.1 hRNG
  rw [hind] at hT hR hQ
  change T k=(u k+carry u k)%10+(u k+eta)%10 at hT
  change R k=(T k+carry T k)%10+(T k+theta)%10 at hR
  change Q k=(R k+carry R k)%10+(R k+phi)%10 at hQ
  have hTLAt : carry T k=0 := hTL
  have hRLAt : carry R k=0 := hRL
  rw [hUL] at hT
  rw [hTLAt,Nat.add_zero] at hR
  rw [hRLAt,Nat.add_zero] at hQ
  have hRows := bounded_low_one_zero_one_scalar
    (u k) (T k) (R k) ((R k+1)%10+(R k+phi)%10) eta theta phi
    hUpper hEta hTheta hPhi hUBack hT hTBack hR hRBack rfl
  obtain ⟨hRNine,_hAuxZero,hThetaOne,hPhiOne,hCases⟩ := hRows
  have hQNine : Q k=9 := calc
    Q k=R k%10+(R k+phi)%10 := hQ
    _=9 := by rw [hRNine,hPhiOne]
  have hRNext : carry R (k+1)=0 := by
    change (R k+carry R k)/10=0
    rw [hRNine,hRLAt]
  have hUNext : carry u (k+1)=1 := by
    change (u k+carry u k)/10=1
    rw [hUL]
    rcases hCases with h | h <;> rw [h.1]
  change R k=9 ∧ Q k=9 ∧ _
  refine ⟨hRNine,hQNine,hThetaOne,hPhiOne,hUNext,hRNext,?_⟩
  rcases hCases with ⟨hX,hTValue,hEtaValue⟩ | ⟨hX,hTValue,hEtaValue⟩
  · have hTNext : carry T (k+1)=0 := by
      change (T k+carry T k)/10=0
      rw [hTValue,hTLAt]
    exact Or.inl ⟨hX,hTValue,hEtaValue,hTNext⟩
  · have hTNext : carry T (k+1)=1 := by
      change (T k+carry T k)/10=1
      rw [hTValue,hTLAt]
    exact Or.inr ⟨hX,hTValue,hEtaValue,hTNext⟩
