theorem actual_low_zero_zero_one_back_one_one_zero
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hULow : carry u i = 0) (hUBack : carry u (L-i) = 1)
    (hTLow : carry (nextColumns u L) i = 0)
    (hTBack : carry (nextColumns u L) (L-i) = 1)
    (hRLow : carry (nextColumns (nextColumns u L) L) i = 1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 0)
    (hUpper : u i ≤ 11) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=0 ∧
    carry u (i+1)=0 ∧ carry T (i+1)=0 ∧ carry R (i+1)=1 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hTNG : carry T L = 0 := hT0
  have hRNG : carry R L = 0 := hR0
  have hTL : carry T i = 0 := hTLow
  have hTB : carry T (L-i) = 1 := hTBack
  have hRL : carry R i = 1 := hRLow
  have hRB : carry R (L-i) = 0 := hRBack
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta ≤ 1 := carry_bounded u L hu.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta : theta ≤ 1 := carry_bounded T L hTAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi : phi ≤ 1 := carry_bounded R L hRAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  have hRBq := back_equation R L i hRAdm hi
  rw [hUBack] at hUB
  rw [hTB] at hTBq
  rw [hRB] at hRBq
  change 1 = (u i+eta)/10 at hUB
  change 1 = (T i+theta)/10 at hTBq
  change 0 = (R i+phi)/10 at hRBq
  have hind : L-1-i = L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T i = (u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i = (T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i = (R i+carry R i)%10+(R i+phi)%10 at hQF
  rw [hULow,Nat.add_zero] at hTF
  rw [hTL] at hRF
  rw [hRL] at hQF
  have hUNine : u i=9 := by
    by_cases hNine : u i=9
    · exact hNine
    · have hTen : 10≤u i := by omega
      have hUpper12 : u i+eta≤12 := by omega
      have hLeft : u i%10=u i-10 := by omega
      have hRight : (u i+eta)%10=u i+eta-10 := by omega
      have hTLe : T i≤3 := by
        rw [hLeft,hRight] at hTF
        omega
      omega
  have hEtaOne : eta=1 := by omega
  have hTNine : T i=9 := by
    rw [hUNine,hEtaOne] at hTF
    omega
  have hThetaOne : theta=1 := by omega
  have hRNine : R i=9 := by
    rw [hTNine,hThetaOne] at hRF
    omega
  have hPhiZero : phi=0 := by omega
  have hQNine : Q i=9 := by
    rw [hRNine,hPhiZero] at hQF
    omega
  have hUNext : carry u (i+1)=0 := by
    change (u i+carry u i)/10=0
    rw [hUNine,hULow]
  have hTNext : carry T (i+1)=0 := by
    change (T i+carry T i)/10=0
    rw [hTNine,hTL]
  have hRNext : carry R (i+1)=1 := by
    change (R i+carry R i)/10=1
    rw [hRNine,hRL]
  exact ⟨hUNine,hTNine,hRNine,hQNine,hEtaOne,hThetaOne,hPhiZero,hUNext,hTNext,hRNext⟩

