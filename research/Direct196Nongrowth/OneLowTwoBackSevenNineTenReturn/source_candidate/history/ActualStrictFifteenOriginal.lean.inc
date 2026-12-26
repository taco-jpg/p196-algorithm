private theorem actual_strict_one_zero_zero_fifteen
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hNine : MirroredThirdRow u L i=9) :
    let T := nextColumns u L
    let R := nextColumns T L
    u i=15 ∧ T i=12 ∧ R i=4 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hLower := ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen
    u L i hu hi hU0 hUL hUB hTB
  obtain ⟨hEta,hTheta,hPhi,hUBE,hTBE,hRBE,hTF,hRF,hQF⟩ :=
    actual_three_equations u L i hu hi hU0 hT0 hR0
  have hTLow : carry T i=0 := hTL
  have hTBack : carry T (L-i)=1 := hTB
  have hRLow : carry R i=0 := hRL
  have hRBack : carry R (L-i)=0 := hRB
  have hQNine : Q i=9 := hNine
  change carry u (L-i)=(u i+carry u (L-(i+1)))/10 at hUBE
  change carry T (L-i)=(T i+carry T (L-(i+1)))/10 at hTBE
  change carry R (L-i)=(R i+carry R (L-(i+1)))/10 at hRBE
  change T i=(u i+carry u i)%10+(u i+carry u (L-(i+1)))%10 at hTF
  change R i=(T i+carry T i)%10+(T i+carry T (L-(i+1)))%10 at hRF
  change Q i=(R i+carry R i)%10+(R i+carry R (L-(i+1)))%10 at hQF
  rw [hUB] at hUBE
  rw [hTBack] at hTBE
  rw [hRBack] at hRBE
  rw [hUL] at hTF
  rw [hTLow,Nat.add_zero] at hRF
  rw [hQNine,hRLow,Nat.add_zero] at hQF
  obtain ⟨hFifteen,hTwelve,hFour,hEtaOne,hThetaZero,hPhiOne⟩ :=
    strict_one_zero_zero_fifteen (u i) (T i) (R i)
      (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1)))
      hLower (hu.2.2.1 i hi) hEta hTheta hPhi hUBE hTBE hRBE hTF hRF hQF
  have hUNext : carry u (i+1)=1 := by
    change (u i+carry u i)/10=1
    rw [hFifteen,hUL]
  have hTNext : carry T (i+1)=1 := by
    change (T i+carry T i)/10=1
    rw [hTwelve,hTLow]
  have hRNext : carry R (i+1)=0 := by
    change (R i+carry R i)/10=0
    rw [hFour,hRLow]
  exact ⟨hFifteen,hTwelve,hFour,hEtaOne,hThetaZero,hPhiOne,hUNext,hTNext,hRNext⟩

