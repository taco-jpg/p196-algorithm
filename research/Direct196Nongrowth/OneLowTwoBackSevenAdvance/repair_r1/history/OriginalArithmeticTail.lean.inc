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
  have hRZero : R i=0 := by
    simpa only [hTNine,hThetaOne] using hRF
  have hPhiMod : phi%10=phi := Nat.mod_eq_of_lt (by omega)
  have hQEqual : Q i=phi := by
    simpa only [hRZero,Nat.zero_add,Nat.zero_mod,hPhiMod] using hQF
  have hQSmall : Q i≤1 := by
    rw [hQEqual]
    exact hPhi
  exact ⟨hUNine,hTNine,hRZero,hQSmall⟩

