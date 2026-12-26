private theorem upper_eleven_back_one_pair
    (x y eta theta : Nat)
    (hUpper : x≤11) (hEta : eta≤1) (hTheta : theta≤1)
    (hXB : 1=(x+eta)/10) (hYB : 1=(y+theta)/10)
    (hY : y=x%10+(x+eta)%10) :
    x=9 ∧ y=9 ∧ eta=1 ∧ theta=1 := by
  have hXNine : x=9 := by
    by_cases hNine : x=9
    · exact hNine
    · have hTen : 10≤x := by omega
      have hUpper12 : x+eta≤12 := by omega
      have hLeft : x%10=x-10 := by omega
      have hRight : (x+eta)%10=x+eta-10 := by omega
      have hYLe : y≤3 := by
        rw [hLeft,hRight] at hY
        omega
      omega
  have hEtaOne : eta=1 := by omega
  have hYNine : y=9 := by
    rw [hXNine,hEtaOne] at hY
    omega
  have hThetaOne : theta=1 := by omega
  exact ⟨hXNine,hYNine,hEtaOne,hThetaOne⟩

private theorem upper_eleven_small_scalar
    (x y z q eta theta phi : Nat)
    (hUpper : x≤11) (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 1=(x+eta)/10) (hYB : 1=(y+theta)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=(z+0)%10+(z+phi)%10) :
    x=9 ∧ y=9 ∧ z=0 ∧ q≤1 := by
  obtain ⟨hXNine,hYNine,_,hThetaOne⟩ :=
    upper_eleven_back_one_pair x y eta theta hUpper hEta hTheta hXB hYB hY
  have hZZero : z=0 := by
    simpa only [hYNine,hThetaOne] using hZ
  have hPhiMod : phi%10=phi :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hPhi (by decide : (1:Nat)<10))
  have hQEqual : q=phi := by
    simpa only [hZZero,Nat.zero_add,Nat.zero_mod,hPhiMod] using hQ
  have hQSmall : q≤1 := by
    rw [hQEqual]
    exact hPhi
  exact ⟨hXNine,hYNine,hZZero,hQSmall⟩

