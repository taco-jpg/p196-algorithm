private theorem odd_seven_rows (x t r q eta theta phi : Nat)
    (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 0=(x+eta)/10) (hTB : 1=(t+theta)/10)
    (hRB : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=r%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OddSevenNextRows x t r q eta theta phi := by
  have hXEta : x+eta≤9 := by omega
  have hXL : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXR : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  have hTLinear : t=2*x+eta := by rw [hXL,hXR] at hT; omega
  have hTRange : 9≤t ∧ t≤18 := by omega
  have hTTen : 10≤t := by
    by_cases hNine : t=9
    · have hTheta : theta=1 := by omega
      have hRZero : r=0 := by simpa only [hNine,hTheta] using hR
      omega
    · omega
  have hTL : (t+1)%10=t+1-10 := by omega
  have hTR : (t+theta)%10=t+theta-10 := by omega
  have hRLinear : r+20=2*t+1+theta := by rw [hTL,hTR] at hR; omega
  have hRRange : 9≤r ∧ r≤18 := by omega
  by_cases hRNine : r=9
  · have hPhi : phi=1 := by omega
    have hQ9 : q=9 := by simpa only [hRNine,hPhi] using hQ
    have hT14 : t=14 := by omega
    have hTheta : theta=0 := by omega
    have hX7 : x=7 := by omega
    have hEta : eta=0 := by omega
    exact Or.inl ⟨hX7,hT14,hRNine,hQ9,hEta,hTheta,hPhi⟩
  · have hRTen : 10≤r := by omega
    have hRL : r%10=r-10 := by omega
    have hRR : (r+phi)%10=r+phi-10 := by omega
    have hQLinear : q+20=2*r+phi := by rw [hRL,hRR] at hQ; omega
    rcases hCover with hQ9 | hQ10 | hQ11 | hQ14
    · have hR14 : r=14 := by omega
      have hPhi1 : phi=1 := by omega
      have hT16 : t=16 := by omega
      have hTheta1 : theta=1 := by omega
      have hX8 : x=8 := by omega
      have hEta0 : eta=0 := by omega
      exact Or.inr (Or.inl ⟨hX8,hT16,hR14,hQ9,hEta0,hTheta1,hPhi1⟩)
    · have hR15 : r=15 := by omega
      have hPhi0 : phi=0 := by omega
      have hT17 : t=17 := by omega
      have hTheta0 : theta=0 := by omega
      have hX8 : x=8 := by omega
      have hEta1 : eta=1 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hX8,hT17,hR15,hQ10,hEta1,hTheta0,hPhi0⟩))
    · have hR15 : r=15 := by omega
      have hPhi1 : phi=1 := by omega
      have hT17 : t=17 := by omega
      have hTheta0 : theta=0 := by omega
      have hX8 : x=8 := by omega
      have hEta1 : eta=1 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hX8,hT17,hR15,hQ11,hEta1,hTheta0,hPhi1⟩)))
    · have hR17 : r=17 := by omega
      have hPhi0 : phi=0 := by omega
      have hT18 : t=18 := by omega
      have hTheta0 : theta=0 := by omega
      have hX9 : x=9 := by omega
      have hEta0 : eta=0 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hX9,hT18,hR17,hQ14,hEta0,hTheta0,hPhi0⟩)))

private theorem odd_eight_rows (x t r q eta theta phi : Nat)
    (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 1=(x+eta)/10) (hTB : 0=(t+theta)/10)
    (hRB : 1=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=(r+1)%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OddEightNextRows x t r q eta theta phi := by
  have hXRange : 9≤x ∧ x+eta≤19 := by omega
  have hTRange : t+theta≤9 := by omega
  have hRLower : 9≤r := by omega
  have hQNe : q≠0 := by rcases hCover with h | h | h | h <;> omega
  have hTNineFalse : t≠9 := by
    intro hNine
    have hTheta : theta=0 := by omega
    have hRNine : r=9 := by simpa only [hNine,hTheta] using hR
    have hPhi : phi=1 := by omega
    have hQZero : q=0 := by simpa only [hRNine,hPhi] using hQ
    exact hQNe hQZero
  have hXTen : 10≤x := by
    by_cases hNine : x=9
    · have hEta : eta=1 := by omega
      have hTNine : t=9 := by simpa only [hNine,hEta] using hT
      exact False.elim (hTNineFalse hTNine)
    · omega
  have hXL : x%10=x-10 := by omega
  have hXR : (x+eta)%10=x+eta-10 := by omega
  have hTLinear : t+20=2*x+eta := by rw [hXL,hXR] at hT; omega
  have hTUpper : t≤8 := by omega
  have hTL : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
  have hTR : (t+theta)%10=t+theta := Nat.mod_eq_of_lt (by omega)
  have hRLinear : r=2*t+1+theta := by rw [hTL,hTR] at hR; omega
  have hRUpper : r≤18 := by omega
  have hRTen : 10≤r := by
    by_cases hNine : r=9
    · have hPhi : phi=1 := by omega
      have hQZero : q=0 := by simpa only [hNine,hPhi] using hQ
      exact False.elim (hQNe hQZero)
    · omega
  have hRL : (r+1)%10=r+1-10 := by omega
  have hRR : (r+phi)%10=r+phi-10 := by omega
  have hQLinear : q+20=2*r+1+phi := by rw [hRL,hRR] at hQ; omega
  rcases hCover with hQ9 | hQ10 | hQ11 | hQ14
  · have hR14 : r=14 := by omega
    have hPhi0 : phi=0 := by omega
    have hT6 : t=6 := by omega
    have hTheta1 : theta=1 := by omega
    have hX13 : x=13 := by omega
    have hEta0 : eta=0 := by omega
    exact Or.inl ⟨hX13,hT6,hR14,hQ9,hEta0,hTheta1,hPhi0⟩
  · have hR14 : r=14 := by omega
    have hPhi1 : phi=1 := by omega
    have hT6 : t=6 := by omega
    have hTheta1 : theta=1 := by omega
    have hX13 : x=13 := by omega
    have hEta0 : eta=0 := by omega
    exact Or.inr (Or.inl ⟨hX13,hT6,hR14,hQ10,hEta0,hTheta1,hPhi1⟩)
  · have hR15 : r=15 := by omega
    have hPhi0 : phi=0 := by omega
    have hT7 : t=7 := by omega
    have hTheta0 : theta=0 := by omega
    have hX13 : x=13 := by omega
    have hEta1 : eta=1 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hX13,hT7,hR15,hQ11,hEta1,hTheta0,hPhi0⟩))
  · have hR16 : r=16 := by omega
    have hPhi1 : phi=1 := by omega
    have hT7 : t=7 := by omega
    have hTheta1 : theta=1 := by omega
    have hX13 : x=13 := by omega
    have hEta1 : eta=1 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨hX13,hT7,hR16,hQ14,hEta1,hTheta1,hPhi1⟩))
