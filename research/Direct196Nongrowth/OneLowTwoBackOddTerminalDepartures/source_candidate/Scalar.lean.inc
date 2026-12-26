private theorem five_terminal_scalar
    (x t r q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 1=(x+eta)/10) (hTB : 0=(t+theta)/10)
    (hRB : 0=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=r%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OddFiveTerminalRows x t r q eta theta phi := by
  have hTBound : t+theta≤9 := by omega
  have hRBound : r+phi≤9 := by omega
  have hTNotNine : t≠9 := by
    intro ht
    have hth : theta=0 := by omega
    have hr : r=9 := by simpa only [ht,hth] using hR
    have hp : phi=0 := by omega
    have hq : q=18 := by simpa only [hr,hp] using hQ
    rcases hCover with h | h | h | h <;> omega
  have hT8 : t≤8 := by omega
  have hXRange : 9≤x ∧ x≤19 := by omega
  have hXNotNine : x≠9 := by
    intro hx
    have he : eta=1 := by omega
    have ht : t=9 := by simpa only [hx,he] using hT
    exact hTNotNine ht
  have hXTen : 10≤x := by omega
  have hXM : x%10=x-10 := by omega
  have hXEM : (x+eta)%10=x+eta-10 := by omega
  have hTLin : t+20=2*x+eta := by rw [hXM,hXEM] at hT; omega
  have hTM : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
  have hTTM : (t+theta)%10=t+theta := Nat.mod_eq_of_lt (by omega)
  have hRLin : r=2*t+1+theta := by rw [hTM,hTTM] at hR; omega
  have hRM : r%10=r := Nat.mod_eq_of_lt (by omega)
  have hRPM : (r+phi)%10=r+phi := Nat.mod_eq_of_lt (by omega)
  have hQLin : q=2*r+phi := by rw [hRM,hRPM] at hQ; omega
  clear hT hR hQ hXM hXEM hTM hTTM hRM hRPM hXB hTB hRB
  rcases hCover with h9 | h10 | h11 | h14
  · have hr : r=4 := by omega
    have hp : phi=1 := by omega
    have ht : t=1 := by omega
    have hth : theta=1 := by omega
    have hx : x=10 := by omega
    have he : eta=1 := by omega
    exact Or.inl ⟨hx,ht,hr,h9,he,hth,hp⟩
  · have hr : r=5 := by omega
    have hp : phi=0 := by omega
    have ht : t=2 := by omega
    have hth : theta=0 := by omega
    have hx : x=11 := by omega
    have he : eta=0 := by omega
    exact Or.inr (Or.inl ⟨hx,ht,hr,h10,he,hth,hp⟩)
  · have hr : r=5 := by omega
    have hp : phi=1 := by omega
    have ht : t=2 := by omega
    have hth : theta=0 := by omega
    have hx : x=11 := by omega
    have he : eta=0 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hx,ht,hr,h11,he,hth,hp⟩))
  · have hr : r=7 := by omega
    have hp : phi=0 := by omega
    have ht : t=3 := by omega
    have hth : theta=0 := by omega
    have hx : x=11 := by omega
    have he : eta=1 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨hx,ht,hr,h14,he,hth,hp⟩))

private theorem six_terminal_scalar
    (x t r q eta theta phi : Nat)
    (hUpper : x≤15)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 1=(x+eta)/10) (hTB : 1=(t+theta)/10)
    (hRB : 0=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=(r+1)%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OddSixTerminalRows x t r q eta theta phi := by
  have hTBound : 9≤t ∧ t+theta≤19 := by omega
  have hTNotNine : t≠9 := by
    intro ht
    have hth : theta=1 := by omega
    have hr : r=0 := by simpa only [ht,hth] using hR
    have hpM : phi%10=phi := Nat.mod_eq_of_lt (by omega)
    have hq : q=1+phi := by simpa only [hr,Nat.zero_add,hpM] using hQ
    rcases hCover with h | h | h | h <;> omega
  have hTTen : 10≤t := by omega
  have hXNine : 9≤x := by omega
  have hXNotNine : x≠9 := by
    intro hx
    have he : eta=1 := by omega
    have ht : t=9 := by simpa only [hx,he] using hT
    exact hTNotNine ht
  have hXTen : 10≤x := by omega
  have hXM : x%10=x-10 := by omega
  have hXEM : (x+eta)%10=x+eta-10 := by omega
  have hTLin : t+20=2*x+eta := by rw [hXM,hXEM] at hT; omega
  have hTEleven : t≤11 := by omega
  have hTM : (t+1)%10=t+1-10 := by omega
  have hTTM : (t+theta)%10=t+theta-10 := by omega
  have hRLin : r+19=2*t+theta := by rw [hTM,hTTM] at hR; omega
  have hRFour : r≤4 := by omega
  have hRM : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
  have hRPM : (r+phi)%10=r+phi := Nat.mod_eq_of_lt (by omega)
  have hQLin : q=2*r+1+phi := by rw [hRM,hRPM] at hQ; omega
  clear hT hR hQ hXM hXEM hTM hTTM hRM hRPM hXB hTB hRB
  have hQNine : 9≤q := by rcases hCover with h | h | h | h <;> omega
  have hr : r=4 := by omega
  have ht : t=11 := by omega
  have hth : theta=1 := by omega
  have hx : x=15 := by omega
  have he : eta=1 := by omega
  by_cases hp : phi=0
  · have hq : q=9 := by omega
    exact Or.inl ⟨hx,ht,hr,hq,he,hth,hp⟩
  · have hp1 : phi=1 := by omega
    have hq : q=10 := by omega
    exact Or.inr ⟨hx,ht,hr,hq,he,hth,hp1⟩

