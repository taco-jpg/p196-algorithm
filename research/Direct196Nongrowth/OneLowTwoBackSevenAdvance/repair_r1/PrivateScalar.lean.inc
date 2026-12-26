private theorem seven_scalar
    (x y z q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 0=(x+eta)/10) (hYB : 1=(y+theta)/10)
    (hZB : 0=(z+phi)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=(z+1)%10+(z+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    SevenNextRows x y z q eta theta phi := by
  have hXRange : x+eta≤9 := by omega
  have hXL : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXR : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  have hYLinear : y=2*x+eta := by rw [hXL,hXR] at hY; omega
  have hYRange : 9≤y ∧ y≤18 := by omega
  by_cases hYNine : y=9
  · have hT1 : theta=1 := by omega
    have hZ0 : z=0 := by simpa only [hYNine,hT1] using hZ
    have hPMod : phi%10=phi := Nat.mod_eq_of_lt (by omega)
    have hQLinear : q=1+phi := by
      simpa only [hZ0,Nat.zero_add,hPMod] using hQ
    have hQSmall : q≤2 := by
      omega
    rcases hCover with h | h | h | h <;> omega
  · have hYTen : 10≤y := by omega
    have hYL : (y+1)%10=y+1-10 := by omega
    have hYR : (y+theta)%10=y+theta-10 := by omega
    have hZLinear : z+20=2*y+1+theta := by rw [hYL,hYR] at hZ; omega
    have hZ9 : z≤9 := by omega
    by_cases hZNine : z=9
    · have hP0 : phi=0 := by omega
      have hQ9 : q=9 := by simpa only [hZNine,hP0] using hQ
      have hY14 : y=14 := by omega
      have hT0 : theta=0 := by omega
      have hX7 : x=7 := by omega
      have hE0 : eta=0 := by omega
      exact Or.inr (Or.inl ⟨hX7,hY14,hZNine,hQ9,hE0,hT0,hP0⟩)
    · have hZ8 : z≤8 := by omega
      have hZL : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      have hZR : (z+phi)%10=z+phi := Nat.mod_eq_of_lt (by omega)
      have hQLinear : q=2*z+1+phi := by rw [hZL,hZR] at hQ; omega
      rcases hCover with h9 | h10 | h11 | h14
      · have hz : z=4 := by omega
        have hp : phi=0 := by omega
        have hy : y=11 := by omega
        have ht : theta=1 := by omega
        have hx : x=5 := by omega
        have he : eta=1 := by omega
        exact Or.inl ⟨hx,hy,hz,h9,he,ht,hp⟩
      · have hz : z=4 := by omega
        have hp : phi=1 := by omega
        have hy : y=11 := by omega
        have ht : theta=1 := by omega
        have hx : x=5 := by omega
        have he : eta=1 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hx,hy,hz,h10,he,ht,hp⟩))
      · have hz : z=5 := by omega
        have hp : phi=0 := by omega
        have hy : y=12 := by omega
        have ht : theta=0 := by omega
        have hx : x=6 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hy,hz,h11,he,ht,hp⟩)))
      · have hz : z=6 := by omega
        have hp : phi=1 := by omega
        have hy : y=12 := by omega
        have ht : theta=1 := by omega
        have hx : x=6 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,hy,hz,h14,he,ht,hp⟩)))

private theorem seven_range (x y z q eta theta phi : Nat)
    (h : SevenNextRows x y z q eta theta phi) : 5≤x ∧ x≤7 := by
  rcases h with h | h | h | h | h <;> omega

private theorem seven_strict (x y z q eta theta phi : Nat)
    (h : SevenNextRows x y z q eta theta phi) (hQ : q=9) : x=5 ∨ x=7 := by
  rcases h with h | h | h | h | h <;> omega

private theorem seven_selected (x y z q eta theta phi : Nat)
    (h : SevenNextRows x y z q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) : SevenExitRows x y z q eta theta phi := by
  rcases h with h | h | h | h | h
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem seven_five_fields (x y z q eta theta phi : Nat)
    (h : SevenNextRows x y z q eta theta phi) (hX : x=5) (hQ : q=9) :
    y=11 ∧ z=4 ∧ eta=1 ∧ theta=1 ∧ phi=0 := by
  rcases h with h | h | h | h | h <;> omega

private theorem seven_seven_fields (x y z q eta theta phi : Nat)
    (h : SevenNextRows x y z q eta theta phi) (hX : x=7) :
    y=14 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0 := by
  rcases h with h | h | h | h | h <;> omega

private theorem three_seven_fields (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi) (hX : x=7) :
    y=14 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=0 := by
  rcases h with h | h | h | h | h | h <;> omega

private theorem seven_offset (x : Nat) (hLower : 5≤x) (hUpper : x≤7) :
    1≤x-4 ∧ x-4≤8 ∧ x=4+(x-4) := by omega

private theorem room_from_first_and_lower
    (u : Nat → Nat) (E L k : Nat) (hu : Admissible L u)
    (hEL : L=E+1) (hk : k≤E) (hkL : k<L)
    (hFirst : u 0=1) (hLower : 5≤u k) : k<E := by
  by_cases hEnd : k=E
  · have hIndex : L-1-k=0 := by omega
    have hReflection := hu.2.2.2.1 k hkL
    rw [hIndex,hFirst] at hReflection
    omega
  · omega

private theorem small_not_cover (q : Nat) (hSmall : q≤1)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) : False := by
  rcases hCover with h | h | h | h <;> omega

