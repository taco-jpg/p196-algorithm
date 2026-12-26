private theorem three_scalar
    (x y z q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 0=(x+eta)/10) (hYB : 1=(y+theta)/10)
    (hZB : 0=(z+phi)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=y%10+(y+theta)%10)
    (hQ : q=(z+1)%10+(z+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    ThreeNextRows x y z q eta theta phi := by
  have hXRange : x+eta≤9 := by omega
  have hXL : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXR : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  have hYLinear : y=2*x+eta := by rw [hXL,hXR] at hY; omega
  have hYRange : 9≤y ∧ y≤18 := by omega
  by_cases hYNine : y=9
  · have hT1 : theta=1 := by omega
    have hZ9 : z=9 := by simpa only [hYNine,hT1] using hZ
    have hP0 : phi=0 := by omega
    have hQ9 : q=9 := by simpa only [hZ9,hP0] using hQ
    have hX4 : x=4 := by omega
    have hE1 : eta=1 := by omega
    exact Or.inl ⟨hX4,hYNine,hZ9,hQ9,hE1,hT1,hP0⟩
  · have hYTen : 10≤y := by omega
    have hYL : y%10=y-10 := by omega
    have hYR : (y+theta)%10=y+theta-10 := by omega
    have hZLinear : z+20=2*y+theta := by rw [hYL,hYR] at hZ; omega
    have hZ9 : z≤9 := by omega
    by_cases hZNine : z=9
    · have hP0 : phi=0 := by omega
      have hQ9 : q=9 := by simpa only [hZNine,hP0] using hQ
      have hY14 : y=14 := by omega
      have hT1 : theta=1 := by omega
      have hX7 : x=7 := by omega
      have hE0 : eta=0 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hX7,hY14,hZNine,hQ9,hE0,hT1,hP0⟩))
    · have hZ8 : z≤8 := by omega
      have hZL : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      have hZR : (z+phi)%10=z+phi := Nat.mod_eq_of_lt (by omega)
      have hQLinear : q=2*z+1+phi := by rw [hZL,hZR] at hQ; omega
      rcases hCover with h9 | h10 | h11 | h14
      · have hz : z=4 := by omega
        have hp : phi=0 := by omega
        have hy : y=12 := by omega
        have ht : theta=0 := by omega
        have hx : x=6 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inl ⟨hx,hy,hz,h9,he,ht,hp⟩)
      · have hz : z=4 := by omega
        have hp : phi=1 := by omega
        have hy : y=12 := by omega
        have ht : theta=0 := by omega
        have hx : x=6 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hy,hz,h10,he,ht,hp⟩)))
      · have hz : z=5 := by omega
        have hp : phi=0 := by omega
        have hy : y=12 := by omega
        have ht : theta=1 := by omega
        have hx : x=6 := by omega
        have he : eta=0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx,hy,hz,h11,he,ht,hp⟩))))
      · have hz : z=6 := by omega
        have hp : phi=1 := by omega
        have hy : y=13 := by omega
        have ht : theta=0 := by omega
        have hx : x=6 := by omega
        have he : eta=1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx,hy,hz,h14,he,ht,hp⟩))))

private theorem three_range (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi) : 4≤x ∧ x≤7 := by
  rcases h with h | h | h | h | h | h <;> omega

private theorem three_strict (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi) (hQ : q=9) :
    ThreeStrictRows x y z eta theta phi := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  · omega
  · omega
  · omega

private theorem three_selected (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) : ThreeExitRows x y z q eta theta phi := by
  rcases h with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem three_six_fields (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi) (hX : x=6) (hQ : q=9) :
    y=12 ∧ z=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 := by
  rcases h with h | h | h | h | h | h <;> omega

private theorem zero_back_small
    (x y z q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 0=(x+eta)/10) (hYB : 0=(y+theta)/10)
    (hZB : 0=(z+phi)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=z%10+(z+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) : x≤1 := by
  have hXL : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXR : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  have hYLinear : y=2*x+eta := by rw [hXL,hXR] at hY; omega
  have hY9 : y≤9 := by omega
  by_cases hYNine : y=9
  · have hT0 : theta=0 := by omega
    have hZ9 : z=9 := by simpa only [hYNine,hT0] using hZ
    have hP0 : phi=0 := by omega
    have hQ18 : q=18 := by simpa only [hZ9,hP0] using hQ
    omega
  · have hY8 : y≤8 := by omega
    have hYL : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    have hYR : (y+theta)%10=y+theta := Nat.mod_eq_of_lt (by omega)
    have hZLinear : z=2*y+1+theta := by rw [hYL,hYR] at hZ; omega
    have hZ9 : z≤9 := by omega
    by_cases hZNine : z=9
    · have hP0 : phi=0 := by omega
      have hQ18 : q=18 := by simpa only [hZNine,hP0] using hQ
      omega
    · omega

private theorem zero_inner_boundary
    (x y z q : Nat) (hSmall : x≤1)
    (hY : y=x%10+x%10)
    (hZ : z=(y+1)%10+y%10)
    (hQ : q=z%10+z%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    x=1 ∧ y=2 ∧ z=5 ∧ q=10 := by
  have hXM : x%10=x := Nat.mod_eq_of_lt (by omega)
  rw [hXM] at hY
  have hY2 : y≤2 := by omega
  have hYM : y%10=y := Nat.mod_eq_of_lt (by omega)
  have hYP : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
  rw [hYM,hYP] at hZ
  have hZ5 : z≤5 := by omega
  have hZM : z%10=z := Nat.mod_eq_of_lt (by omega)
  rw [hZM] at hQ
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem growth_three_lower
    (value digit alpha beta : Nat) (hAlpha : alpha≤1)
    (hGrowth : value+10*alpha=digit+(3+9*alpha)+beta) : 2≤value := by omega

private theorem two_not_one (x : Nat) (hTwo : 2≤x) (hOne : x≤1) : False := by omega

private theorem three_offset (x : Nat) (hLower : 4≤x) (hUpper : x≤7) :
    1≤x-3 ∧ x-3≤8 ∧ x=3+(x-3) := by omega

private theorem equal_selected_not_before (i selected : Nat)
    (hEqual : i=selected) (hBefore : i+1<selected) : False := by omega
