import SeventeenOneU26OneForward27

namespace P196.Research.SeventeenOneU26OneNine27Bounds29
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneForward27
open P196.Research.SeventeenOneNineNineColumn26
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h


private theorem two_zero_high_bounds
    (u t r a b c : Nat)
    (hu : 9 ≤ u) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huHigh : (u + a) / 10 = 1)
    (htHigh : (t + b) / 10 = 0)
    (hrHigh : (r + c) / 10 = 0)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10) :
    10 ≤ u ∧ u ≤ 12 ∧ t ≤ 4 ∧ r ≤ 9 := by
  have huCases : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨
      u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 := by omega
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases huCases with h | h | h | h | h | h | h | h | h | h | h <;>
    rcases haCases with haCase | haCase <;>
    rcases hbCases with hbCase | hbCase <;>
    subst u a b t r <;> omega

private theorem same_a_p_u_port (a p u : Nat)
    (ha : a ≤ 18) (hp : p = a % 10)
    (hu : u = (p + 1) % 10 + 9)
    (hulo : 10 ≤ u) (huhi : u ≤ 12)
    (halower : 9 ≤ a) : a = u ∧ p + 10 = u := by omega

theorem same_nine27_bounds29
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hV : 29 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA27 : A 27 = 9) (hP27 : P 27 = 9)
    (hAl27 : carry A 27 = 0) (hAh27 : carry A (V - 27) = 1)
    (hPl27 : carry P 27 = 1) (hPh27 : carry P (W - 27) = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hU26 : U 26 = 1) (hT26 : T U L 26 = 4)
    (hU27 : U 27 = 9) (hT27 : T U L 27 = 9)
    (hUh28 : carry U (L - 28) = 1)
    (hTh28 : carry (T U L) (L - 28) = 0)
    (hRh28 : carry (R U L) (L - 28) = 0) :
    30 ≤ V ∧ 32 ≤ L ∧ A 28 = U 28 ∧ P 28 + 10 = U 28 ∧
    10 ≤ U 28 ∧ U 28 ≤ 12 ∧ T U L 28 ≤ 4 ∧ R U L 28 ≤ 9 ∧
    carry A (V - 28) = 1 ∧ carry A 29 = 1 ∧
    carry P (W - 28) = 0 ∧ carry P 29 = 0 ∧
    P 29 ≤ U 28 ∧ U 29 ≤ U 28 := by
  have hAh28bit := row_bit A V (V - 28) hA (Nat.sub_le V 28)
  have hAh28 : carry A (V - 28) = 1 := by
    have he : carry A (V - 27) = (A 27 + carry A (V - 28)) / 10 :=
      row_high A V 27 hA (by omega)
    rw [hAh27, hA27] at he
    omega
  have hAl0 : carry A 0 = 0 := rfl
  have hAl1 : carry A 1 = 0 := by rw [row_low A 0, hA0, hAl0]
  have hV30 : 30 ≤ V := by
    by_cases hv : V = 29
    · have hind : V - 28 = 1 := by omega
      rw [hind, hAl1] at hAh28
      contradiction
    · omega
  have hAl28 : carry A 28 = 0 := by rw [row_low A 27, hA27, hAl27]
  have hPl28 : carry P 28 = 1 := by rw [row_low P 27, hP27, hPl27]
  have hPh28bit := row_bit P W (W - 28) hP (Nat.sub_le W 28)
  have hPh28 : carry P (W - 28) = 0 := by
    have he : carry P (W - 27) = (P 27 + carry P (W - 28)) / 10 :=
      row_high P W 27 hP (by omega)
    rw [hPh27, hP27] at he
    omega
  have hP28 : P 28 = A 28 % 10 := by
    have he := row_grow A V 27 hA (by omega) hGrowA
    simpa only [hAP 28 (by omega), hAl28, hA27, hAh28, Nat.add_zero] using he
  have hEmitU28 : U 28 = (P 28 + 1) % 10 + 9 := by
    have he := row_grow P W 27 hP (by omega) hGrowP
    simpa only [hPU 28 (by omega), hPl28, hP27, hPh28] using he
  have hUl27 : carry U 27 = 0 := by
    have hb := row_bit U L 26 hU (by omega)
    rw [row_low U 26, hU26]
    omega
  have hUl28 : carry U 28 = 0 := by rw [row_low U 27, hU27, hUl27]
  have hTl27 : carry (T U L) 27 = 0 := by
    have hb := row_bit (T U L) L 26 hT (by omega)
    rw [row_low (T U L) 26, hT26]
    omega
  have hTl28 : carry (T U L) 28 = 0 := by rw [row_low (T U L) 27, hT27, hTl27]
  have eu : (U 28 + carry U (L - 29)) / 10 = 1 := by
    have he : carry U (L - 28) = (U 28 + carry U (L - 29)) / 10 := row_high U L 28 hU (by omega)
    rw [hUh28] at he
    exact he.symm
  have et : (T U L 28 + carry (T U L) (L - 29)) / 10 = 0 := by
    have he : carry (T U L) (L - 28) = (T U L 28 + carry (T U L) (L - 29)) / 10 := row_high (T U L) L 28 hT (by omega)
    rw [hTh28] at he
    exact he.symm
  have er : (R U L 28 + carry (R U L) (L - 29)) / 10 = 0 := by
    have he : carry (R U L) (L - 28) = (R U L 28 + carry (R U L) (L - 29)) / 10 := row_high (R U L) L 28 hR (by omega)
    rw [hRh28] at he
    exact he.symm
  have emitT : T U L 28 = U 28 % 10 + (U 28 + carry U (L - 29)) % 10 := by
    simpa only [T, hUl28, Nat.add_zero] using row_ng U L 28 hU (by omega) hcU
  have emitR : R U L 28 = T U L 28 % 10 + (T U L 28 + carry (T U L) (L - 29)) % 10 := by
    simpa only [R, hTl28, Nat.add_zero] using row_ng (T U L) L 28 hT (by omega) hcT
  have hU28lower : 9 ≤ U 28 := by rw [hEmitU28]; omega
  obtain ⟨hU28lo, hU28hi, hT28bound, hR28bound⟩ := two_zero_high_bounds
    (U 28) (T U L 28) (R U L 28)
    (carry U (L - 29)) (carry (T U L) (L - 29)) (carry (R U L) (L - 29))
    hU28lower (row_bit U L (L - 29) hU (Nat.sub_le L 29))
    (row_bit (T U L) L (L - 29) hT (Nat.sub_le L 29))
    (row_bit (R U L) L (L - 29) hR (Nat.sub_le L 29)) eu et er emitT emitR
  have hAh29bit := row_bit A V (V - 29) hA (Nat.sub_le V 29)
  have hA28lower : 9 ≤ A 28 := by
    have he : carry A (V - 28) = (A 28 + carry A (V - 29)) / 10 := row_high A V 28 hA (by omega)
    rw [hAh28] at he
    omega
  obtain ⟨hA28U, hP28U⟩ := same_a_p_u_port (A 28) (P 28) (U 28)
    (hA.2.2.1 28 (by omega)) hP28 hEmitU28 hU28lo hU28hi hA28lower
  have hAl29 : carry A 29 = 1 := by
    rw [row_low A 28, hA28U, hAl28]
    omega
  have hPl29 : carry P 29 = 0 := by
    rw [row_low P 28, hPl28]
    omega
  have hP29emit : P 29 = (A 29 + 1) % 10 + (U 28 + carry A (V - 29)) % 10 := by
    have he := row_grow A V 28 hA (by omega) hGrowA
    simpa only [hAP 29 (by omega), hAl29, hA28U] using he
  have hA29rem : (A 29 + 1) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hModA : (U 28 + carry A (V - 29)) % 10 = U 28 + carry A (V - 29) - 10 := by omega
  have hP29bound : P 29 ≤ U 28 := by rw [hModA] at hP29emit; omega
  have hPh29bit := row_bit P W (W - 29) hP (Nat.sub_le W 29)
  have hU29emit : U 29 = P 29 % 10 + (P 28 + carry P (W - 29)) % 10 := by
    have he := row_grow P W 28 hP (by omega) hGrowP
    simpa only [hPU 29 (by omega), hPl29, Nat.add_zero] using he
  have hP29rem : P 29 % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hModP : (P 28 + carry P (W - 29)) % 10 = P 28 + carry P (W - 29) :=
    Nat.mod_eq_of_lt (by omega)
  have hU29bound : U 29 ≤ U 28 := by rw [hModP] at hU29emit; omega
  exact ⟨hV30, by omega, hA28U, hP28U, hU28lo, hU28hi, hT28bound, hR28bound,
    hAh28, hAl29, hPh28, hPl29, hP29bound, hU29bound⟩

theorem same_u26_one_nine27_descending
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    30 ≤ V ∧ 32 ≤ L ∧ A 28 = U 28 ∧ P 28 + 10 = U 28 ∧
    10 ≤ U 28 ∧ U 28 ≤ 12 ∧ T U L 28 ≤ 4 ∧ R U L 28 ≤ 9 ∧
    carry A (V - 28) = 1 ∧ carry A 29 = 1 ∧
    carry P (W - 28) = 0 ∧ carry P 29 = 0 ∧
    P 29 ≤ U 28 ∧ U 29 ≤ U 28 := by
  have hRows27 := same_u26_one_forward27
    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26
  obtain ⟨hV29, _, _, _, _, _, hAl27, _, hAh27, _, _, hPl27, _, hPh27, _, _, _⟩ :=
    same_u26_one_ancestor27 A P U V W L hA hP hV hWV hLW hGrowA hGrowP hAP hPU
      hA0 hA24 hAl25 hP25 hPl25 hU26
  have hSelected : A 27 = 9 ∧ P 27 = 9 ∧ T U L 27 = 9 ∧
      carry U (L - 28) = 1 ∧ carry (T U L) (L - 28) = 0 ∧ carry (R U L) (L - 28) = 0 := by
    rcases hRows27.2.2 with h | h | h | h | h | h
    · obtain ⟨ha, hp, _, ht, _, _, huBack, htBack, hrBack⟩ := h
      exact ⟨ha, hp, ht, huBack, htBack, hrBack⟩
    all_goals have he := h.2.2.1; rw [hU27nine] at he; contradiction
  obtain ⟨hA27, hP27, hT27, hUh28, hTh28, hRh28⟩ := hSelected
  have hRows26 := same_nine_nine_forward26_seven_rows U L hU hT hR hQ hB (by omega)
    hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25
    hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26
  have hT26 : T U L 26 = 4 := by
    rcases hRows26 with h | h | h | h | h | h | h
    · exact h.2.1
    all_goals have he := h.1; rw [hU26] at he; contradiction
  exact same_nine27_bounds29 A P U V W L hA hP hU hT hR hV29 hWV hLW hGrowA hGrowP
    hAP hPU hA0 hA27 hP27 hAl27 hAh27 hPl27 hPh27 hcU hcT hU26 hT26 hU27nine hT27
    hUh28 hTh28 hRh28

#print axioms same_nine27_bounds29
#print axioms same_u26_one_nine27_descending
end P196.Research.SeventeenOneU26OneNine27Bounds29

