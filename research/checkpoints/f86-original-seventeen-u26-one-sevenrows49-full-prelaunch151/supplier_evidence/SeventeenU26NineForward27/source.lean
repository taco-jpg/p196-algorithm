import SeventeenOneU26OneForward27

namespace P196.Research.SeventeenU26NineForward27
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneNineNineAncestor26
open P196.Research.SeventeenOneNineNineFuture25
open P196.Research.SeventeenOneNineNineFuture26
open P196.Research.SeventeenOneNineNineColumn26
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneNineNinePorts26 P196.Research.SeventeenOneU26OneForward27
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

private theorem seven_ancestor_scalar (a alpha beta delta : Nat)
    (_ha : a ≤ 18) (hAlpha : alpha ≤ 1) (hBeta : beta ≤ 1) (hDelta : delta ≤ 1)
    (hBack : beta = (a + delta) / 10)
    (hEmit : 7 = (a + alpha) % 10 + (1 + 9 * alpha + beta) % 10) :
    a = 6 + 9 * beta ∧ (a + alpha) / 10 = beta := by
  have aa : alpha = 0 ∨ alpha = 1 := by omega
  have bb : beta = 0 ∨ beta = 1 := by omega
  have dd : delta = 0 ∨ delta = 1 := by omega
  rcases aa with aa | aa <;> rcases bb with bb | bb <;> rcases dd with dd | dd <;>
    subst alpha beta delta <;> omega

private theorem next_ancestor_scalar (a alpha beta delta base p : Nat)
    (_ha : a ≤ 18) (hAlpha : alpha ≤ 1) (hBeta : beta ≤ 1) (hDelta : delta ≤ 1)
    (hBase : base = 6 ∨ base = 8) (hP : p = 2 ∨ p = 11)
    (hBack : beta = (a + delta) / 10)
    (hEmit : p = (a + alpha) % 10 + (base + 9 * alpha + beta) % 10) :
    p = 11 ∧ a + base = 11 + 9 * beta ∧ (a + alpha) / 10 = beta := by
  have aa : alpha = 0 ∨ alpha = 1 := by omega
  have bb : beta = 0 ∨ beta = 1 := by omega
  have dd : delta = 0 ∨ delta = 1 := by omega
  rcases hBase with hb | hb <;> rcases hP with hp | hp <;>
    rcases aa with aa | aa <;> rcases bb with bb | bb <;> rcases dd with dd | dd <;>
    subst base p alpha beta delta <;> omega

theorem same_u26_nine_forward27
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) :
    29 ≤ V ∧ 31 ≤ L ∧ P 26 = 7 ∧ P 27 = 11 ∧
    carry P 27 = 0 ∧ carry P 28 = 1 ∧ carry P (W - 27) = 1 ∧
    U 27 = 9 ∧ T U L 27 = 9 ∧ R U L 27 = 9 ∧ Q U L 27 = 9 ∧
    carry U (L - 28) = 0 ∧ carry (T U L) (L - 28) = 0 ∧
    carry (R U L) (L - 28) = 1 ∧ carry A 28 = carry A (V - 27) ∧
    ((P 25 = 2 ∧ A 26 = 6 + 9 * carry A (V - 26) ∧
      A 27 = 5 + 9 * carry A (V - 27)) ∨
     (P 25 = 11 ∧ A 26 = 17 ∧ A 27 = 3 + 9 * carry A (V - 27))) := by
  obtain ⟨hV27, hL29, hPorts⟩ := same_one_nine_nine_ports26 A P U V W L hA hP hV hWV hLW
    hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 (by omega)
  have hP26 : P 26 = 7 ∧ carry P (W - 26) = 0 := by
    rcases hPorts with h | h
    all_goals rcases h.2 with h | h | h | h | h | h <;> omega
  obtain ⟨_, _, hOldFrames⟩ := same_one_nine_nine_ancestor26 A P U V W L hA hP hV hWV hLW
    hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25
  have hA26Frames :
      (P 25 = 2 ∧ A 26 = 6 + 9 * carry A (V - 26) ∧ carry A 27 = carry A (V - 26)) ∨
      (P 25 = 11 ∧ A 26 = 17 ∧ carry A (V - 26) = 1 ∧ carry A 27 = 1) := by
    rcases hOldFrames with h | h
    · obtain ⟨hp, ha25, hal26, _, _, _⟩ := h
      have emit : 7 = (A 26 + carry A (V - 25)) % 10 +
          (1 + 9 * carry A (V - 25) + carry A (V - 26)) % 10 := by
        have he := row_grow A V 25 hA (by omega) hGrowA
        rw [hAP 26 (by omega), hP26.1, hal26, ha25] at he
        exact he
      obtain ⟨ha26, hal27⟩ := seven_ancestor_scalar (A 26) (carry A (V - 25))
        (carry A (V - 26)) (carry A (V - 27)) (hA.2.2.1 26 (by omega))
        (row_bit A V (V - 25) hA (Nat.sub_le _ _))
        (row_bit A V (V - 26) hA (Nat.sub_le _ _))
        (row_bit A V (V - 27) hA (Nat.sub_le _ _))
        (row_high A V 26 hA (by omega)) emit
      have low : carry A 27 = carry A (V - 26) := by
        rw [row_low A 26, hal26]
        exact hal27
      exact Or.inl ⟨hp, ha26, low⟩
    · obtain ⟨hp, _, _, _, hah26, hal26, _, hp26, _, _⟩ := h
      have hb := row_bit A V (V - 27) hA (Nat.sub_le _ _)
      have he : carry A (V - 26) = (A 26 + carry A (V - 27)) / 10 := row_high A V 26 hA (by omega)
      have haBound := hA.2.2.1 26 (by omega)
      have ha26 : A 26 = 17 := by omega
      have low : carry A 27 = 1 := by rw [row_low A 26, ha26, hal26]
      exact Or.inr ⟨hp, ha26, hah26, low⟩
  have hV28 : 28 ≤ V := by
    have hne : V ≠ 27 := by
      intro hv
      have hs := hA.2.2.2.1 26 (by omega)
      have hind : V - 1 - 26 = 0 := by omega
      rw [hind, hA0] at hs
      rcases hA26Frames with h | h <;> omega
    omega
  have hPl27 : carry P 27 = 0 := by
    have hb := row_bit P W 26 hP (by omega)
    rw [row_low P 26, hP26.1]; omega
  have emitU27 : U 27 = P 27 % 10 + 7 + carry P (W - 27) := by
    have he := row_grow P W 26 hP (by omega) hGrowP
    have hb := row_bit P W (W - 27) hP (Nat.sub_le _ _)
    rw [hPU 27 (by omega), hPl27, hP26.1] at he
    simp only [Nat.add_zero] at he
    change U 27 = P 27 % 10 + (7 + carry P (W - 27)) % 10 at he
    have hm : (7 + carry P (W - 27)) % 10 = 7 + carry P (W - 27) := Nat.mod_eq_of_lt (by omega)
    rw [hm] at he; omega
  have hU27lower : 7 ≤ U 27 := by rw [emitU27]; omega
  have hRows26 := same_nine_nine_forward26_seven_rows U L hU hT hR hQ hB (by omega)
    hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25
    hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26
  have hSelected : T U L 26 = 9 ∧ R U L 26 = 9 ∧ Q U L 26 = 9 ∧
      carry U (L - 27) = 0 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1 := by
    rcases hRows26 with h | h | h | h | h | h | h
    · have he := h.1; omega
    · have he := h.1; omega
    · have he := h.1; omega
    · have he := h.1; omega
    · have he := h.1; omega
    · have he := h.1; omega
    · exact h.2
  obtain ⟨hT26, hR26, hQ26, hUh27, hTh27, hRh27⟩ := hSelected
  have hValues := one_nine_nine_nine_future27_values (Q U L) L hQ hB (by omega)
    hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hQ26
  have hUl25 : carry U 25 = 1 := by
    have hb := row_bit U L 24 hU (by omega)
    rw [row_low U 24, hU24]
    omega
  have hUl26 : carry U 26 = 1 := by rw [row_low U 25, hU25, hUl25]
  have hUl27 : carry U 27 = 1 := by rw [row_low U 26, hU26, hUl26]
  have hTl25 : carry (T U L) 25 = 1 := by
    have hb := row_bit (T U L) L 24 hT (by omega)
    rw [row_low (T U L) 24, hT24]
    omega
  have hTl26 : carry (T U L) 26 = 1 := by rw [row_low (T U L) 25, hT25, hTl25]
  have hTl27 : carry (T U L) 27 = 1 := by rw [row_low (T U L) 26, hT26, hTl26]
  have hRl24 : carry (R U L) 24 = 0 := by
    have hb := row_bit (R U L) L 23 hR (by omega)
    rw [row_low (R U L) 23, hR23]
    omega
  have hRl25 : carry (R U L) 25 = 0 := by rw [row_low (R U L) 24, hR24, hRl24]
  have hRl26 : carry (R U L) 26 = 0 := by rw [row_low (R U L) 25, hR25, hRl25]
  have hRl27 : carry (R U L) 27 = 0 := by rw [row_low (R U L) 26, hR26, hRl26]
  have eu : (U 27 + carry U (L - 28)) / 10 = 0 := by
    have he := row_high U L 27 hU (by omega)
    rw [hUh27] at he
    exact he.symm
  have et : (T U L 27 + carry (T U L) (L - 28)) / 10 = 0 := by
    have he := row_high (T U L) L 27 hT (by omega)
    rw [hTh27] at he
    exact he.symm
  have er : (R U L 27 + carry (R U L) (L - 28)) / 10 = 1 := by
    have he := row_high (R U L) L 27 hR (by omega)
    rw [hRh27] at he
    exact he.symm
  have emitT : T U L 27 = (U 27 + 1) % 10 + (U 27 + carry U (L - 28)) % 10 := by
    simpa only [T, hUl27] using row_ng U L 27 hU (by omega) hcU
  have emitR : R U L 27 = (T U L 27 + 1) % 10 + (T U L 27 + carry (T U L) (L - 28)) % 10 := by
    simpa only [R, hTl27] using row_ng (T U L) L 27 hT (by omega) hcT
  have emitQ : Q U L 27 = R U L 27 % 10 + (R U L 27 + carry (R U L) (L - 28)) % 10 := by
    simpa only [Q, hRl27, Nat.add_zero] using row_ng (R U L) L 27 hR (by omega) hcR
  have hRows27 := nine_nine_correlated26_rows (U 27) (T U L 27) (R U L 27) (Q U L 27)
    (carry U (L - 28)) (carry (T U L) (L - 28)) (carry (R U L) (L - 28))
    (row_bit U L (L - 28) hU (Nat.sub_le _ _))
    (row_bit (T U L) L (L - 28) hT (Nat.sub_le _ _))
    (row_bit (R U L) L (L - 28) hR (Nat.sub_le _ _)) eu et er emitT emitR emitQ hValues
  have hNine27 : U 27 = 9 ∧ T U L 27 = 9 ∧ R U L 27 = 9 ∧ Q U L 27 = 9 ∧
      carry U (L - 28) = 0 ∧ carry (T U L) (L - 28) = 0 ∧ carry (R U L) (L - 28) = 1 := by
    rcases hRows27 with h | h | h | h | h | h | h
    · have he := h.1; omega
    · have he := h.1; omega
    · have he := h.1; omega
    · have he := h.1; omega
    · have he := h.1; omega
    · have he := h.1; omega
    · exact h
  have hP27cases : P 27 = 2 ∨ P 27 = 11 := by
    have hb := row_bit P W (W - 28) hP (Nat.sub_le _ _)
    have hp := hP.2.2.1 27 (by omega)
    have he : carry P (W - 27) = (P 27 + carry P (W - 28)) / 10 := row_high P W 27 hP (by omega)
    have hn := hNine27.1
    have hk := row_bit P W (W - 27) hP (Nat.sub_le _ _)
    have ks : carry P (W - 27) = 0 ∨ carry P (W - 27) = 1 := by omega
    have ns : carry P (W - 28) = 0 ∨ carry P (W - 28) = 1 := by omega
    rcases ks with k | k <;> rcases ns with n | n <;> omega
  have hNew : P 27 = 11 ∧ carry A 28 = carry A (V - 27) ∧
      ((P 25 = 2 ∧ A 26 = 6 + 9 * carry A (V - 26) ∧ A 27 = 5 + 9 * carry A (V - 27)) ∨
       (P 25 = 11 ∧ A 26 = 17 ∧ A 27 = 3 + 9 * carry A (V - 27))) := by
    have hb26 := row_bit A V (V - 26) hA (Nat.sub_le _ _)
    have hb27 := row_bit A V (V - 27) hA (Nat.sub_le _ _)
    have hb28 := row_bit A V (V - 28) hA (Nat.sub_le _ _)
    have heBack : carry A (V - 27) = (A 27 + carry A (V - 28)) / 10 := row_high A V 27 hA (by omega)
    rcases hA26Frames with ⟨hp25, ha26, hal27⟩ | ⟨hp25, ha26, hah26, hal27⟩
    · have emit : P 27 = (A 27 + carry A (V - 26)) % 10 +
          (6 + 9 * carry A (V - 26) + carry A (V - 27)) % 10 := by
        have he := row_grow A V 26 hA (by omega) hGrowA
        rw [hAP 27 (by omega), hal27, ha26] at he
        exact he
      obtain ⟨hp27, ha27, hl28⟩ := next_ancestor_scalar (A 27) (carry A (V - 26))
        (carry A (V - 27)) (carry A (V - 28)) 6 (P 27) (hA.2.2.1 27 (by omega))
        hb26 hb27 hb28 (by omega) hP27cases heBack emit
      have low : carry A 28 = carry A (V - 27) := by rw [row_low A 27, hal27]; exact hl28
      exact ⟨hp27, low, Or.inl ⟨hp25, ha26, by omega⟩⟩
    · have emit : P 27 = (A 27 + 1) % 10 + (8 + 9 * 1 + carry A (V - 27)) % 10 := by
        have he := row_grow A V 26 hA (by omega) hGrowA
        simpa only [hAP 27 (by omega), hal27, ha26] using he
      obtain ⟨hp27, ha27, hl28⟩ := next_ancestor_scalar (A 27) 1
        (carry A (V - 27)) (carry A (V - 28)) 8 (P 27) (hA.2.2.1 27 (by omega))
        (by omega) hb27 hb28 (by omega) hP27cases heBack emit
      have low : carry A 28 = carry A (V - 27) := by rw [row_low A 27, hal27]; exact hl28
      exact ⟨hp27, low, Or.inr ⟨hp25, ha26, by omega⟩⟩
  obtain ⟨hP27, hAl28, hA27Frames⟩ := hNew
  have hV29 : 29 ≤ V := by
    have hne : V ≠ 28 := by
      intro hv
      have hs := hA.2.2.2.1 27 (by omega)
      have hind : V - 1 - 27 = 0 := by omega
      rw [hind, hA0] at hs
      rcases hA27Frames with h | h <;> omega
    omega
  have hPl28 : carry P 28 = 1 := by rw [row_low P 27, hP27, hPl27]
  have hPh27 : carry P (W - 27) = 1 := by
    have hb := row_bit P W (W - 28) hP (Nat.sub_le _ _)
    have he : carry P (W - 27) = (P 27 + carry P (W - 28)) / 10 := row_high P W 27 hP (by omega)
    rw [hP27] at he; omega
  obtain ⟨hU27, hT27, hR27, hQ27, hUh28, hTh28, hRh28⟩ := hNine27
  exact ⟨hV29, by omega, hP26.1, hP27, hPl27, hPl28, hPh27,
    hU27, hT27, hR27, hQ27, hUh28, hTh28, hRh28, hAl28, hA27Frames⟩

#print axioms same_u26_nine_forward27
end P196.Research.SeventeenU26NineForward27
