import SeventeenOneNineNinePorts26
import SeventeenOneNineNineColumn26

namespace P196.Research.SeventeenOneU26OneForward27
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneNineNineAncestor26
open P196.Research.SeventeenOneNineNineFuture25
open P196.Research.SeventeenOneNineNineFuture26
open P196.Research.SeventeenOneNineNineColumn26
open P196.Research.SeventeenOneHistory24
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

theorem same_u26_one_ancestor27
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hU26 : U 26 = 1) :
    29 ≤ V ∧ 31 ≤ L ∧ P 25 = 11 ∧ A 25 = 9 ∧ A 26 = 9 ∧
    carry A 26 = 0 ∧ carry A 27 = 0 ∧
    carry A (V - 26) = 1 ∧ carry A (V - 27) = 1 ∧
    P 26 = 9 ∧ carry P 26 = 1 ∧ carry P 27 = 1 ∧
    carry P (W - 26) = 0 ∧ carry P (W - 27) = 0 ∧
    P 27 = A 27 % 10 ∧ P 27 ≤ 9 ∧
    U 27 = (P 27 + 1) % 10 + 9 := by
  obtain ⟨hV27, _, hFrames⟩ := same_one_nine_nine_ancestor26 A P U V W L
    hA hP hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25
  rcases hFrames with hFirst | hSecond
  · have hEmit := hFirst.2.2.2.2.2
    rw [hU26] at hEmit
    omega
  · obtain ⟨hP25eleven, hA25, _, _, hAh26, hAl26, hPl26, hP26mod, hP26bound, hEmit⟩ := hSecond
    have hPh26bit := row_bit P W (W - 26) hP (Nat.sub_le W 26)
    have hP26 : P 26 = 9 := by rw [hU26] at hEmit; omega
    have hPh26 : carry P (W - 26) = 0 := by rw [hU26] at hEmit; omega
    have hA26 : A 26 = 9 := by
      have ha := hA.2.2.1 26 (by omega)
      rw [hP26] at hP26mod
      omega
    have hAl27 : carry A 27 = 0 := by rw [row_low A 26, hA26, hAl26]
    have hAh27bit := row_bit A V (V - 27) hA (Nat.sub_le V 27)
    have hAh27 : carry A (V - 27) = 1 := by
      have he : carry A (V - 26) = (A 26 + carry A (V - 27)) / 10 :=
        row_high A V 26 hA (by omega)
      rw [hAh26, hA26] at he
      omega
    have hAl0 : carry A 0 = 0 := rfl
    have hAl1 : carry A 1 = 0 := by rw [row_low A 0, hA0, hAl0]
    have hV29 : 29 ≤ V := by
      by_cases h27 : V = 27
      · have hind : V - 27 = 0 := by omega
        rw [hind, hAl0] at hAh27
        contradiction
      · by_cases h28 : V = 28
        · have hind : V - 27 = 1 := by omega
          rw [hind, hAl1] at hAh27
          contradiction
        · omega
    have hPl27 : carry P 27 = 1 := by rw [row_low P 26, hP26, hPl26]
    have hPh27bit := row_bit P W (W - 27) hP (Nat.sub_le W 27)
    have hPh27 : carry P (W - 27) = 0 := by
      have he : carry P (W - 26) = (P 26 + carry P (W - 27)) / 10 :=
        row_high P W 26 hP (by omega)
      rw [hPh26, hP26] at he
      omega
    have hP27 : P 27 = A 27 % 10 := by
      have he := row_grow A V 26 hA (by omega) hGrowA
      simpa only [hAP 27 (by omega), hAl27, hA26, hAh27, Nat.add_zero] using he
    have hP27bound : P 27 ≤ 9 := by
      rw [hP27]
      exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hU27 : U 27 = (P 27 + 1) % 10 + 9 := by
      have he := row_grow P W 26 hP (by omega) hGrowP
      simpa only [hPU 27 (by omega), hPl27, hP26, hPh27] using he
    exact ⟨hV29, by omega, hP25eleven, hA25, hA26, hAl26, hAl27, hAh26, hAh27,
      hP26, hPl26, hPl27, hPh26, hPh27, hP27, hP27bound, hU27⟩

theorem one_nine_nine_nine_future27_values
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 28 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) (h26 : q 26 = 9) :
    q 27 = 9 ∨ q 27 = 14 ∨ q 27 = 15 ∨ q 27 = 16 := by
  obtain ⟨qh25, qh26⟩ := one_nine_nine_future25_forced_carries q L hq hB
    (by omega) hg hB0 hC0 hsmall h20 h21 h22 h23 h24 h25
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have ql24 : carry q 24 = 0 := by
    have hb := row_bit q L 23 hq (by omega)
    rw [row_low q 23, h23]
    omega
  have ql25 : carry q 25 = 0 := by rw [row_low q 24, h24, ql24]
  have ql26 : carry q 26 = 0 := by rw [row_low q 25, h25, ql25]
  have ql27 : carry q 27 = 0 := by rw [row_low q 26, h26, ql26]
  have qh24 : carry q (L - 24) = 1 := by
    have he := row_high q L 24 hq (by omega)
    rw [h24, qh25] at he
    exact he
  have qh27 : carry q (L - 27) = 1 := by
    have hb := row_bit q L (L - 27) hq (Nat.sub_le L 27)
    have he : carry q (L - 26) = (q 26 + carry q (L - 27)) / 10 :=
      row_high q L 26 hq (by omega)
    rw [h26, qh26] at he
    omega
  have b24 : B 24 = 11 := by
    have he := row_grow q L 23 hq (by omega) hg
    simpa only [ql24, h24, h23, qh24] using he
  have b25 : B 25 = 9 := by
    have he := row_grow q L 24 hq (by omega) hg
    simpa only [ql25, h25, h24, qh25] using he
  have b26 : B 26 = 9 := by
    have he := row_grow q L 25 hq (by omega) hg
    simpa only [ql26, h26, h25, qh26] using he
  have b27 : B 27 = q 27 % 10 := by
    have he := row_grow q L 26 hq (by omega) hg
    simpa only [ql27, Nat.add_zero, h26, qh27] using he
  have bl24bit := row_bit B (L + 1) 24 hB (by omega)
  have bh25bit := row_bit B (L + 1) ((L + 1) - 25) hB (Nat.sub_le (L + 1) 25)
  have bh28bit := row_bit B (L + 1) ((L + 1) - 28) hB (Nat.sub_le (L + 1) 28)
  have ch28bit := row_bit C (L + 1) ((L + 1) - 28) hC (Nat.sub_le (L + 1) 28)
  have bl25 : carry B 25 = 1 := by rw [row_low B 24, b24]; omega
  have bl26 : carry B 26 = 1 := by rw [row_low B 25, b25, bl25]
  have bl27 : carry B 27 = 1 := by rw [row_low B 26, b26, bl26]
  have c24 : C 24 ≤ 4 := by
    have he : C 24 = (B 24 + carry B 24) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 := row_ng B (L + 1) 24 hB (by omega) hB0
    rw [b24] at he
    omega
  have cl25 : carry C 25 = 0 := by
    have hb := row_bit C (L + 1) 24 hC (by omega)
    rw [row_low C 24]
    omega
  have c25 : C 25 = (9 + carry B ((L + 1) - 26)) % 10 := by
    have he : C 25 = (B 25 + carry B 25) % 10 +
        (B 25 + carry B ((L + 1) - 26)) % 10 := row_ng B (L + 1) 25 hB (by omega) hB0
    rw [b25, bl25] at he
    change C 25 = 0 + (9 + carry B ((L + 1) - 26)) % 10 at he
    simpa only [Nat.zero_add] using he
  have cl26 : carry C 26 = 0 := by
    rw [row_low C 25, cl25, Nat.add_zero, c25]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
  have c26 : C 26 = (9 + carry B ((L + 1) - 27)) % 10 := by
    have he : C 26 = (B 26 + carry B 26) % 10 +
        (B 26 + carry B ((L + 1) - 27)) % 10 := row_ng B (L + 1) 26 hB (by omega) hB0
    rw [b26, bl26] at he
    change C 26 = 0 + (9 + carry B ((L + 1) - 27)) % 10 at he
    simpa only [Nat.zero_add] using he
  have cl27 : carry C 27 = 0 := by
    rw [row_low C 26, cl26, Nat.add_zero, c26]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))
  have c27 : C 27 = (B 27 + 1) % 10 + (B 27 + carry B ((L + 1) - 28)) % 10 := by
    simpa only [bl27] using row_ng B (L + 1) 27 hB (by omega) hB0
  have bh27 : carry B ((L + 1) - 27) = (B 27 + carry B ((L + 1) - 28)) / 10 :=
    row_high B (L + 1) 27 hB (by omega)
  have ch27 : carry C ((L + 1) - 27) = (C 27 + carry C ((L + 1) - 28)) / 10 :=
    row_high C (L + 1) 27 hC (by omega)
  have z26 : C 26 = (9 + (B 27 + carry B ((L + 1) - 28)) / 10) % 10 := by
    rw [bh27] at c26
    exact c26
  have small26 : C 26 % 10 + (C 26 + (C 27 + carry C ((L + 1) - 28)) / 10) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 26 hC (by omega) hC0
    simp only [cl26, Nat.add_zero, ch27] at he
    rw [← he]
    exact hsmall 26 (by omega)
  have small27 : C 27 % 10 + (C 27 + carry C ((L + 1) - 28)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 27 hC (by omega) hC0
    simp only [cl27, Nat.add_zero] at he
    rw [← he]
    exact hsmall 27 (by omega)
  have q27lower : 9 ≤ q 27 := by
    have hb := row_bit q L (L - 28) hq (Nat.sub_le L 28)
    have he : carry q (L - 27) = (q 27 + carry q (L - 28)) / 10 :=
      row_high q L 27 hq (by omega)
    rw [qh27] at he
    omega
  exact nine_nine_next_filter (q 27) (carry B ((L + 1) - 28)) (carry C ((L + 1) - 28))
    (B 27) (C 27) (C 26) q27lower (hq.2.2.1 27 (by omega)) bh28bit ch28bit
    b27 c27 z26 small26 small27

theorem u26_one_correlated27_rows
    (u t r q a b c : Nat)
    (hu : 9 ≤ u) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huHigh : (u + a) / 10 = 1)
    (htHigh : (t + b) / 10 = 0)
    (hrHigh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    (u = 9 ∧ t = 9 ∧ r = 18 ∧ q = 16 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (u = 12 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
    (u = 13 ∧ t = 7 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (u = 14 ∧ t = 8 ∧ r = 17 ∧ q = 14 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (u = 14 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∨
    (u = 14 ∧ t = 9 ∧ r = 18 ∧ q = 16 ∧ a = 1 ∧ b = 0 ∧ c = 0) := by
  have huCases : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨
      u = 14 ∨ u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 ∨ u = 19 := by omega
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases huCases with h | h | h | h | h | h | h | h | h | h | h <;>
    rcases haCases with haCase | haCase <;>
    rcases hbCases with hbCase | hbCase <;>
    rcases hcCases with hcCase | hcCase <;>
    subst u a b c t r q <;> simp_all

private theorem ancestor27_scalar_ports (a p u : Nat)
    (haLo : 9 ≤ a) (haHi : a ≤ 18) (hp : p = a % 10)
    (hu : u = (p + 1) % 10 + 9) :
    (u = 9 → a = 9 ∧ p = 9) ∧
    (u = 12 → a = 12 ∧ p = 2) ∧
    (u = 13 → a = 13 ∧ p = 3) ∧
    (u = 14 → a = 14 ∧ p = 4) := by omega

theorem same_u26_one_forward27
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
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) :
    29 ≤ V ∧ 31 ≤ L ∧ (
    (A 27 = 9 ∧ P 27 = 9 ∧ U 27 = 9 ∧ T U L 27 = 9 ∧ R U L 27 = 18 ∧ Q U L 27 = 16 ∧ carry U (L - 28) = 1 ∧ carry (T U L) (L - 28) = 0 ∧ carry (R U L) (L - 28) = 0) ∨
    (A 27 = 12 ∧ P 27 = 2 ∧ U 27 = 12 ∧ T U L 27 = 4 ∧ R U L 27 = 9 ∧ Q U L 27 = 9 ∧ carry U (L - 28) = 0 ∧ carry (T U L) (L - 28) = 1 ∧ carry (R U L) (L - 28) = 1) ∨
    (A 27 = 13 ∧ P 27 = 3 ∧ U 27 = 13 ∧ T U L 27 = 7 ∧ R U L 27 = 14 ∧ Q U L 27 = 9 ∧ carry U (L - 28) = 1 ∧ carry (T U L) (L - 28) = 0 ∧ carry (R U L) (L - 28) = 1) ∨
    (A 27 = 14 ∧ P 27 = 4 ∧ U 27 = 14 ∧ T U L 27 = 8 ∧ R U L 27 = 17 ∧ Q U L 27 = 14 ∧ carry U (L - 28) = 0 ∧ carry (T U L) (L - 28) = 1 ∧ carry (R U L) (L - 28) = 0) ∨
    (A 27 = 14 ∧ P 27 = 4 ∧ U 27 = 14 ∧ T U L 27 = 8 ∧ R U L 27 = 17 ∧ Q U L 27 = 15 ∧ carry U (L - 28) = 0 ∧ carry (T U L) (L - 28) = 1 ∧ carry (R U L) (L - 28) = 1) ∨
    (A 27 = 14 ∧ P 27 = 4 ∧ U 27 = 14 ∧ T U L 27 = 9 ∧ R U L 27 = 18 ∧ Q U L 27 = 16 ∧ carry U (L - 28) = 1 ∧ carry (T U L) (L - 28) = 0 ∧ carry (R U L) (L - 28) = 0)) := by
  obtain ⟨hV29, hL31, _, _, _, _, _, _, hAh27, _, _, _, _, _, hP27, _, hEmitU27⟩ :=
    same_u26_one_ancestor27 A P U V W L hA hP hV hWV hLW hGrowA hGrowP hAP hPU
      hA0 hA24 hAl25 hP25 hPl25 hU26
  have hRows26 := same_nine_nine_forward26_seven_rows U L hU hT hR hQ hB (by omega)
    hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25
    hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26
  have hSelected : T U L 26 = 4 ∧ R U L 26 = 9 ∧ Q U L 26 = 9 ∧
      carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1 := by
    rcases hRows26 with h | h | h | h | h | h | h
    · exact h.2
    all_goals have he := h.1; rw [hU26] at he; contradiction
  obtain ⟨hT26, hR26, hQ26, hUh27, hTh27, hRh27⟩ := hSelected
  have hValues := one_nine_nine_nine_future27_values (Q U L) L hQ hB (by omega)
    hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hQ26
  have hUl25 : carry U 25 = 1 := by
    have hb := row_bit U L 24 hU (by omega)
    rw [row_low U 24, hU24]
    omega
  have hUl26 : carry U 26 = 1 := by rw [row_low U 25, hU25, hUl25]
  have hUl27 : carry U 27 = 0 := by rw [row_low U 26, hU26, hUl26]
  have hTl25 : carry (T U L) 25 = 1 := by
    have hb := row_bit (T U L) L 24 hT (by omega)
    rw [row_low (T U L) 24, hT24]
    omega
  have hTl26 : carry (T U L) 26 = 1 := by rw [row_low (T U L) 25, hT25, hTl25]
  have hTl27 : carry (T U L) 27 = 0 := by rw [row_low (T U L) 26, hT26, hTl26]
  have hRl24 : carry (R U L) 24 = 0 := by
    have hb := row_bit (R U L) L 23 hR (by omega)
    rw [row_low (R U L) 23, hR23]
    omega
  have hRl25 : carry (R U L) 25 = 0 := by rw [row_low (R U L) 24, hR24, hRl24]
  have hRl26 : carry (R U L) 26 = 0 := by rw [row_low (R U L) 25, hR25, hRl25]
  have hRl27 : carry (R U L) 27 = 0 := by rw [row_low (R U L) 26, hR26, hRl26]
  have eu : (U 27 + carry U (L - 28)) / 10 = 1 := by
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
  have emitT : T U L 27 = U 27 % 10 + (U 27 + carry U (L - 28)) % 10 := by
    simpa only [T, hUl27, Nat.add_zero] using row_ng U L 27 hU (by omega) hcU
  have emitR : R U L 27 = T U L 27 % 10 + (T U L 27 + carry (T U L) (L - 28)) % 10 := by
    simpa only [R, hTl27, Nat.add_zero] using row_ng (T U L) L 27 hT (by omega) hcT
  have emitQ : Q U L 27 = R U L 27 % 10 + (R U L 27 + carry (R U L) (L - 28)) % 10 := by
    simpa only [Q, hRl27, Nat.add_zero] using row_ng (R U L) L 27 hR (by omega) hcR
  have hU27lower : 9 ≤ U 27 := by rw [hEmitU27]; omega
  have hRows := u26_one_correlated27_rows (U 27) (T U L 27) (R U L 27) (Q U L 27)
    (carry U (L - 28)) (carry (T U L) (L - 28)) (carry (R U L) (L - 28)) hU27lower
    (row_bit U L (L - 28) hU (Nat.sub_le L 28))
    (row_bit (T U L) L (L - 28) hT (Nat.sub_le L 28))
    (row_bit (R U L) L (L - 28) hR (Nat.sub_le L 28)) eu et er emitT emitR emitQ hValues
  have hA27lower : 9 ≤ A 27 := by
    have hb := row_bit A V (V - 28) hA (Nat.sub_le V 28)
    have he : carry A (V - 27) = (A 27 + carry A (V - 28)) / 10 :=
      row_high A V 27 hA (by omega)
    rw [hAh27] at he
    omega
  have hPorts := ancestor27_scalar_ports (A 27) (P 27) (U 27) hA27lower
    (hA.2.2.1 27 (by omega)) hP27 hEmitU27
  refine ⟨hV29, hL31, ?_⟩
  rcases hRows with h | h | h | h | h | h
  · exact Or.inl ⟨(hPorts.1 h.1).1, (hPorts.1 h.1).2, h⟩
  · exact Or.inr (Or.inl ⟨(hPorts.2.1 h.1).1, (hPorts.2.1 h.1).2, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(hPorts.2.2.1 h.1).1, (hPorts.2.2.1 h.1).2, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(hPorts.2.2.2 h.1).1, (hPorts.2.2.2 h.1).2, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(hPorts.2.2.2 h.1).1, (hPorts.2.2.2 h.1).2, h⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(hPorts.2.2.2 h.1).1, (hPorts.2.2.2 h.1).2, h⟩))))

#print axioms same_u26_one_ancestor27
#print axioms one_nine_nine_nine_future27_values
#print axioms u26_one_correlated27_rows
#print axioms same_u26_one_forward27
end P196.Research.SeventeenOneU26OneForward27

