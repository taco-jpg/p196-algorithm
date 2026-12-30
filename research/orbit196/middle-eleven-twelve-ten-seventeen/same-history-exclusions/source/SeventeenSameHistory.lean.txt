import SeventeenFuture24
import SeventeenAncestor24

namespace P196.Research.SeventeenSameHistory
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenColumn24 P196.Research.SeventeenTargetRows
open P196.Research.SeventeenAncestor24
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

abbrev T (U : Nat → Nat) (L : Nat) := nextColumns U L
abbrev R (U : Nat → Nat) (L : Nat) := nextColumns (T U L) L
abbrev Q (U : Nat → Nat) (L : Nat) := nextColumns (R U L) L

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

private theorem actual_seventeen_target_rows
    (U : Nat → Nat) (L p : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hL : 26 ≤ L)
    (hpLow : 2 ≤ p) (hpHigh : p ≤ 9)
    (hU23 : U 23 = (p + 1) % 10 + 9)
    (hU22 : U 22 = 6) (hT22 : T U L 22 = 13) (hR22 : R U L 22 = 8)
    (hUh23 : carry U (L - 23) = 1)
    (hTh23 : carry (T U L) (L - 23) = 1)
    (hRh23 : carry (R U L) (L - 23) = 0)
    (hNotZero : Q U L 23 ≠ 0) :
    (U 23 = 14 → p = 4 ∧ T U L 23 = 9 ∧ R U L 23 = 0 ∧ Q U L 23 = 1 ∧ carry U (L - 24) = 1 ∧ carry (T U L) (L - 24) = 1 ∧ carry (R U L) (L - 24) = 1) ∧
    (Q U L 23 = 3 → p = 5 ∧ U 23 = 15 ∧ T U L 23 = 10 ∧ R U L 23 = 1 ∧ carry U (L - 24) = 0 ∧ carry (T U L) (L - 24) = 0 ∧ carry (R U L) (L - 24) = 1) ∧
    (Q U L 23 = 4 → p = 5 ∧ U 23 = 15 ∧ T U L 23 = 10 ∧ R U L 23 = 2 ∧ carry U (L - 24) = 0 ∧ carry (T U L) (L - 24) = 1 ∧ carry (R U L) (L - 24) = 0) ∧
    (Q U L 23 = 13 → p = 6 ∧ U 23 = 16 ∧ T U L 23 = 12 ∧ R U L 23 = 6 ∧ carry U (L - 24) = 0 ∧ carry (T U L) (L - 24) = 1 ∧ carry (R U L) (L - 24) = 1) ∧
    (Q U L 23 = 18 → p = 7 ∧ U 23 = 17 ∧ T U L 23 = 14 ∧ R U L 23 = 9 ∧ carry U (L - 24) = 0 ∧ carry (T U L) (L - 24) = 0 ∧ carry (R U L) (L - 24) = 0) := by
  have hUl22 := row_bit U L 22 hU (by omega)
  have hTl22 := row_bit (T U L) L 22 hT (by omega)
  have hRl22 := row_bit (R U L) L 22 hR (by omega)
  have hUl23 : carry U 23 = 0 := by
    rw [row_low U 22, hU22]
    omega
  have hTl23 : carry (T U L) 23 = 1 := by
    rw [row_low (T U L) 22, hT22]
    omega
  have hRl23 : carry (R U L) 23 = 0 := by
    rw [row_low (R U L) 22, hR22]
    omega
  have huHigh : 1 = (U 23 + carry U (L - 24)) / 10 := by
    have he := row_high U L 23 hU (by omega)
    rw [hUh23] at he
    exact he
  have htHigh : 1 = (T U L 23 + carry (T U L) (L - 24)) / 10 := by
    have he := row_high (T U L) L 23 hT (by omega)
    rw [hTh23] at he
    exact he
  have hrHigh : 0 = (R U L 23 + carry (R U L) (L - 24)) / 10 := by
    have he := row_high (R U L) L 23 hR (by omega)
    rw [hRh23] at he
    exact he
  have et23 : T U L 23 = U 23 % 10 + (U 23 + carry U (L - 24)) % 10 := by
    simpa only [T, hUl23, Nat.add_zero] using row_ng U L 23 hU (by omega) hcU
  have er23 : R U L 23 = (T U L 23 + 1) % 10 +
      (T U L 23 + carry (T U L) (L - 24)) % 10 := by
    simpa only [R, hTl23] using row_ng (T U L) L 23 hT (by omega) hcT
  have eq23 : Q U L 23 = R U L 23 % 10 +
      (R U L 23 + carry (R U L) (L - 24)) % 10 := by
    simpa only [Q, hRl23, Nat.add_zero] using row_ng (R U L) L 23 hR (by omega) hcR
  exact targeted23_rows p (U 23) (T U L 23) (R U L 23) (Q U L 23)
    (carry U (L - 24)) (carry (T U L) (L - 24)) (carry (R U L) (L - 24))
    hpLow hpHigh hU23
    (row_bit U L (L - 24) hU (Nat.sub_le L 24))
    (row_bit (T U L) L (L - 24) hT (Nat.sub_le L 24))
    (row_bit (R U L) L (L - 24) hR (Nat.sub_le L 24))
    huHigh htHigh hrHigh et23 er23 eq23 hNotZero

private theorem actual_forward24_frame
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hL : 26 ≤ L)
    (hU22 : U 22 = 6) (hT22 : T U L 22 = 13) (hR22 : R U L 22 = 8)
    (hU23 : 10 ≤ U 23) (hT23 : 9 ≤ T U L 23) (hR23 : R U L 23 ≤ 9) :
    T U L 24 = (U 24 + 1) % 10 + (U 24 + carry U (L - 25)) % 10 ∧
    R U L 24 = (T U L 24 + 1) % 10 + (T U L 24 + carry (T U L) (L - 25)) % 10 ∧
    Q U L 24 = R U L 24 % 10 + (R U L 24 + carry (R U L) (L - 25)) % 10 := by
  have hUl22 := row_bit U L 22 hU (by omega)
  have hTl22 := row_bit (T U L) L 22 hT (by omega)
  have hRl22 := row_bit (R U L) L 22 hR (by omega)
  have hUl23 : carry U 23 = 0 := by
    rw [row_low U 22, hU22]
    omega
  have hTl23 : carry (T U L) 23 = 1 := by
    rw [row_low (T U L) 22, hT22]
    omega
  have hRl23 : carry (R U L) 23 = 0 := by
    rw [row_low (R U L) 22, hR22]
    omega
  have hUl24 : carry U 24 = 1 := by
    have hBound := hU.2.2.1 23 (by omega)
    rw [row_low U 23, hUl23]
    omega
  have hTl24 : carry (T U L) 24 = 1 := by
    have hBound := hT.2.2.1 23 (by omega)
    rw [row_low (T U L) 23, hTl23]
    omega
  have hRl24 : carry (R U L) 24 = 0 := by
    rw [row_low (R U L) 23, hRl23]
    omega
  refine ⟨?_, ?_, ?_⟩
  · simpa only [T, hUl24] using row_ng U L 24 hU (by omega) hcU
  · simpa only [R, hTl24] using row_ng (T U L) L 24 hT (by omega) hcT
  · simpa only [Q, hRl24, Nat.add_zero] using row_ng (R U L) L 24 hR (by omega) hcR

theorem same_history_five_exclusions
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hV : 24 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA22 : A 22 = 3 + 9 * carry A (V - 22))
    (hAl23 : carry A 23 = carry A (V - 22)) (hPl23 : carry P 23 = 1)
    (hpLow : 2 ≤ P 23) (hpHigh : P 23 ≤ 9)
    (hU23 : U 23 = (P 23 + 1) % 10 + 9)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0)
    (hU22 : U 22 = 6) (hT22 : T U L 22 = 13) (hR22 : R U L 22 = 8)
    (hUh23 : carry U (L - 23) = 1) (hTh23 : carry (T U L) (L - 23) = 1)
    (hRh23 : carry (R U L) (L - 23) = 0)
    (hFuture : Q U L 23 ≠ 0 ∧
      (Q U L 23 = 3 → Q U L 24 ≠ 9) ∧
      (Q U L 23 = 4 → ¬ (Q U L 24 = 0 ∨ Q U L 24 = 1 ∨ (14 ≤ Q U L 24 ∧ Q U L 24 ≤ 18))) ∧
      (Q U L 23 = 13 → ¬ (2 ≤ Q U L 24 ∧ Q U L 24 ≤ 17)) ∧
      (Q U L 23 = 18 → Q U L 24 ≠ 18)) :
    U 23 ≠ 14 ∧ Q U L 23 ≠ 3 ∧ Q U L 23 ≠ 4 ∧ Q U L 23 ≠ 13 ∧ Q U L 23 ≠ 18 := by
  have hL26 : 26 ≤ L := by omega
  have hRows := actual_seventeen_target_rows U L (P 23) hU hT hR hcU hcT hcR hL26
    hpLow hpHigh hU23 hU22 hT22 hR22 hUh23 hTh23 hRh23 hFuture.1
  have uBit := row_bit U L (L - 25) hU (Nat.sub_le L 25)
  have tBit := row_bit (T U L) L (L - 25) hT (Nat.sub_le L 25)
  have rBit := row_bit (R U L) L (L - 25) hR (Nat.sub_le L 25)
  have uHigh := row_high U L 24 hU (by omega)
  have tHigh := row_high (T U L) L 24 hT (by omega)
  have rHigh := row_high (R U L) L 24 hR (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h14
    obtain ⟨hp4, ht9, hr0, hq1, ha, hb, hc⟩ := hRows.1 h14
    have hPl24 : carry P 24 = 0 := by
      rw [row_low P 23, hp4, hPl23]
    have ep : U 24 = P 24 % 10 + (4 + carry P (W - 24)) % 10 := by
      have he := row_grow P W 23 hP (by omega) hGrowP
      simpa only [hPU 24 (by omega), hPl24, hp4, Nat.add_zero] using he
    have pBit := row_bit P W (W - 24) hP (Nat.sub_le W 24)
    have hSmall : 4 + carry P (W - 24) < 10 := by omega
    rw [Nat.mod_eq_of_lt hSmall] at ep
    have hRem : P 24 % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hUpper : U 24 ≤ 14 := by omega
    obtain ⟨et, er, eq⟩ := actual_forward24_frame U L hU hT hR hcU hcT hcR hL26
      hU22 hT22 hR22 (by omega) (by omega) (by omega)
    exact forward_upper_fourteen_impossible (U 24) (T U L 24) (R U L 24)
      (carry U (L - 25)) (carry (T U L) (L - 25)) (carry (R U L) (L - 25))
      hUpper uBit tBit rBit
      (by simpa only [ha] using uHigh) et
      (by simpa only [hb] using tHigh) er
      (by simpa only [hc] using rHigh)
  · intro h3
    obtain ⟨hp5, hu15, ht10, hr1, ha, hb, hc⟩ := hRows.2.1 h3
    obtain ⟨_, _, _, _, _, _, _, _, hLower, _⟩ :=
      same_seventeen_ancestor24 A P U V W L hA hP hV hWV hLW hGrowA hGrowP
        hAP hPU hA0 hA22 hAl23 (by omega) (by omega) hPl23
    have hLow : 6 ≤ U 24 := by
      rw [hp5] at hLower
      exact hLower
    obtain ⟨et, er, eq⟩ := actual_forward24_frame U L hU hT hR hcU hcT hcR hL26
      hU22 hT22 hR22 (by omega) (by omega) (by omega)
    have out := forward_low_low_high (U 24) (T U L 24) (R U L 24) (Q U L 24)
      (carry U (L - 25)) (carry (T U L) (L - 25)) (carry (R U L) (L - 25))
      hLow uBit tBit rBit
      (by simpa only [ha] using uHigh) et
      (by simpa only [hb] using tHigh) er
      (by simpa only [hc] using rHigh) eq
    exact hFuture.2.1 h3 out.2.2.2.1
  · intro h4
    obtain ⟨hp5, hu15, ht10, hr2, ha, hb, hc⟩ := hRows.2.2.1 h4
    obtain ⟨_, _, _, _, _, _, _, _, hLower, _⟩ :=
      same_seventeen_ancestor24 A P U V W L hA hP hV hWV hLW hGrowA hGrowP
        hAP hPU hA0 hA22 hAl23 (by omega) (by omega) hPl23
    have hLow : 6 ≤ U 24 := by
      rw [hp5] at hLower
      exact hLower
    obtain ⟨et, er, eq⟩ := actual_forward24_frame U L hU hT hR hcU hcT hcR hL26
      hU22 hT22 hR22 (by omega) (by omega) (by omega)
    have out := forward_low_high_low (U 24) (T U L 24) (R U L 24) (Q U L 24)
      (carry U (L - 25)) (carry (T U L) (L - 25)) (carry (R U L) (L - 25))
      hLow uBit tBit rBit
      (by simpa only [ha] using uHigh) et
      (by simpa only [hb] using tHigh) er
      (by simpa only [hc] using rHigh) eq
    exact hFuture.2.2.1 h4 out
  · intro h13
    obtain ⟨hp6, hu16, ht12, hr6, ha, hb, hc⟩ := hRows.2.2.2.1 h13
    obtain ⟨_, _, _, _, _, _, _, _, hLower, _⟩ :=
      same_seventeen_ancestor24 A P U V W L hA hP hV hWV hLW hGrowA hGrowP
        hAP hPU hA0 hA22 hAl23 (by omega) (by omega) hPl23
    have hLow : 7 ≤ U 24 := by
      rw [hp6] at hLower
      exact hLower
    obtain ⟨et, er, eq⟩ := actual_forward24_frame U L hU hT hR hcU hcT hcR hL26
      hU22 hT22 hR22 (by omega) (by omega) (by omega)
    have out := forward_low_high_high (U 24) (T U L 24) (R U L 24) (Q U L 24)
      (carry U (L - 25)) (carry (T U L) (L - 25)) (carry (R U L) (L - 25))
      hLow uBit tBit rBit
      (by simpa only [ha] using uHigh) et
      (by simpa only [hb] using tHigh) er
      (by simpa only [hc] using rHigh) eq
    exact hFuture.2.2.2.1 h13 out
  · intro h18
    obtain ⟨hp7, hu17, ht14, hr9, ha, hb, hc⟩ := hRows.2.2.2.2 h18
    obtain ⟨_, _, _, _, _, _, _, _, hLower, _⟩ :=
      same_seventeen_ancestor24 A P U V W L hA hP hV hWV hLW hGrowA hGrowP
        hAP hPU hA0 hA22 hAl23 (by omega) (by omega) hPl23
    have hLow : 8 ≤ U 24 := by
      rw [hp7] at hLower
      exact hLower
    obtain ⟨et, er, eq⟩ := actual_forward24_frame U L hU hT hR hcU hcT hcR hL26
      hU22 hT22 hR22 (by omega) (by omega) (by omega)
    have out := forward_low_low_low (U 24) (T U L 24) (R U L 24) (Q U L 24)
      (carry U (L - 25)) (carry (T U L) (L - 25)) (carry (R U L) (L - 25))
      hLow uBit tBit rBit
      (by simpa only [ha] using uHigh) et
      (by simpa only [hb] using tHigh) er
      (by simpa only [hc] using rHigh) eq
    exact hFuture.2.2.2.2 h18 out.2.2.2.1

#print axioms same_history_five_exclusions
end P196.Research.SeventeenSameHistory
