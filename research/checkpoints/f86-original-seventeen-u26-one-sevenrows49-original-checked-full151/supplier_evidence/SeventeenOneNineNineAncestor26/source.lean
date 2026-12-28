import SeventeenOneHistory25

namespace P196.Research.SeventeenOneNineNineAncestor26
open DecimalDigits FoldedDecimal Lychrel196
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

private theorem incoming_a_base (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC8 : c≤8)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      omega
    · have hBDiv : (a+delta)/10=1 := by
        clear hBalance
        omega
      have hLDiv : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      DecimalDigits.output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem matched_frame_balance
    (x value base c alpha beta digit low : Nat)
    (hValue : value=base+c)
    (hGrowth : value+10*alpha=digit+(base+9*alpha)+beta)
    (hColumn : digit+10*low=x+alpha) :
    x+beta=c+10*low := by
  omega

private theorem matched_e_step
    (e : Nat → Nat) (E i base c : Nat)
    (he : Admissible E e) (hi0 : 0<i) (hi : i<E)
    (heg : carry e E=1) (hc0 : 1≤c) (hc8 : c≤8)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hNext : nextColumns e E i=base+c) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hAlpha : carry e (E-(i-1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta : carry e (E-(i+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [hNext,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_frame_balance (e i) (base+c) base c
    (carry e (E-(i-1))) (carry e (E-i)) (DecimalDigits.output e i) (carry e (i+1))
    rfl hGrowth hColumn
  have hBack := back_equation e E i he hi
  have hLowEquation : carry e (i+1)=(e i+carry e (E-(i-1)))/10 := by
    change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10
    rw [hLow]
  exact incoming_a_base (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hi) hAlpha hDelta hc0 hc8 hBack hLowEquation hBalance

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem eleven_ancestor_scalar
    (a alpha beta delta : Nat)
    (ha : a ≤ 18) (hAlpha : alpha ≤ 1) (hBeta : beta ≤ 1) (hDelta : delta ≤ 1)
    (hBack : beta = (a + delta) / 10)
    (hEmit : 11 = (a + alpha) % 10 + (1 + 9 * alpha + beta) % 10) :
    a = 9 ∧ alpha = 0 ∧ beta = 1 ∧ delta = 1 ∧ (a + alpha) / 10 = 0 := by
  have haCases : alpha = 0 ∨ alpha = 1 := by omega
  have hbCases : beta = 0 ∨ beta = 1 := by omega
  have hdCases : delta = 0 ∨ delta = 1 := by omega
  rcases haCases with haCase | haCase <;>
    rcases hbCases with hbCase | hbCase <;>
    rcases hdCases with hdCase | hdCase <;>
    subst alpha beta delta <;> omega

theorem same_one_nine_nine_ancestor26
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0) :
    27 ≤ V ∧ 29 ≤ L ∧
    ((P 25 = 2 ∧ A 25 = 1 + 9 * carry A (V - 25) ∧
      carry A 26 = carry A (V - 25) ∧ carry P 26 = 0 ∧ P 26 ≤ 11 ∧
      U 26 = P 26 % 10 + 2 + carry P (W - 26)) ∨
     (P 25 = 11 ∧ A 25 = 9 ∧ carry A (V - 24) = 0 ∧
      carry A (V - 25) = 1 ∧ carry A (V - 26) = 1 ∧
      carry A 26 = 0 ∧ carry P 26 = 1 ∧ P 26 = A 26 % 10 ∧ P 26 ≤ 9 ∧
      U 26 = (P 26 + 1) % 10 + 1 + carry P (W - 26))) := by
  have hAh24 := row_bit A V (V - 24) hA (Nat.sub_le V 24)
  have hAh25 := row_bit A V (V - 25) hA (Nat.sub_le V 25)
  have hAh26 := row_bit A V (V - 26) hA (Nat.sub_le V 26)
  have hPh26 := row_bit P W (W - 26) hP (Nat.sub_le W 26)
  rcases hP25 with hp | hp
  · have hNext : nextColumns A V 25 = 1 + 1 := by rw [hAP 25 (by omega), hp]
    obtain ⟨hA25, hAl26⟩ := matched_e_step A V 25 1 1 hA (by omega) (by omega)
      hGrowA (by omega) (by omega) hA24 hAl25 hNext
    have hVne : V ≠ 26 := by
      intro hv
      have hs := hA.2.2.2.1 25 (by omega)
      have hind : V - 1 - 25 = 0 := by omega
      rw [hind, hA0, hA25] at hs
      omega
    have hV27 : 27 ≤ V := by omega
    have hPl26 : carry P 26 = 0 := by rw [row_low P 25, hp, hPl25]
    have ep : P 26 = (A 26 + carry A (V - 25)) % 10 +
        (1 + 9 * carry A (V - 25) + carry A (V - 26)) % 10 := by
      have he := row_grow A V 25 hA (by omega) hGrowA
      rw [hAP 26 (by omega), hAl26, hA25] at he
      exact he
    have hRem : (A 26 + carry A (V - 25)) % 10 ≤ 9 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hP26 : P 26 ≤ 11 := by
      have cases : carry A (V - 25) = 0 ∨ carry A (V - 25) = 1 := by omega
      rcases cases with h | h <;> rw [h] at ep hRem <;> omega
    have eu : U 26 = P 26 % 10 + (2 + carry P (W - 26)) % 10 := by
      have he := row_grow P W 25 hP (by omega) hGrowP
      simpa only [hPU 26 (by omega), hPl26, Nat.add_zero, hp] using he
    have hMod : (2 + carry P (W - 26)) % 10 = 2 + carry P (W - 26) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hMod] at eu
    exact ⟨hV27, by omega, Or.inl ⟨hp, hA25, hAl26, hPl26, hP26, by omega⟩⟩
  · have ep25 : 11 = (A 25 + carry A (V - 24)) % 10 +
        (1 + 9 * carry A (V - 24) + carry A (V - 25)) % 10 := by
      have he := row_grow A V 24 hA (by omega) hGrowA
      rw [hAP 25 (by omega), hp, hAl25, hA24] at he
      exact he
    obtain ⟨hA25, hAh24zero, hAh25one, hAh26one, hLow⟩ :=
      eleven_ancestor_scalar (A 25) (carry A (V - 24)) (carry A (V - 25)) (carry A (V - 26))
        (hA.2.2.1 25 (by omega)) hAh24 hAh25 hAh26
        (row_high A V 25 hA (by omega)) ep25
    have hAl26 : carry A 26 = 0 := by
      rw [row_low A 25, hAl25]
      exact hLow
    have hVne : V ≠ 26 := by
      intro hv
      have hLowOne : carry A 1 = 0 := by
        have hz : carry A 0 = 0 := rfl
        rw [row_low A 0, hA0, hz]
      have hind : V - 25 = 1 := by omega
      rw [hind, hLowOne] at hAh25one
      contradiction
    have hV27 : 27 ≤ V := by omega
    have hPl26 : carry P 26 = 1 := by rw [row_low P 25, hp, hPl25]
    have hP26 : P 26 = A 26 % 10 := by
      have he := row_grow A V 25 hA (by omega) hGrowA
      simpa only [hAP 26 (by omega), hAl26, hA25, hAh26one, Nat.add_zero] using he
    have hP26bound : P 26 ≤ 9 := by rw [hP26]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have eu : U 26 = (P 26 + 1) % 10 + (11 + carry P (W - 26)) % 10 := by
      have he := row_grow P W 25 hP (by omega) hGrowP
      simpa only [hPU 26 (by omega), hPl26, hp] using he
    have hMod : (11 + carry P (W - 26)) % 10 = 1 + carry P (W - 26) := by omega
    rw [hMod] at eu
    exact ⟨hV27, by omega, Or.inr ⟨hp, hA25, hAh24zero, hAh25one, hAh26one,
      hAl26, hPl26, hP26, hP26bound, by omega⟩⟩

#print axioms same_one_nine_nine_ancestor26
end P196.Research.SeventeenOneNineNineAncestor26
