import SeventeenOneColumn25
import SeventeenOneHistory24

namespace P196.Research.SeventeenOneHistory25
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneColumn25 P196.Research.SeventeenOneHistory24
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

theorem same_one_ancestor25
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 25 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA23 : A 23 = 6 + 9 * carry A (V - 23))
    (hAl24 : carry A 24 = carry A (V - 23))
    (hP24 : P 24 = 7 ∨ P 24 = 8) (hPl24 : carry P 24 = 1) :
    26 ≤ V ∧ 28 ≤ L ∧
    A 24 = P 24 - 6 + 9 * carry A (V - 24) ∧
    carry A 25 = carry A (V - 24) ∧ carry P 25 = 0 ∧
    P 24 ≤ P 25 + 7 ∧ P 25 ≤ P 24 + 4 ∧
    U 25 = P 25 % 10 + P 24 + carry P (W - 25) := by
  have hP24lo : 7 ≤ P 24 := by rcases hP24 with h | h <;> omega
  have hP24hi : P 24 ≤ 8 := by rcases hP24 with h | h <;> omega
  have hNext : nextColumns A V 24 = 6 + (P 24 - 6) := by
    rw [hAP 24 (by omega)]
    omega
  obtain ⟨hA24, hAl25⟩ := matched_e_step A V 24 6 (P 24 - 6)
    hA (by omega) (by omega) hGrowA (by omega) (by omega) hA23 hAl24 hNext
  have hAh24 := row_bit A V (V - 24) hA (Nat.sub_le V 24)
  have hAh25 := row_bit A V (V - 25) hA (Nat.sub_le V 25)
  have hVne : V ≠ 25 := by
    intro hv
    have hs := hA.2.2.2.1 24 (by omega)
    have hi : V - 1 - 24 = 0 := by omega
    rw [hi, hA0, hA24] at hs
    omega
  have hV26 : 26 ≤ V := by omega
  have hPl25 : carry P 25 = 0 := by
    rw [row_low P 24, hPl24]
    omega
  have ep : P 25 = (A 25 + carry A (V - 24)) % 10 +
      (P 24 - 6 + 9 * carry A (V - 24) + carry A (V - 25)) % 10 := by
    have he := row_grow A V 24 hA (by omega) hGrowA
    rw [hAP 25 (by omega), hAl25, hA24] at he
    exact he
  have hRem : (A 25 + carry A (V - 24)) % 10 ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hpBounds : P 24 ≤ P 25 + 7 ∧ P 25 ≤ P 24 + 4 := by
    have hCases : carry A (V - 24) = 0 ∨ carry A (V - 24) = 1 := by omega
    rcases hP24 with hp | hp <;>
      rcases hCases with hCase | hCase <;> rw [hp, hCase] at ep <;> omega
  have eu : U 25 = P 25 % 10 + (P 24 + carry P (W - 25)) % 10 := by
    have he := row_grow P W 24 hP (by omega) hGrowP
    simpa only [hPU 25 (by omega), hPl25, Nat.add_zero] using he
  have hPh25 := row_bit P W (W - 25) hP (Nat.sub_le W 25)
  have hSmall : P 24 + carry P (W - 25) < 10 := by omega
  rw [Nat.mod_eq_of_lt hSmall] at eu
  exact ⟨hV26, by omega, hA24, hAl25, hPl25, hpBounds.1, hpBounds.2,
    by simpa only [Nat.add_assoc] using eu⟩

theorem same_one_correlated25
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hV : 25 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA23 : A 23 = 6 + 9 * carry A (V - 23))
    (hAl24 : carry A 24 = carry A (V - 23))
    (hPl24 : carry P 24 = 1)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hR23 : R U L 23 = 0)
    (hRows : ((P 24 = 7 ∧ U 24 = 17 ∧ T U L 24 = 14 ∧ R U L 24 = 9 ∧ Q U L 24 = 9 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 0 ∧ carry (R U L) (L - 25) = 1) ∨
     (P 24 = 8 ∧ U 24 = 18 ∧ T U L 24 = 16 ∧ R U L 24 = 14 ∧ Q U L 24 = 8 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 1 ∧ carry (R U L) (L - 25) = 0) ∨
     (P 24 = 8 ∧ U 24 = 18 ∧ T U L 24 = 16 ∧ R U L 24 = 14 ∧ Q U L 24 = 9 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 1 ∧ carry (R U L) (L - 25) = 1))) :
    26 ≤ V ∧ 28 ≤ L ∧
    A 24 = P 24 - 6 + 9 * carry A (V - 24) ∧
    carry A 25 = carry A (V - 24) ∧ carry P 25 = 0 ∧
    ((P 24 = 7 ∧ (P 25 = 2 ∨ P 25 = 11) ∧
      U 25 = 9 ∧ T U L 25 = 9 ∧ R U L 25 = 9 ∧ Q U L 25 = 9 ∧
      carry U (L - 26) = 0 ∧ carry (T U L) (L - 26) = 0 ∧ carry (R U L) (L - 26) = 1) ∨
     (P 24 = 8 ∧ (P 25 = 1 ∨ P 25 = 10) ∧
      U 25 = 9 ∧ T U L 25 = 9 ∧ R U L 25 = 0 ∧ Q U L 25 = 1 + carry (R U L) (L - 26) ∧
      carry U (L - 26) = 0 ∧ carry (T U L) (L - 26) = 1 ∧ carry (R U L) (L - 25) = 0)) := by
  have hp24 : P 24 = 7 ∨ P 24 = 8 := by
    rcases hRows with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inr h.1
  obtain ⟨hV26, hL28, hA24, hAl25, hPl25, hpLo, hpHi, eu⟩ :=
    same_one_ancestor25 A P U V W L hA hP hV hWV hLW hGrowA hGrowP
      hAP hPU hA0 hA23 hAl24 hp24 hPl24
  have hu24 : 17 ≤ U 24 := by
    rcases hRows with h | h | h <;> omega
  have ht24 : 14 ≤ T U L 24 := by
    rcases hRows with h | h | h <;> omega
  have hUh25 : carry U (L - 25) = 0 := by
    rcases hRows with h | h | h
    all_goals exact h.2.2.2.2.2.1
  have hUl25 : carry U 25 = 1 := by
    have hb := row_bit U L 24 hU (by omega)
    have hc := hU.2.2.1 24 (by omega)
    rw [row_low U 24]
    omega
  have hTl25 : carry (T U L) 25 = 1 := by
    have hb := row_bit (T U L) L 24 hT (by omega)
    have hc := hT.2.2.1 24 (by omega)
    rw [row_low (T U L) 24]
    omega
  have hRl24 : carry (R U L) 24 = 0 := by
    have hb := row_bit (R U L) L 23 hR (by omega)
    rw [row_low (R U L) 23, hR23]
    omega
  have hScalarRows :
      (P 24 = 7 ∧ carry (T U L) (L - 25) = 0 ∧ carry (R U L) (L - 25) = 1 ∧ carry (R U L) 25 = 0) ∨
      (P 24 = 8 ∧ carry (T U L) (L - 25) = 1 ∧ carry (R U L) (L - 25) = 0 ∧ carry (R U L) 25 = 1) ∨
      (P 24 = 8 ∧ carry (T U L) (L - 25) = 1 ∧ carry (R U L) (L - 25) = 1 ∧ carry (R U L) 25 = 1) := by
    rcases hRows with h | h | h
    · refine Or.inl ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, ?_⟩
      rw [row_low (R U L) 24, hRl24, h.2.2.2.1]
    · refine Or.inr (Or.inl ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, ?_⟩)
      rw [row_low (R U L) 24, hRl24, h.2.2.2.1]
    · refine Or.inr (Or.inr ⟨h.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, ?_⟩)
      rw [row_low (R U L) 24, hRl24, h.2.2.2.1]
  have et : T U L 25 = (U 25 + 1) % 10 + (U 25 + carry U (L - 26)) % 10 := by
    simpa only [T, hUl25] using row_ng U L 25 hU (by omega) hcU
  have er : R U L 25 = (T U L 25 + 1) % 10 + (T U L 25 + carry (T U L) (L - 26)) % 10 := by
    simpa only [R, hTl25] using row_ng (T U L) L 25 hT (by omega) hcT
  have eq : Q U L 25 = (R U L 25 + carry (R U L) 25) % 10 +
      (R U L 25 + carry (R U L) (L - 26)) % 10 :=
    row_ng (R U L) L 25 hR (by omega) hcR
  have rows := one_correlated25_rows (P 24) (P 25)
    (carry P (W - 25)) (carry P (W - 26))
    (U 25) (T U L 25) (R U L 25) (Q U L 25)
    (carry U (L - 25)) (carry (T U L) (L - 25)) (carry (R U L) (L - 25))
    (carry U (L - 26)) (carry (T U L) (L - 26)) (carry (R U L) (L - 26))
    (carry (R U L) 25) hScalarRows hpLo hpHi
    (row_bit P W (W - 25) hP (Nat.sub_le W 25))
    (row_bit P W (W - 26) hP (Nat.sub_le W 26))
    (row_bit U L (L - 26) hU (Nat.sub_le L 26))
    (row_bit (T U L) L (L - 26) hT (Nat.sub_le L 26))
    (row_bit (R U L) L (L - 26) hR (Nat.sub_le L 26))
    hUh25 (row_high P W 25 hP (by omega)) eu
    (row_high U L 25 hU (by omega)) et
    (row_high (T U L) L 25 hT (by omega)) er
    (row_high (R U L) L 25 hR (by omega)) eq
  exact ⟨hV26, hL28, hA24, hAl25, hPl25, rows⟩

#print axioms same_one_ancestor25
#print axioms same_one_correlated25
end P196.Research.SeventeenOneHistory25
