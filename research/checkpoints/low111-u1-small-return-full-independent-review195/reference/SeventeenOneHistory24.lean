import SeventeenOneColumn24Scalar
import SeventeenOneFuture24

namespace P196.Research.SeventeenOneHistory24
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneColumn24 P196.Research.SeventeenOneFuture24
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

private theorem same_matched_A23
    (A P : Nat → Nat) (V : Nat)
    (hA : Admissible V A) (hV : 24 ≤ V)
    (hGrowA : carry A V = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hA0 : A 0 = 9)
    (hA22 : A 22 = 3 + 9 * carry A (V - 22))
    (hAl23 : carry A 23 = carry A (V - 22))
    (hP23low : 4 ≤ P 23) (hP23high : P 23 ≤ 9) :
    25 ≤ V ∧
    A 23 = P 23 - 3 + 9 * carry A (V - 23) ∧
    carry A 24 = carry A (V - 23) := by
  have hNext : nextColumns A V 23 = 3 + (P 23 - 3) := by
    rw [hAP 23 (by omega)]
    omega
  obtain ⟨hA23, hAl24⟩ := matched_e_step A V 23 3 (P 23 - 3)
    hA (by omega) (by omega) hGrowA (by omega) (by omega)
    hA22 hAl23 hNext
  have hAh23 := row_bit A V (V - 23) hA (Nat.sub_le V 23)
  have hVne : V ≠ 24 := by
    intro hVeq
    have hSym := hA.2.2.2.1 23 (by omega)
    have hIndex : V - 1 - 23 = 0 := by omega
    rw [hIndex, hA0, hA23] at hSym
    omega
  exact ⟨by omega, hA23, hAl24⟩

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc


theorem same_one_ancestor24
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 24 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA22 : A 22 = 3 + 9 * carry A (V - 22))
    (hAl23 : carry A 23 = carry A (V - 22))
    (hP23 : P 23 = 9) (hPl23 : carry P 23 = 1)
    (hPh23 : carry P (W - 23) = 0) :
    25 ≤ V ∧ 27 ≤ L ∧
    A 23 = 6 + 9 * carry A (V - 23) ∧
    carry A 24 = carry A (V - 23) ∧
    carry P 24 = 1 ∧ carry P (W - 24) = 0 ∧
    5 ≤ P 24 ∧ P 24 ≤ 9 ∧
    U 24 = (P 24 + 1) % 10 + 9 := by
  obtain ⟨hV25, hA23, hAl24⟩ := same_matched_A23 A P V hA hV hGrowA hAP
    hA0 hA22 hAl23 (by omega) (by omega)
  simp only [hP23] at hA23
  have hPl24 : carry P 24 = 1 := by
    rw [row_low P 23, hP23, hPl23]
  have hPh24 : carry P (W - 24) = 0 := by
    have he := row_high P W 23 hP (by omega)
    have hb := row_bit P W (W - 24) hP (Nat.sub_le W 24)
    rw [hPh23, hP23] at he
    change 0 = (9 + carry P (W - 24)) / 10 at he
    omega
  have hP24hi : P 24 ≤ 9 := by
    have he := row_high P W 24 hP (by omega)
    rw [hPh24] at he
    omega
  have hP24lo : 5 ≤ P 24 := by
    have he := row_grow A V 23 hA (by omega) hGrowA
    rw [hAP 24 (by omega), hAl24, hA23] at he
    change P 24 = (A 24 + carry A (V - 23)) % 10 +
      (6 + 9 * carry A (V - 23) + carry A (V - 24)) % 10 at he
    have ha := row_bit A V (V - 23) hA (Nat.sub_le V 23)
    have hb := row_bit A V (V - 24) hA (Nat.sub_le V 24)
    have hcases : carry A (V - 23) = 0 ∨ carry A (V - 23) = 1 := by omega
    rcases hcases with hcases | hcases <;> rw [hcases] at he <;> omega
  have hU24 : U 24 = (P 24 + 1) % 10 + 9 := by
    have he := row_grow P W 23 hP (by omega) hGrowP
    simpa only [hPU 24 (by omega), hPl24, hP23, hPh24] using he
  exact ⟨hV25, by omega, hA23, hAl24, hPl24, hPh24, hP24lo, hP24hi, hU24⟩

theorem same_one_correlated24
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 24 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA22 : A 22 = 3 + 9 * carry A (V - 22))
    (hAl23 : carry A 23 = carry A (V - 22))
    (hP23 : P 23 = 9) (hPl23 : carry P 23 = 1)
    (hPh23 : carry P (W - 23) = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ18 : Q U L 18 = 17) (hQ19 : Q U L 19 = 16)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10)
    (hQ22 : Q U L 22 = 17) (hQ23 : Q U L 23 = 1)
    (hU22 : U 22 = 6) (hT22 : T U L 22 = 13) (hR22 : R U L 22 = 8)
    (hU23 : U 23 = 9) (hT23 : T U L 23 = 9) (hR23 : R U L 23 = 0)
    (hUh24 : carry U (L - 24) = 1)
    (hTh24 : carry (T U L) (L - 24) = 1)
    (hRh24 : carry (R U L) (L - 24) = 1) :
    25 ≤ V ∧ 27 ≤ L ∧
    A 23 = 6 + 9 * carry A (V - 23) ∧
    carry A 24 = carry A (V - 23) ∧
    carry P 24 = 1 ∧ carry P (W - 24) = 0 ∧
    ((P 24 = 7 ∧ U 24 = 17 ∧ T U L 24 = 14 ∧ R U L 24 = 9 ∧ Q U L 24 = 9 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 0 ∧ carry (R U L) (L - 25) = 1) ∨
     (P 24 = 8 ∧ U 24 = 18 ∧ T U L 24 = 16 ∧ R U L 24 = 14 ∧ Q U L 24 = 8 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 1 ∧ carry (R U L) (L - 25) = 0) ∨
     (P 24 = 8 ∧ U 24 = 18 ∧ T U L 24 = 16 ∧ R U L 24 = 14 ∧ Q U L 24 = 9 ∧
      carry U (L - 25) = 0 ∧ carry (T U L) (L - 25) = 1 ∧ carry (R U L) (L - 25) = 1)) := by
  obtain ⟨hV25, hL27, hA23, hAl24, hPl24, hPh24, hP24lo, hP24hi, hU24⟩ :=
    same_one_ancestor24 A P U V W L hA hP hV hWV hLW hGrowA hGrowP hAP hPU
      hA0 hA22 hAl23 hP23 hPl23 hPh23
  obtain ⟨hB24lo, hB24eq⟩ := seventeen_one_future24_lower (Q U L) L
    hQ hB (by omega) hcQ hB0 hC0 hsmall hQ18 hQ19 hQ20 hQ21 hQ22 hQ23
  have hUl23 : carry U 23 = 0 := by
    have hb := row_bit U L 22 hU (by omega)
    rw [row_low U 22, hU22]
    omega
  have hTl23 : carry (T U L) 23 = 1 := by
    have hb := row_bit (T U L) L 22 hT (by omega)
    rw [row_low (T U L) 22, hT22]
    omega
  have hRl23 : carry (R U L) 23 = 0 := by
    have hb := row_bit (R U L) L 22 hR (by omega)
    rw [row_low (R U L) 22, hR22]
    omega
  have hUl24 : carry U 24 = 0 := by
    rw [row_low U 23, hU23, hUl23]
  have hTl24 : carry (T U L) 24 = 1 := by
    rw [row_low (T U L) 23, hT23, hTl23]
  have hRl24 : carry (R U L) 24 = 0 := by
    rw [row_low (R U L) 23, hR23, hRl23]
  have eu : 1 = (U 24 + carry U (L - 25)) / 10 := by
    simpa only [hUh24] using row_high U L 24 hU (by omega)
  have et : T U L 24 = U 24 % 10 + (U 24 + carry U (L - 25)) % 10 := by
    simpa only [T, hUl24, Nat.add_zero] using row_ng U L 24 hU (by omega) hcU
  have etb : 1 = (T U L 24 + carry (T U L) (L - 25)) / 10 := by
    simpa only [hTh24] using row_high (T U L) L 24 hT (by omega)
  have er : R U L 24 = (T U L 24 + 1) % 10 +
      (T U L 24 + carry (T U L) (L - 25)) % 10 := by
    simpa only [R, hTl24] using row_ng (T U L) L 24 hT (by omega) hcT
  have erb : 1 = (R U L 24 + carry (R U L) (L - 25)) / 10 := by
    simpa only [hRh24] using row_high (R U L) L 24 hR (by omega)
  have eq : Q U L 24 = R U L 24 % 10 + (R U L 24 + carry (R U L) (L - 25)) % 10 := by
    simpa only [Q, hRl24, Nat.add_zero] using row_ng (R U L) L 24 hR (by omega) hcR
  have rows := one_correlated24_rows (P 24) (U 24) (T U L 24) (R U L 24) (Q U L 24)
    (carry U (L - 25)) (carry (T U L) (L - 25)) (carry (R U L) (L - 25))
    (carry (Q U L) (L - 25)) (nextColumns (Q U L) L 24) hP24lo hP24hi
    (row_bit U L (L - 25) hU (Nat.sub_le L 25))
    (row_bit (T U L) L (L - 25) hT (Nat.sub_le L 25))
    (row_bit (R U L) L (L - 25) hR (Nat.sub_le L 25))
    (row_bit (Q U L) L (L - 25) hQ (Nat.sub_le L 25))
    hU24 eu et etb er erb eq hB24eq hB24lo
  exact ⟨hV25, hL27, hA23, hAl24, hPl24, hPh24, rows⟩

#print axioms same_one_ancestor24
#print axioms same_one_correlated24
end P196.Research.SeventeenOneHistory24
