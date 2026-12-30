import SeventeenColumn24Scalar

namespace P196.Research.SeventeenAncestor24
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenColumn24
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

theorem same_seventeen_ancestor24
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 24 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9)
    (hA22 : A 22 = 3 + 9 * carry A (V - 22))
    (hAl23 : carry A 23 = carry A (V - 22))
    (hP23low : 5 ≤ P 23) (hP23high : P 23 ≤ 8)
    (hPl23 : carry P 23 = 1) :
    25 ≤ V ∧ 27 ≤ L ∧
    A 23 = P 23 - 3 + 9 * carry A (V - 23) ∧
    carry A 24 = carry A (V - 23) ∧ carry P 24 = 0 ∧
    P 23 ≤ P 24 + 4 ∧ P 24 ≤ P 23 + 7 ∧
    U 24 = P 24 % 10 + P 23 + carry P (W - 24) ∧
    P 23 + 1 ≤ U 24 ∧ U 24 ≤ P 23 + 10 := by
  have hpLow : 5 ≤ P 23 := hP23low
  have hpHigh : P 23 ≤ 8 := hP23high
  obtain ⟨hV25, hA23, hAl24⟩ := same_matched_A23 A P V hA hV hGrowA hAP
    hA0 hA22 hAl23 (by omega) (by omega)
  have hAh23 := row_bit A V (V - 23) hA (Nat.sub_le V 23)
  have hL27 : 27 ≤ L := by omega
  have hPl24 : carry P 24 = 0 := by
    rw [row_low P 23, hPl23]
    omega
  have eP24 : P 24 = (A 24 + carry A (V - 23)) % 10 +
      (P 23 - 3 + 9 * carry A (V - 23) + carry A (V - 24)) % 10 := by
    have he := row_grow A V 23 hA (by omega) hGrowA
    rw [hAP 24 (by omega), hAl24, hA23] at he
    exact he
  have highP24 : carry P (W - 24) =
      (P 24 + carry P (W - 25)) / 10 :=
    row_high P W 24 hP (by omega)
  have eU24 : U 24 = P 24 % 10 + (P 23 + carry P (W - 24)) % 10 := by
    have he := row_grow P W 23 hP (by omega) hGrowP
    simp only [hPU 24 (by omega), hPl24, Nat.add_zero] at he
    exact he
  have hPh24 := row_bit P W (W - 24) hP (Nat.sub_le W 24)
  obtain ⟨hpLower, hpUpper⟩ :=
    same_ancestor24_bounds (P 23) (A 24) (carry A (V - 23))
      (carry A (V - 24)) (P 24) (by omega) (by omega) hAh23
      (row_bit A V (V - 24) hA (Nat.sub_le V 24)) eP24
  obtain ⟨huLower, huUpper⟩ :=
    same_ancestor24_output_bounds (P 23) (P 24) (carry P (W - 24))
      (carry P (W - 25)) (U 24) hpLow hpHigh hpLower hpUpper hPh24
      (row_bit P W (W - 25) hP (Nat.sub_le W 25)) highP24 eU24
  have hNoWrap : (P 23 + carry P (W - 24)) % 10 =
      P 23 + carry P (W - 24) := Nat.mod_eq_of_lt (by omega)
  rw [hNoWrap] at eU24
  exact ⟨hV25, hL27, hA23, hAl24, hPl24, hpLower, hpUpper,
    by simpa only [Nat.add_assoc] using eU24, huLower, huUpper⟩

#print axioms same_seventeen_ancestor24
end P196.Research.SeventeenAncestor24
