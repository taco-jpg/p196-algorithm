import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneColumn24Support

/-! SOURCE_ONLY_UNCOMPILED. This additive full-original196 consumer preserves the entire
column24 parent and the SAME ancestor witnesses. Exact checked component proofs supply
two column25 families and, under Q24=Q25=9, seven column26 rows. No full consumer
compile, replay, imported audit, native admission or branch exclusion is asserted. -/

namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneForward26Support
open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined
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

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

private theorem actual_growing_data
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    :
    Admissible (L + 1) (nextColumns (Q (columnSum d L) L) L) ∧
    (∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
        (L + 1)) (L + 1) j ≤ 9) := by
  have hpal7 :
      Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
    simpa only [seven_index t, orbit] using hpal
  have hTrow : T (columnSum d L) L = columnSum (DecimalDigits.output (columnSum d L)) L := by
    funext i
    simp only [T, nextColumns, hcU, if_true]
  have hRrow : R (columnSum d L) L = columnSum (DecimalDigits.output (T (columnSum d L) L)) L := by
    funext i
    simp only [R, nextColumns, hcT, if_true]
  have hQrow : Q (columnSum d L) L = columnSum (DecimalDigits.output (R (columnSum d L) L)) L := by
    funext i
    simp only [Q, nextColumns, hcR, if_true]
  have hcanT : Canonical (step (orbit 196 t)) (DecimalDigits.output (columnSum d L)) L :=
    canonical_next_no_overflow (orbit 196 t) d L hcan hcU
  have hcanR : Canonical (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (orbit 196 t))
      (DecimalDigits.output (columnSum d L)) L hcanT
      (by rw [← hTrow]; exact hcT)
    simpa only [← hTrow] using h
  have hcanQ : Canonical (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L := by
    have h := canonical_next_no_overflow (step (step (orbit 196 t)))
      (DecimalDigits.output (T (columnSum d L) L)) L hcanR
      (by rw [← hRrow]; exact hcR)
    simpa only [← hRrow] using h
  have hBcan : Canonical (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) := by
    have h := canonical_next_overflow (step (step (step (orbit 196 t))))
      (DecimalDigits.output (R (columnSum d L) L)) L hcanQ
      (by rw [← hQrow]; exact hg)
    simpa only [← hQrow] using h
  have hBrow : nextColumns (Q (columnSum d L) L) L =
      columnSum (extended (Q (columnSum d L) L) L) (L + 1) := by
    funext i
    simp only [nextColumns, hg, Nat.one_ne_zero, if_false]
  have hB : Admissible (L + 1) (nextColumns (Q (columnSum d L) L) L) := by
    have h := NormalizationBridge.canonical_admissible
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    simpa only [← hBrow] using h
  have hsmall := canonical_three_nongrowth_small
    (step (step (step (step (orbit 196 t)))))
    (extended (Q (columnSum d L) L) L) (L + 1) hBcan
    (by rw [← hBrow]; exact h0)
    (by rw [← hBrow]; exact h1)
    (by rw [← hBrow]; exact h2) hpal7
  exact ⟨hB, by simpa only [← hBrow] using hsmall⟩

private theorem one_low25_ports
    (p v k n u : Nat) (hp : p = 7 ∨ p = 8)
    (hvLo : p ≤ v + 7) (hvHi : v ≤ p + 4)
    (hk : k ≤ 1) (hn : n ≤ 1)
    (hHigh : k = (v + n) / 10)
    (hu : u = v % 10 + p + k) (hUpper : u ≤ 9) :
    (p = 7 → v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 10 ∨ v = 11) ∧
    (p = 8 → v = 1 ∨ v = 10) := by
  by_cases hv : v < 10
  · rw [Nat.mod_eq_of_lt hv] at hu
    rcases hp with hp | hp <;> subst p <;> omega
  · have hvLo10 : 10 ≤ v := by omega
    have hvHi12 : v ≤ 12 := by
      rcases hp with hp | hp <;> omega
    have hvCases : v = 10 ∨ v = 11 ∨ v = 12 := by omega
    rcases hp with hp | hp <;>
      rcases hvCases with hvCases | hvCases | hvCases <;>
      subst p v <;> omega

private theorem one_correlated25_rows
    (p v k n u t r q ai bi ci a b c lowR : Nat)
    (hRows :
      (p = 7 ∧ bi = 0 ∧ ci = 1 ∧ lowR = 0) ∨
      (p = 8 ∧ bi = 1 ∧ ci = 0 ∧ lowR = 1) ∨
      (p = 8 ∧ bi = 1 ∧ ci = 1 ∧ lowR = 1))
    (hvLo : p ≤ v + 7) (hvHi : v ≤ p + 4)
    (hk : k ≤ 1) (hn : n ≤ 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hAi : ai = 0)
    (hHighP : k = (v + n) / 10)
    (hu : u = v % 10 + p + k)
    (hHighU : ai = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hHighT : bi = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hHighR : ci = (r + c) / 10)
    (hq : q = (r + lowR) % 10 + (r + c) % 10) :
    (p = 7 ∧ (v = 2 ∨ v = 11) ∧
      u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 8 ∧ (v = 1 ∨ v = 10) ∧
      u = 9 ∧ t = 9 ∧ r = 0 ∧ q = 1 + c ∧ a = 0 ∧ b = 1 ∧ ci = 0) := by
  have hp : p = 7 ∨ p = 8 := by
    rcases hRows with h | h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
    · exact Or.inr h.1
  have huUpper : u ≤ 9 := by
    rw [hAi] at hHighU
    omega
  have ports := one_low25_ports p v k n u hp hvLo hvHi hk hn hHighP hu huUpper
  have hu9 : u = 9 := by
    rcases hp with hp | hp
    · have hbi : bi = 0 := by
        rcases hRows with h | h | h <;> omega
      have htUpper : t ≤ 9 := by
        rw [hbi] at hHighT
        omega
      have huLower : 7 ≤ u := by omega
      have huCases : u = 7 ∨ u = 8 ∨ u = 9 := by omega
      have haCases : a = 0 ∨ a = 1 := by omega
      rcases huCases with huCase | huCase | huCase
      · rcases haCases with haCase | haCase <;> rw [huCase, haCase] at ht <;> omega
      · rcases haCases with haCase | haCase <;> rw [huCase, haCase] at ht <;> omega
      · exact huCase
    · have hvCases := ports.2 hp
      rcases hvCases with hv | hv <;> simp only [hp, hv] at hu hHighP <;> omega
  have ha0 : a = 0 := by
    rw [hAi, hu9] at hHighU
    omega
  have ht9 : t = 9 := by
    rw [hu9, ha0] at ht
    exact ht
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hRows with ⟨hp7, hbi0, hci1, hl0⟩ | ⟨hp8, hbi1, hci0, hl1⟩ | ⟨hp8, hbi1, hci1, hl1⟩
  · have hvCases := ports.1 hp7
    rcases hvCases with hv | hv | hv | hv | hv <;>
      rcases hbCases with hbCase | hbCase <;>
      rcases hcCases with hcCase | hcCase <;>
      subst p v b c bi ci lowR <;> rw [hu9] at hu <;> rw [ht9] at hr hHighT <;>
      subst r q <;> omega
  · have hvCases := ports.2 hp8
    rcases hvCases with hv | hv <;>
      rcases hbCases with hbCase | hbCase <;>
      rcases hcCases with hcCase | hcCase <;>
      subst p v b c bi ci lowR <;> rw [ht9] at hr hHighT <;>
      subst r q <;> omega
  · rcases hbCases with hbCase | hbCase <;>
      rcases hcCases with hcCase | hcCase <;>
      subst p b c bi ci lowR <;> rw [ht9] at hr hHighT <;>
      subst r q <;> omega

private theorem same_one_ancestor25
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

private theorem same_one_correlated25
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

private theorem one_nine_nine_future25_forced_carries
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 26 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) :
    carry q (L - 25) = 1 ∧ carry q (L - 26) = 1 := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using NormalizationBridge.admissible_next B (L + 1) hB
  have ql21 : carry q 21 = 1 := by
    have hb := row_bit q L 20 hq (by omega)
    rw [row_low q 20, h20]
    omega
  have ql22 : carry q 22 = 1 := by rw [row_low q 21, h21, ql21]
  have ql23 : carry q 23 = 1 := by rw [row_low q 22, h22, ql22]
  have ql24 : carry q 24 = 0 := by rw [row_low q 23, h23, ql23]
  have ql25 : carry q 25 = 0 := by rw [row_low q 24, h24, ql24]
  have qh25bit := row_bit q L (L - 25) hq (Nat.sub_le L 25)
  have qh26bit := row_bit q L (L - 26) hq (Nat.sub_le L 26)
  have qh25one : carry q (L - 25) = 1 := by
    by_cases hone : carry q (L - 25) = 1
    · exact hone
    · have qh25zero : carry q (L - 25) = 0 := by omega
      have qh24 : carry q (L - 24) = 0 := by
        have he : carry q (L - 24) = (q 24 + carry q (L - 25)) / 10 :=
          row_high q L 24 hq (by omega)
        rw [h24, qh25zero] at he
        exact he
      have qh23 : carry q (L - 23) = 0 := by
        have he : carry q (L - 23) = (q 23 + carry q (L - 24)) / 10 :=
          row_high q L 23 hq (by omega)
        rw [h23, qh24] at he
        exact he
      have qh22 : carry q (L - 22) = 1 := by
        have he : carry q (L - 22) = (q 22 + carry q (L - 23)) / 10 :=
          row_high q L 22 hq (by omega)
        rw [h22, qh23] at he
        exact he
      have qh21 : carry q (L - 21) = 1 := by
        have he : carry q (L - 21) = (q 21 + carry q (L - 22)) / 10 :=
          row_high q L 21 hq (by omega)
        rw [h21, qh22] at he
        exact he
      have b21 : B 21 = 4 := by
        have he := row_grow q L 20 hq (by omega) hg
        simpa only [ql21, h21, h20, qh21] using he
      have b22 : B 22 = 9 := by
        have he := row_grow q L 21 hq (by omega) hg
        simpa only [ql22, h22, h21, qh22] using he
      have b23 : B 23 = 9 := by
        have he := row_grow q L 22 hq (by omega) hg
        simpa only [ql23, h23, h22, qh23] using he
      have b24 : B 24 = 10 := by
        have he := row_grow q L 23 hq (by omega) hg
        simpa only [ql24, h24, h23, qh24] using he
      have b25 : B 25 = 18 := by
        have he := row_grow q L 24 hq (by omega) hg
        simpa only [ql25, h25, h24, qh25zero] using he
      have bl22 : carry B 22 = 0 := by
        have hb := row_bit B (L + 1) 21 hB (by omega)
        rw [row_low B 21, b21]
        omega
      have bl23 : carry B 23 = 0 := by rw [row_low B 22, b22, bl22]
      have bl24 : carry B 24 = 0 := by rw [row_low B 23, b23, bl23]
      have bl25 : carry B 25 = 1 := by rw [row_low B 24, b24, bl24]
      have bh26bit := row_bit B (L + 1) ((L + 1) - 26) hB (Nat.sub_le (L + 1) 26)
      have ch26bit := row_bit C (L + 1) ((L + 1) - 26) hC (Nat.sub_le (L + 1) 26)
      have bh25 : carry B ((L + 1) - 25) = 1 := by
        have he : carry B ((L + 1) - 25) =
            (B 25 + carry B ((L + 1) - 26)) / 10 := row_high B (L + 1) 25 hB (by omega)
        rw [b25] at he
        omega
      have c24 : C 24 = 1 := by
        have he := row_ng B (L + 1) 24 hB (by omega) hB0
        simpa only [b24, bl24, bh25] using he
      have cl25 : carry C 25 = 0 := by
        have hb := row_bit C (L + 1) 24 hC (by omega)
        rw [row_low C 24, c24]
        omega
      have c25 : C 25 = 17 + carry B ((L + 1) - 26) := by
        have he : C 25 = (B 25 + carry B 25) % 10 +
            (B 25 + carry B ((L + 1) - 26)) % 10 := row_ng B (L + 1) 25 hB (by omega) hB0
        rw [b25, bl25] at he
        omega
      have small25 : C 25 % 10 + (C 25 + carry C ((L + 1) - 26)) % 10 ≤ 9 := by
        have he : nextColumns C (L + 1) 25 = (C 25 + carry C 25) % 10 +
            (C 25 + carry C ((L + 1) - 26)) % 10 := row_ng C (L + 1) 25 hC (by omega) hC0
        simp only [cl25, Nat.add_zero] at he
        rw [← he]
        exact hsmall 25 (by omega)
      have bhCases : carry B ((L + 1) - 26) = 0 ∨ carry B ((L + 1) - 26) = 1 := by omega
      have chCases : carry C ((L + 1) - 26) = 0 ∨ carry C ((L + 1) - 26) = 1 := by omega
      rcases bhCases with hb | hb <;> rcases chCases with hc | hc <;>
        rw [c25, hb, hc] at small25 <;> omega
  have qh26one : carry q (L - 26) = 1 := by
    have he : carry q (L - 25) = (q 25 + carry q (L - 26)) / 10 :=
      row_high q L 25 hq (by omega)
    rw [qh25one, h25] at he
    omega
  exact ⟨qh25one, qh26one⟩

private theorem nine_nine_next_filter
    (q b c v w z : Nat)
    (hqLo : 9 ≤ q) (hqHi : q ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hv : v = q % 10)
    (hw : w = (v + 1) % 10 + (v + b) % 10)
    (hz : z = (9 + (v + b) / 10) % 10)
    (hPrev : z % 10 + (z + (w + c) / 10) % 10 ≤ 9)
    (hNow : w % 10 + (w + c) % 10 ≤ 9) :
    q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by
  have hqCases : q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨
      q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hqCases with hqCases | hqCases | hqCases | hqCases | hqCases | hqCases | hqCases | hqCases | hqCases | hqCases <;>
    rcases hbCases with hbCases | hbCases <;>
    rcases hcCases with hcCases | hcCases <;>
    subst q b c v w z <;> omega

private theorem one_nine_nine_future26_four_values
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 27 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17)
    (h23 : q 23 = 1) (h24 : q 24 = 9) (h25 : q 25 = 9) :
    q 26 = 9 ∨ q 26 = 14 ∨ q 26 = 15 ∨ q 26 = 16 := by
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
  have qh24 : carry q (L - 24) = 1 := by
    have he : carry q (L - 24) = (q 24 + carry q (L - 25)) / 10 := row_high q L 24 hq (by omega)
    rw [h24, qh25] at he
    exact he
  have b24 : B 24 = 11 := by
    have he := row_grow q L 23 hq (by omega) hg
    simpa only [ql24, h24, h23, qh24] using he
  have b25 : B 25 = 9 := by
    have he := row_grow q L 24 hq (by omega) hg
    simpa only [ql25, h25, h24, qh25] using he
  have b26 : B 26 = q 26 % 10 := by
    have he := row_grow q L 25 hq (by omega) hg
    simpa only [ql26, Nat.add_zero, h25, qh26] using he
  have bl24bit := row_bit B (L + 1) 24 hB (by omega)
  have bh25bit := row_bit B (L + 1) ((L + 1) - 25) hB (Nat.sub_le (L + 1) 25)
  have bh27bit := row_bit B (L + 1) ((L + 1) - 27) hB (Nat.sub_le (L + 1) 27)
  have ch27bit := row_bit C (L + 1) ((L + 1) - 27) hC (Nat.sub_le (L + 1) 27)
  have bl25 : carry B 25 = 1 := by
    rw [row_low B 24, b24]
    omega
  have bl26 : carry B 26 = 1 := by rw [row_low B 25, b25, bl25]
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
  have c26 : C 26 = (B 26 + 1) % 10 + (B 26 + carry B ((L + 1) - 27)) % 10 := by
    simpa only [bl26] using row_ng B (L + 1) 26 hB (by omega) hB0
  have bh26 : carry B ((L + 1) - 26) = (B 26 + carry B ((L + 1) - 27)) / 10 :=
    row_high B (L + 1) 26 hB (by omega)
  have ch26 : carry C ((L + 1) - 26) = (C 26 + carry C ((L + 1) - 27)) / 10 :=
    row_high C (L + 1) 26 hC (by omega)
  have z25 : C 25 = (9 + (B 26 + carry B ((L + 1) - 27)) / 10) % 10 := by
    rw [bh26] at c25
    exact c25
  have small25 : C 25 % 10 + (C 25 + (C 26 + carry C ((L + 1) - 27)) / 10) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 25 hC (by omega) hC0
    simp only [cl25, Nat.add_zero, ch26] at he
    rw [← he]
    exact hsmall 25 (by omega)
  have small26 : C 26 % 10 + (C 26 + carry C ((L + 1) - 27)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 26 hC (by omega) hC0
    simp only [cl26, Nat.add_zero] at he
    rw [← he]
    exact hsmall 26 (by omega)
  have q26lower : 9 ≤ q 26 := by
    have hb := row_bit q L (L - 27) hq (Nat.sub_le L 27)
    have he : carry q (L - 26) = (q 26 + carry q (L - 27)) / 10 := row_high q L 26 hq (by omega)
    rw [qh26] at he
    omega
  exact nine_nine_next_filter (q 26) (carry B ((L + 1) - 27)) (carry C ((L + 1) - 27))
    (B 26) (C 26) (C 25) q26lower (hq.2.2.1 26 (by omega)) bh27bit ch27bit
    b26 c26 z25 small25 small26

private theorem nine_nine_correlated26_rows
    (u t r q a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huHigh : (u + a) / 10 = 0)
    (htHigh : (t + b) / 10 = 0)
    (hrHigh : (r + c) / 10 = 1)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    (u = 1 ∧ t = 4 ∧ r = 9 ∧ q = 9 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (u = 2 ∧ t = 6 ∧ r = 14 ∧ q = 9 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
    (u = 3 ∧ t = 8 ∧ r = 17 ∧ q = 14 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (u = 3 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (u = 3 ∧ t = 8 ∧ r = 18 ∧ q = 16 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1) := by
  have huCases : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨
      u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases huCases with h | h | h | h | h | h | h | h | h | h <;>
    rcases haCases with haCase | haCase <;>
    rcases hbCases with hbCase | hbCase <;>
    rcases hcCases with hcCase | hcCase <;>
    subst u a b c t r q <;> simp_all

private theorem same_nine_nine_forward26_seven_rows
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hL : 27 ≤ L)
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
    (hRh26 : carry (R U L) (L - 26) = 1) :
    (U 26 = 1 ∧ T U L 26 = 4 ∧ R U L 26 = 9 ∧ Q U L 26 = 9 ∧ carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1) ∨
    (U 26 = 2 ∧ T U L 26 = 6 ∧ R U L 26 = 14 ∧ Q U L 26 = 9 ∧ carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 1 ∧ carry (R U L) (L - 27) = 1) ∨
    (U 26 = 3 ∧ T U L 26 = 8 ∧ R U L 26 = 17 ∧ Q U L 26 = 14 ∧ carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 0) ∨
    (U 26 = 3 ∧ T U L 26 = 8 ∧ R U L 26 = 17 ∧ Q U L 26 = 15 ∧ carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1) ∨
    (U 26 = 3 ∧ T U L 26 = 8 ∧ R U L 26 = 18 ∧ Q U L 26 = 16 ∧ carry U (L - 27) = 1 ∧ carry (T U L) (L - 27) = 1 ∧ carry (R U L) (L - 27) = 0) ∨
    (U 26 = 4 ∧ T U L 26 = 9 ∧ R U L 26 = 9 ∧ Q U L 26 = 9 ∧ carry U (L - 27) = 0 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1) ∨
    (U 26 = 9 ∧ T U L 26 = 9 ∧ R U L 26 = 9 ∧ Q U L 26 = 9 ∧ carry U (L - 27) = 0 ∧ carry (T U L) (L - 27) = 0 ∧ carry (R U L) (L - 27) = 1) := by
  have values := one_nine_nine_future26_four_values (Q U L) L hQ hB hL hcQ hcB hcC hsmall
    hQ20 hQ21 hQ22 hQ23 hQ24 hQ25
  have hUl25 : carry U 25 = 1 := by
    have hb := row_bit U L 24 hU (by omega)
    rw [row_low U 24, hU24]
    omega
  have hUl26 : carry U 26 = 1 := by rw [row_low U 25, hU25, hUl25]
  have hTl25 : carry (T U L) 25 = 1 := by
    have hb := row_bit (T U L) L 24 hT (by omega)
    rw [row_low (T U L) 24, hT24]
    omega
  have hTl26 : carry (T U L) 26 = 1 := by rw [row_low (T U L) 25, hT25, hTl25]
  have hRl24 : carry (R U L) 24 = 0 := by
    have hb := row_bit (R U L) L 23 hR (by omega)
    rw [row_low (R U L) 23, hR23]
    omega
  have hRl25 : carry (R U L) 25 = 0 := by rw [row_low (R U L) 24, hR24, hRl24]
  have hRl26 : carry (R U L) 26 = 0 := by rw [row_low (R U L) 25, hR25, hRl25]
  have eu : (U 26 + carry U (L - 27)) / 10 = 0 := by
    have he : carry U (L - 26) = (U 26 + carry U (L - 27)) / 10 := row_high U L 26 hU (by omega)
    rw [hUh26] at he
    exact he.symm
  have et : (T U L 26 + carry (T U L) (L - 27)) / 10 = 0 := by
    have he : carry (T U L) (L - 26) = (T U L 26 + carry (T U L) (L - 27)) / 10 := row_high (T U L) L 26 hT (by omega)
    rw [hTh26] at he
    exact he.symm
  have er : (R U L 26 + carry (R U L) (L - 27)) / 10 = 1 := by
    have he : carry (R U L) (L - 26) = (R U L 26 + carry (R U L) (L - 27)) / 10 := row_high (R U L) L 26 hR (by omega)
    rw [hRh26] at he
    exact he.symm
  have emitT : T U L 26 = (U 26 + 1) % 10 + (U 26 + carry U (L - 27)) % 10 := by
    simpa only [T, hUl26] using row_ng U L 26 hU (by omega) hcU
  have emitR : R U L 26 = (T U L 26 + 1) % 10 + (T U L 26 + carry (T U L) (L - 27)) % 10 := by
    simpa only [R, hTl26] using row_ng (T U L) L 26 hT (by omega) hcT
  have emitQ : Q U L 26 = R U L 26 % 10 + (R U L 26 + carry (R U L) (L - 27)) % 10 := by
    simpa only [Q, hRl26, Nat.add_zero] using row_ng (R U L) L 26 hR (by omega) hcR
  exact nine_nine_correlated26_rows (U 26) (T U L 26) (R U L 26) (Q U L 26)
    (carry U (L - 27)) (carry (T U L) (L - 27)) (carry (R U L) (L - 27))
    (row_bit U L (L - 27) hU (Nat.sub_le L 27))
    (row_bit (T U L) L (L - 27) hT (Nat.sub_le L 27))
    (row_bit (R U L) L (L - 27) hR (Nat.sub_le L 27)) eu et er emitT emitR emitQ values

theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_forward26_support
    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hL : 3 ≤ L)
    (hcU : carry (columnSum d L) L = 0)
    (hcT : carry (T (columnSum d L) L) L = 0)
    (hcR : carry (R (columnSum d L) L) L = 0)
    (hQ : Q (columnSum d L) L 0 = 11)
    (hg : carry (Q (columnSum d L) L) L = 1)
    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1) = 0)
    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
      (L + 1)) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 7)))
    (hQone : Q (columnSum d L) L 1 = 2)
    (hUthree : columnSum d L 3 = 10) :
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
    (
    (
    (
    (
(
(
    (
(
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ((OuterElevenTenEightSeventeenNineteenSupport.NineteenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 4 →
      OuterElevenTenEightSeventeenTwentySupport.NinePlateau
        (nextColumns (Q (columnSum d L) L) L) (L + 1) ∧
      QFourTwelfthSupport (columnSum d L 10) (columnSum d L 11)
        (Q (columnSum d L) L 11)
        (carry (columnSum d L) (L - 12))
        (carry (T (columnSum d L) L) (L - 12))
        (carry (R (columnSum d L) L) (L - 12)))) ∧
    SeventeenSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 1 ∨ Q (columnSum d L) L 9 = 2) ∧
    Q (columnSum d L) L 9 ≠ 4 ∧
    columnSum d L 10 ≤ columnSum d L 11 + 9) ∧
    TwelveSupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (columnSum d L 10 ≤ columnSum d L 11 + 9 ∧
      columnSum d L 11 ≤ columnSum d L 10 + 1)
    ) ∧
    (columnSum d L 10 = 14 → FourteenTwoColumnPlateau (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → FourteenThirdColumn (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → FourteenFourthColumn (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 12 ∧ Q (columnSum d L) L 14 ≠ 17)
    ) ∧
    (columnSum d L 10 = 14 →
      Q (columnSum d L) L 14 ≠ 11 ∧ Q (columnSum d L) L 14 ≠ 13 ∧
      (columnSum d L 14 = 3 →
        (Q (columnSum d L) L 14 = 14 ∨ Q (columnSum d L) L 14 = 15 ∨
          Q (columnSum d L) L 14 = 16 ∨ Q (columnSum d L) L 14 = 18) ∧
        9 ≤ columnSum d L 15 ∧
        (carry (columnSum d L) (L - 15) = 0 →
          columnSum d L 15 = 9 ∧ T (columnSum d L) L 15 = 18 ∧
          16 ≤ R (columnSum d L) L 15 ∧ R (columnSum d L) L 15 ≤ 17 ∧
          carry (T (columnSum d L) L) (L - 15) = 1 ∧
          carry (R (columnSum d L) L) (L - 15) = 1 ∧
          Q (columnSum d L) L 14 = 14)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      carry (columnSum d L) (L - 15) = 1 ∧
      Q (columnSum d L) L 14 ≠ 14 ∧
      (Q (columnSum d L) L 14 = 15 ∨ Q (columnSum d L) L 14 = 16 ∨
        Q (columnSum d L) L 14 = 18))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      18 ≤ L ∧
      carry (columnSum d L) 15 = 0 ∧
      carry (T (columnSum d L) L) 15 = 0 ∧
      carry (R (columnSum d L) L) 15 = 1 ∧
      columnSum d L 15 ≠ 15 ∧ columnSum d L 15 ≠ 16 ∧
      (Q (columnSum d L) L 14 = 15 →
        10 ≤ columnSum d L 15 ∧ columnSum d L 15 ≤ 12) ∧
      (Q (columnSum d L) L 14 = 16 →
        columnSum d L 15 = 9 ∨ (12 ≤ columnSum d L 15 ∧ columnSum d L 15 ≤ 14)) ∧
      (Q (columnSum d L) L 14 = 18 →
        columnSum d L 15 = 9 ∨ columnSum d L 15 = 14 ∨
          columnSum d L 15 = 17 ∨ columnSum d L 15 = 18) ∧
      (columnSum d L 15 = 9 → T (columnSum d L) L 15 = 9 ∧
        ((Q (columnSum d L) L 14 = 16 ∧ R (columnSum d L) L 15 = 18 ∧
          carry (T (columnSum d L) L) (L - 16) = 0 ∧
          (Q (columnSum d L) L 15 = 17 ∨ Q (columnSum d L) L 15 = 18)) ∨
         (Q (columnSum d L) L 14 = 18 ∧ R (columnSum d L) L 15 = 9 ∧
          carry (T (columnSum d L) L) (L - 16) = 1 ∧
          carry (R (columnSum d L) L) (L - 16) = 1 ∧ Q (columnSum d L) L 15 = 0))) ∧
      (columnSum d L 15 = 9 → 9 ≤ columnSum d L 16) ∧
      (10 ≤ columnSum d L 15 → columnSum d L 16 ≤ columnSum d L 15))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      20 ≤ L ∧
      Q (columnSum d L) L 14 = 18 ∧ Q (columnSum d L) L 15 = 0 ∧
      columnSum d L 16 = 18 ∧ T (columnSum d L) L 16 = 17 ∧
      R (columnSum d L) L 16 = 14 ∧ Q (columnSum d L) L 16 = 9 ∧
      carry (columnSum d L) (L - 17) = 1 ∧
      carry (T (columnSum d L) L) (L - 17) = 0 ∧
      carry (R (columnSum d L) L) (L - 17) = 0 ∧
      carry (Q (columnSum d L) L) (L - 17) = 0 ∧
      columnSum d L 17 = 10 ∧ T (columnSum d L) L 17 = 1 ∧
      R (columnSum d L) L 17 = 3 ∧
      (Q (columnSum d L) L 17 = 7 ∨ Q (columnSum d L) L 17 = 8) ∧
      carry (columnSum d L) (L - 18) = 0 ∧
      carry (T (columnSum d L) L) (L - 18) = 0 ∧
      Q (columnSum d L) L 17 = 7 + carry (R (columnSum d L) L) (L - 18))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      (Q (columnSum d L) L 17 = 7 →
        21 ≤ L ∧ columnSum d L 18 = 1 ∧ T (columnSum d L) L 18 = 4 ∧
        (R (columnSum d L) L 18 = 8 ∨ R (columnSum d L) L 18 = 9) ∧
        (Q (columnSum d L) L 18 = 16 ∨ Q (columnSum d L) L 18 = 17 ∨
          Q (columnSum d L) L 18 = 18) ∧
        carry (columnSum d L) (L - 19) = 1 ∧ 9 ≤ columnSum d L 19) ∧
      (Q (columnSum d L) L 17 = 8 →
        (columnSum d L 18 = 2 ∧ T (columnSum d L) L 18 = 5 ∧
          R (columnSum d L) L 18 = 10 ∧ Q (columnSum d L) L 18 = 1) ∨
        (columnSum d L 18 = 3 ∧ T (columnSum d L) L 18 = 7 ∧
          R (columnSum d L) L 18 = 15 ∧ Q (columnSum d L) L 18 = 10)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      (Q (columnSum d L) L 17 = 7 →
        22 ≤ L ∧ Q (columnSum d L) L 18 ≠ 16 ∧
        SevenNineteenthRows (Q (columnSum d L) L 18)
          (columnSum d L 19) (T (columnSum d L) L 19) (R (columnSum d L) L 19)
          (Q (columnSum d L) L 19) (carry (columnSum d L) (L - 20))
          (carry (T (columnSum d L) L) (L - 20)) (carry (R (columnSum d L) L) (L - 20))) ∧
      (Q (columnSum d L) L 17 = 8 →
        carry (columnSum d L) 19 = 0 ∧ carry (T (columnSum d L) L) 19 = 0 ∧
        carry (R (columnSum d L) L) 19 = 1 ∧
        (columnSum d L 18 = 2 →
          2 ≤ columnSum d L 19 ∧ columnSum d L 19 ≤ 4 ∧
          carry (columnSum d L) (L - 19) = 0 ∧
          carry (T (columnSum d L) L) (L - 19) = 0 ∧
          carry (R (columnSum d L) L) (L - 19) = 1) ∧
        (columnSum d L 18 = 3 →
          4 ≤ columnSum d L 19 ∧ columnSum d L 19 ≤ 7 ∧
          carry (columnSum d L) (L - 19) = 0 ∧
          carry (T (columnSum d L) L) (L - 19) = 1 ∧
          carry (R (columnSum d L) L) (L - 19) = 0)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      23 ≤ L ∧ columnSum d L 20 ≠ 10 ∧
      (columnSum d L 20 = 9 ∨
        (11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 ≠ 9 ∧
      11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 14)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 ≠ 14 ∧
      11 ≤ columnSum d L 20 ∧ columnSum d L 20 ≤ 13)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      TwentiethMiddleRows
        (columnSum d L 20) (Q (columnSum d L) L 19) (Q (columnSum d L) L 20)
        (carry (columnSum d L) (L - 21))
        (carry (T (columnSum d L) L) (L - 21))
        (carry (R (columnSum d L) L) (L - 21)) ∧
      (columnSum d L 20 = 11 → 2 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 11) ∧
      (columnSum d L 20 = 12 → 2 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 12) ∧
      (columnSum d L 20 = 13 → Q (columnSum d L) L 20 = 6 →
        columnSum d L 21 = 3 ∧ T (columnSum d L) L 21 = 7 ∧
        R (columnSum d L) L 21 = 15 ∧ Q (columnSum d L) L 21 = 12 ∧
        carry (columnSum d L) (L - 22) = 0 ∧
        carry (T (columnSum d L) L) (L - 22) = 1 ∧
        carry (R (columnSum d L) L) (L - 22) = 1) ∧
      (columnSum d L 20 = 13 → Q (columnSum d L) L 20 = 10 →
        11 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 13))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 → columnSum d L 15 = 9 →
      Q (columnSum d L) L 17 = 7 → Q (columnSum d L) L 18 = 17 →
      columnSum d L 20 = 11 → Q (columnSum d L) L 20 = 12 →
      (columnSum d L 21 = 7 ∨ columnSum d L 21 = 8) ∧
      ElevenTwelveNextRows
        (columnSum d L 21)
        (T (columnSum d L) L 21)
        (R (columnSum d L) L 21)
        (Q (columnSum d L) L 21)
        (carry (columnSum d L) (L - 22))
        (carry (T (columnSum d L) L) (L - 22))
        (carry (R (columnSum d L) L) (L - 22)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 →
      26 ≤ L ∧
      ElevenTwelveRefinedRows (columnSum d L 21) (Q (columnSum d L) L 21)
        (columnSum d L 22) ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 →
      Q (columnSum d L) L 21 = 10 →
      columnSum d L 21 = 8 ∧ columnSum d L 22 = 6 ∧
      carry (columnSum d L) (L - 23) = 1 ∧ T (columnSum d L) L 22 = 13 ∧
      ((R (columnSum d L) L 22 = 7 ∧ Q (columnSum d L) L 22 = 15 ∧
          carry (T (columnSum d L) L) (L - 23) = 0 ∧
          carry (R (columnSum d L) L) (L - 23) = 0) ∨
       (R (columnSum d L) L 22 = 8 ∧ Q (columnSum d L) L 22 = 17 ∧
          carry (T (columnSum d L) L) (L - 23) = 1 ∧
          carry (R (columnSum d L) L) (L - 23) = 0) ∨
       (R (columnSum d L) L 22 = 8 ∧ Q (columnSum d L) L 22 = 18 ∧
          carry (T (columnSum d L) L) (L - 23) = 1 ∧
          carry (R (columnSum d L) L) (L - 23) = 1)) ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1) ∧
        (columnSum a V 0 = 9 ∧ columnSum p W 0 = 10 ∧
        columnSum a V 21 = 6 ∧ columnSum p W 21 = 16 ∧
        columnSum p W 22 = 9 ∧ carry (columnSum p W) (W - 22) = 0 ∧
        carry (columnSum p W) 23 = 1 ∧ carry (columnSum p W) (W - 23) = 0 ∧
        columnSum a V 22 = 3 + 9 * carry (columnSum a V) (V - 22) ∧
        carry (columnSum a V) 23 = carry (columnSum a V) (V - 22) ∧
        columnSum p W 23 ≤ 9 ∧
        columnSum d L 23 = (columnSum p W 23 + 1) % 10 + 9 ∧
        9 ≤ columnSum d L 23))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 ≠ 15 ∧
      (R (columnSum d L) L 22 = 8 ∧
        carry (T (columnSum d L) L) (L - 23) = 1 ∧
        ((Q (columnSum d L) L 22 = 17 ∧ carry (R (columnSum d L) L) (L - 23) = 0) ∨
         (Q (columnSum d L) L 22 = 18 ∧ carry (R (columnSum d L) L) (L - 23) = 1))) ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1) ∧
        (columnSum a V 0 = 9 ∧ columnSum p W 0 = 10 ∧
        columnSum a V 21 = 6 ∧ columnSum p W 21 = 16 ∧
        columnSum p W 22 = 9 ∧ carry (columnSum p W) (W - 22) = 0 ∧
        carry (columnSum p W) 23 = 1 ∧ carry (columnSum p W) (W - 23) = 0 ∧
        columnSum a V 22 = 3 + 9 * carry (columnSum a V) (V - 22) ∧
        carry (columnSum a V) 23 = carry (columnSum a V) (V - 22) ∧
        columnSum p W 23 ≤ 9 ∧
        columnSum d L 23 = (columnSum p W 23 + 1) % 10 + 9 ∧
        9 ≤ columnSum d L 23) ∧
        2 ≤ columnSum p W 23)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      columnSum d L 23 ≠ 14 ∧ Q (columnSum d L) L 23 ≠ 3 ∧
      Q (columnSum d L) L 23 ≠ 4 ∧ Q (columnSum d L) L 23 ≠ 13 ∧
      Q (columnSum d L) L 23 ≠ 18)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1) ∧
        (columnSum a V 0 = 9 ∧ columnSum p W 0 = 10 ∧
        columnSum a V 21 = 6 ∧ columnSum p W 21 = 16 ∧
        columnSum p W 22 = 9 ∧ carry (columnSum p W) (W - 22) = 0 ∧
        carry (columnSum p W) 23 = 1 ∧ carry (columnSum p W) (W - 23) = 0 ∧
        columnSum a V 22 = 3 + 9 * carry (columnSum a V) (V - 22) ∧
        carry (columnSum a V) 23 = carry (columnSum a V) (V - 22) ∧
        columnSum p W 23 ≤ 9 ∧
        columnSum d L 23 = (columnSum p W 23 + 1) % 10 + 9 ∧
        9 ≤ columnSum d L 23) ∧
        2 ≤ columnSum p W 23 ∧
        ((columnSum p W 23 = 9 ∧ columnSum d L 23 = 9 ∧ T (columnSum d L) L 23 = 9 ∧ R (columnSum d L) L 23 = 0 ∧ Q (columnSum d L) L 23 = 1 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 10 ∧ R (columnSum d L) L 23 = 1 ∧ Q (columnSum d L) L 23 = 2 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 6 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 7 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 4 ∧ Q (columnSum d L) L 23 = 8 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 10 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 11 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 6 ∧ Q (columnSum d L) L 23 = 12 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 7 ∧ Q (columnSum d L) L 23 = 15 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 16 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 17 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1)))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (
        (Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1) ∧
        (columnSum a V 0 = 9 ∧ columnSum p W 0 = 10 ∧
        columnSum a V 21 = 6 ∧ columnSum p W 21 = 16 ∧
        columnSum p W 22 = 9 ∧ carry (columnSum p W) (W - 22) = 0 ∧
        carry (columnSum p W) 23 = 1 ∧ carry (columnSum p W) (W - 23) = 0 ∧
        columnSum a V 22 = 3 + 9 * carry (columnSum a V) (V - 22) ∧
        carry (columnSum a V) 23 = carry (columnSum a V) (V - 22) ∧
        columnSum p W 23 ≤ 9 ∧
        columnSum d L 23 = (columnSum p W 23 + 1) % 10 + 9 ∧
        9 ≤ columnSum d L 23) ∧
        2 ≤ columnSum p W 23 ∧
        ((columnSum p W 23 = 9 ∧ columnSum d L 23 = 9 ∧ T (columnSum d L) L 23 = 9 ∧ R (columnSum d L) L 23 = 0 ∧ Q (columnSum d L) L 23 = 1 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 10 ∧ R (columnSum d L) L 23 = 1 ∧ Q (columnSum d L) L 23 = 2 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 6 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 7 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 4 ∧ Q (columnSum d L) L 23 = 8 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 10 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 11 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 6 ∧ Q (columnSum d L) L 23 = 12 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 7 ∧ Q (columnSum d L) L 23 = 15 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 16 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 17 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1))
        ) ∧
        (Q (columnSum d L) L 23 = 1 →
    25 ≤ V ∧ 27 ≤ L ∧
    (columnSum a V) 23 = 6 + 9 * carry (columnSum a V) (V - 23) ∧
    carry (columnSum a V) 24 = carry (columnSum a V) (V - 23) ∧
    carry (columnSum p W) 24 = 1 ∧ carry (columnSum p W) (W - 24) = 0 ∧
    (((columnSum p W) 24 = 7 ∧ (columnSum d L) 24 = 17 ∧ T (columnSum d L) L 24 = 14 ∧ R (columnSum d L) L 24 = 9 ∧ Q (columnSum d L) L 24 = 9 ∧
      carry (columnSum d L) (L - 25) = 0 ∧ carry (T (columnSum d L) L) (L - 25) = 0 ∧ carry (R (columnSum d L) L) (L - 25) = 1) ∨
     ((columnSum p W) 24 = 8 ∧ (columnSum d L) 24 = 18 ∧ T (columnSum d L) L 24 = 16 ∧ R (columnSum d L) L 24 = 14 ∧ Q (columnSum d L) L 24 = 8 ∧
      carry (columnSum d L) (L - 25) = 0 ∧ carry (T (columnSum d L) L) (L - 25) = 1 ∧ carry (R (columnSum d L) L) (L - 25) = 0) ∨
     ((columnSum p W) 24 = 8 ∧ (columnSum d L) 24 = 18 ∧ T (columnSum d L) L 24 = 16 ∧ R (columnSum d L) L 24 = 14 ∧ Q (columnSum d L) L 24 = 9 ∧
      carry (columnSum d L) (L - 25) = 0 ∧ carry (T (columnSum d L) L) (L - 25) = 1 ∧ carry (R (columnSum d L) L) (L - 25) = 1))))
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 3 →
      columnSum d L 15 = 9 → Q (columnSum d L) L 17 = 7 →
      Q (columnSum d L) L 18 = 17 → columnSum d L 20 = 11 →
      Q (columnSum d L) L 20 = 12 → Q (columnSum d L) L 21 = 10 →
      Q (columnSum d L) L 22 = 17 →
      Q (columnSum d L) L 23 ≠ 5 ∧ Q (columnSum d L) L 23 ≠ 9 ∧
      Q (columnSum d L) L 23 ≠ 14 ∧
      ∃ (a p : Nat → Nat) (V W : Nat),
        (
        (
        (Canonical (orbit 196 (t - 2)) a V ∧
        Canonical (orbit 196 (t - 1)) p W ∧
        24 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
        carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
        (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
        (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
        columnSum a V 20 = 9 ∧ carry (columnSum a V) 21 = 1 ∧
        carry (columnSum a V) (V - 21) = 0 ∧
        columnSum a V 21 + 2 = columnSum d L 21 ∧
        columnSum p W 20 = 1 ∧ columnSum p W 21 = columnSum d L 21 + 8 ∧
        carry (columnSum a V) 22 = 0 ∧ carry (columnSum p W) 22 = 1) ∧
        (columnSum a V 0 = 9 ∧ columnSum p W 0 = 10 ∧
        columnSum a V 21 = 6 ∧ columnSum p W 21 = 16 ∧
        columnSum p W 22 = 9 ∧ carry (columnSum p W) (W - 22) = 0 ∧
        carry (columnSum p W) 23 = 1 ∧ carry (columnSum p W) (W - 23) = 0 ∧
        columnSum a V 22 = 3 + 9 * carry (columnSum a V) (V - 22) ∧
        carry (columnSum a V) 23 = carry (columnSum a V) (V - 22) ∧
        columnSum p W 23 ≤ 9 ∧
        columnSum d L 23 = (columnSum p W 23 + 1) % 10 + 9 ∧
        9 ≤ columnSum d L 23) ∧
        2 ≤ columnSum p W 23 ∧
        ((columnSum p W 23 = 9 ∧ columnSum d L 23 = 9 ∧ T (columnSum d L) L 23 = 9 ∧ R (columnSum d L) L 23 = 0 ∧ Q (columnSum d L) L 23 = 1 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 10 ∧ R (columnSum d L) L 23 = 1 ∧ Q (columnSum d L) L 23 = 2 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 6 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 3 ∧ Q (columnSum d L) L 23 = 7 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 5 ∧ columnSum d L 23 = 15 ∧ T (columnSum d L) L 23 = 11 ∧ R (columnSum d L) L 23 = 4 ∧ Q (columnSum d L) L 23 = 8 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 10 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 5 ∧ Q (columnSum d L) L 23 = 11 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 12 ∧ R (columnSum d L) L 23 = 6 ∧ Q (columnSum d L) L 23 = 12 ∧ carry (columnSum d L) (L - 24) = 0 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 7 ∧ Q (columnSum d L) L 23 = 15 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 0 ∧ carry (R (columnSum d L) L) (L - 24) = 1) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 16 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 0) ∨
        (columnSum p W 23 = 6 ∧ columnSum d L 23 = 16 ∧ T (columnSum d L) L 23 = 13 ∧ R (columnSum d L) L 23 = 8 ∧ Q (columnSum d L) L 23 = 17 ∧ carry (columnSum d L) (L - 24) = 1 ∧ carry (T (columnSum d L) L) (L - 24) = 1 ∧ carry (R (columnSum d L) L) (L - 24) = 1))
        ) ∧
        (Q (columnSum d L) L 23 = 1 →
    25 ≤ V ∧ 27 ≤ L ∧
    (columnSum a V) 23 = 6 + 9 * carry (columnSum a V) (V - 23) ∧
    carry (columnSum a V) 24 = carry (columnSum a V) (V - 23) ∧
    carry (columnSum p W) 24 = 1 ∧ carry (columnSum p W) (W - 24) = 0 ∧
    (((columnSum p W) 24 = 7 ∧ (columnSum d L) 24 = 17 ∧ T (columnSum d L) L 24 = 14 ∧ R (columnSum d L) L 24 = 9 ∧ Q (columnSum d L) L 24 = 9 ∧
      carry (columnSum d L) (L - 25) = 0 ∧ carry (T (columnSum d L) L) (L - 25) = 0 ∧ carry (R (columnSum d L) L) (L - 25) = 1) ∨
     ((columnSum p W) 24 = 8 ∧ (columnSum d L) 24 = 18 ∧ T (columnSum d L) L 24 = 16 ∧ R (columnSum d L) L 24 = 14 ∧ Q (columnSum d L) L 24 = 8 ∧
      carry (columnSum d L) (L - 25) = 0 ∧ carry (T (columnSum d L) L) (L - 25) = 1 ∧ carry (R (columnSum d L) L) (L - 25) = 0) ∨
     ((columnSum p W) 24 = 8 ∧ (columnSum d L) 24 = 18 ∧ T (columnSum d L) L 24 = 16 ∧ R (columnSum d L) L 24 = 14 ∧ Q (columnSum d L) L 24 = 9 ∧
      carry (columnSum d L) (L - 25) = 0 ∧ carry (T (columnSum d L) L) (L - 25) = 1 ∧ carry (R (columnSum d L) L) (L - 25) = 1)))
        ) ∧
        (Q (columnSum d L) L 23 = 1 →
          (
   26 ≤ V ∧ 28 ≤ L ∧
    (columnSum a V) 24 = (columnSum p W) 24 - 6 + 9 * carry (columnSum a V) (V - 24) ∧
    carry (columnSum a V) 25 = carry (columnSum a V) (V - 24) ∧ carry (columnSum p W) 25 = 0 ∧
    (((columnSum p W) 24 = 7 ∧ ((columnSum p W) 25 = 2 ∨ (columnSum p W) 25 = 11) ∧
      (columnSum d L) 25 = 9 ∧ T (columnSum d L) L 25 = 9 ∧ R (columnSum d L) L 25 = 9 ∧ Q (columnSum d L) L 25 = 9 ∧
      carry (columnSum d L) (L - 26) = 0 ∧ carry (T (columnSum d L) L) (L - 26) = 0 ∧ carry (R (columnSum d L) L) (L - 26) = 1) ∨
     ((columnSum p W) 24 = 8 ∧ ((columnSum p W) 25 = 1 ∨ (columnSum p W) 25 = 10) ∧
      (columnSum d L) 25 = 9 ∧ T (columnSum d L) L 25 = 9 ∧ R (columnSum d L) L 25 = 0 ∧ Q (columnSum d L) L 25 = 1 + carry (R (columnSum d L) L) (L - 26) ∧
      carry (columnSum d L) (L - 26) = 0 ∧ carry (T (columnSum d L) L) (L - 26) = 1 ∧ carry (R (columnSum d L) L) (L - 25) = 0))
          ) ∧
          (Q (columnSum d L) L 24 = 9 → Q (columnSum d L) L 25 = 9 →
            carry (Q (columnSum d L) L) (L - 25) = 1 ∧
            carry (Q (columnSum d L) L) (L - 26) = 1 ∧
            (
   ((columnSum d L) 26 = 1 ∧ T (columnSum d L) L 26 = 4 ∧ R (columnSum d L) L 26 = 9 ∧ Q (columnSum d L) L 26 = 9 ∧ carry (columnSum d L) (L - 27) = 1 ∧ carry (T (columnSum d L) L) (L - 27) = 0 ∧ carry (R (columnSum d L) L) (L - 27) = 1) ∨
    ((columnSum d L) 26 = 2 ∧ T (columnSum d L) L 26 = 6 ∧ R (columnSum d L) L 26 = 14 ∧ Q (columnSum d L) L 26 = 9 ∧ carry (columnSum d L) (L - 27) = 1 ∧ carry (T (columnSum d L) L) (L - 27) = 1 ∧ carry (R (columnSum d L) L) (L - 27) = 1) ∨
    ((columnSum d L) 26 = 3 ∧ T (columnSum d L) L 26 = 8 ∧ R (columnSum d L) L 26 = 17 ∧ Q (columnSum d L) L 26 = 14 ∧ carry (columnSum d L) (L - 27) = 1 ∧ carry (T (columnSum d L) L) (L - 27) = 0 ∧ carry (R (columnSum d L) L) (L - 27) = 0) ∨
    ((columnSum d L) 26 = 3 ∧ T (columnSum d L) L 26 = 8 ∧ R (columnSum d L) L 26 = 17 ∧ Q (columnSum d L) L 26 = 15 ∧ carry (columnSum d L) (L - 27) = 1 ∧ carry (T (columnSum d L) L) (L - 27) = 0 ∧ carry (R (columnSum d L) L) (L - 27) = 1) ∨
    ((columnSum d L) 26 = 3 ∧ T (columnSum d L) L 26 = 8 ∧ R (columnSum d L) L 26 = 18 ∧ Q (columnSum d L) L 26 = 16 ∧ carry (columnSum d L) (L - 27) = 1 ∧ carry (T (columnSum d L) L) (L - 27) = 1 ∧ carry (R (columnSum d L) L) (L - 27) = 0) ∨
    ((columnSum d L) 26 = 4 ∧ T (columnSum d L) L 26 = 9 ∧ R (columnSum d L) L 26 = 9 ∧ Q (columnSum d L) L 26 = 9 ∧ carry (columnSum d L) (L - 27) = 0 ∧ carry (T (columnSum d L) L) (L - 27) = 0 ∧ carry (R (columnSum d L) L) (L - 27) = 1) ∨
    ((columnSum d L) 26 = 9 ∧ T (columnSum d L) L 26 = 9 ∧ R (columnSum d L) L 26 = 9 ∧ Q (columnSum d L) L 26 = 9 ∧ carry (columnSum d L) (L - 27) = 0 ∧ carry (T (columnSum d L) L) (L - 27) = 0 ∧ carry (R (columnSum d L) L) (L - 27) = 1)
            )))) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrevious :=
    P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneColumn24Support.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_column24_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrevious, ?_⟩
  intro hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten hQ22seventeen
  have hExisting := hPrevious.2 hUten hU14 hU15 hQ17seven hQ18seventeen
    hU20eleven hQ20twelve hQ21ten hQ22seventeen
  clear hPrevious
  obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hBody⟩ := hExisting
  refine ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hBody, ?_⟩
  intro hQ23one
  have hOld := hBody.1
  have h24 := hBody.2 hQ23one
  have hFrame := hOld.1
  have hA0 := hOld.2.1.1
  have hRows23 := hOld.2.2.2
  obtain ⟨ha, hp, _, hWV, hLW, hGrowA, hGrowP, hAP, hPU, _⟩ := hFrame
  obtain ⟨hV25, hL27, hA23, hAl24, hPl24, _, hRows24⟩ := h24
  have hR23 : R (columnSum d L) L 23 = 0 := by
    rcases hRows23 with hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow | hRow
    · exact hRow.2.2.2.1
    · exact False.elim ((by decide : (2 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (6 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (7 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (8 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (10 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (11 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (12 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (15 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (16 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
    · exact False.elim ((by decide : (17 : Nat) ≠ 1)
        (hRow.2.2.2.2.1.symm.trans hQ23one))
  have hA : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
  have hP : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  have hUad : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hTad : Admissible L (T (columnSum d L) L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hUad
  have hRad : Admissible L (R (columnSum d L) L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hTad
  have hQad : Admissible L (Q (columnSum d L) L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R (columnSum d L) L) L hRad
  have h25 := same_one_correlated25 (columnSum a V) (columnSum p W) (columnSum d L)
    V W L hA hP hUad hTad hRad hV25 hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA23 hAl24 hPl24 hcU hcT hcR hR23 hRows24
  refine ⟨h25, ?_⟩
  intro hQ24nine hQ25nine
  have hRows25 := h25.2.2.2.2.2
  have hOne25 : columnSum p W 24 = 7 ∧
      (columnSum p W 25 = 2 ∨ columnSum p W 25 = 11) ∧
      columnSum d L 25 = 9 ∧ T (columnSum d L) L 25 = 9 ∧
      R (columnSum d L) L 25 = 9 ∧ Q (columnSum d L) L 25 = 9 ∧
      carry (columnSum d L) (L - 26) = 0 ∧
      carry (T (columnSum d L) L) (L - 26) = 0 ∧
      carry (R (columnSum d L) L) (L - 26) = 1 := by
    rcases hRows25 with hFirst | hOther
    · exact hFirst
    · have hBit := row_bit (R (columnSum d L) L) L (L - 26) hRad (Nat.sub_le L 26)
      have hSmall : 1 + carry (R (columnSum d L) L) (L - 26) ≤ 2 :=
        Nat.add_le_add_left hBit 1
      have hBad : 9 = 1 + carry (R (columnSum d L) L) (L - 26) :=
        hQ25nine.symm.trans hOther.2.2.2.2.2.1
      have hNineSmall : (9 : Nat) ≤ 2 := hBad.symm ▸ hSmall
      exact False.elim ((by decide : ¬ (9 : Nat) ≤ 2) hNineSmall)
  obtain ⟨hP24seven, _, hU25, hT25, hR25, _, hUh26, hTh26, hRh26⟩ := hOne25
  have hOne24 : columnSum d L 24 = 17 ∧
      T (columnSum d L) L 24 = 14 ∧ R (columnSum d L) L 24 = 9 := by
    rcases hRows24 with hRow | hRow | hRow
    · exact ⟨hRow.2.1, hRow.2.2.1, hRow.2.2.2.1⟩
    · exact False.elim ((by decide : (8 : Nat) ≠ 7) (hRow.1.symm.trans hP24seven))
    · exact False.elim ((by decide : (8 : Nat) ≠ 7) (hRow.1.symm.trans hP24seven))
  obtain ⟨hB, hsmall⟩ :=
    actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hFuture := one_nine_nine_future25_forced_carries (Q (columnSum d L) L) L
    hQad hB (Nat.le_trans (by decide : (26 : Nat) ≤ 27) hL27) hg h0 h1 hsmall
    hQ20twelve hQ21ten hQ22seventeen hQ23one hQ24nine hQ25nine
  refine ⟨hFuture.1, hFuture.2, ?_⟩
  exact same_nine_nine_forward26_seven_rows (columnSum d L) L
    hUad hTad hRad hQad hB hL27 hcU hcT hcR hg h0 h1 hsmall
    hQ20twelve hQ21ten hQ22seventeen hQ23one hQ24nine hQ25nine
    hOne24.1 hOne24.2.1 hR23 hOne24.2.2 hU25 hT25 hR25 hUh26 hTh26 hRh26

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_forward26_support
end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneForward26Support
