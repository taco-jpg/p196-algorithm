import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion

/-!
SOURCE_ONLY_UNCOMPILED actual196 consumer. Its thirteen scalar lemmas, actual successor-row theorem,
same-predecessor theorem and combined SAME-history theorem have each passed compilation,
official replay and an imported literal-type/axiom audit. The full original196 consumer and
its exact application to the existing parent definitions still require native verification.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenColumn24Exclusion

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveForward

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined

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

private theorem same_ancestor24_bounds
    (p z e f v : Nat) (hpLo : 4 ≤ p) (hpHi : p ≤ 9)
    (he : e ≤ 1) (hf : f ≤ 1)
    (hv : v = (z + e) % 10 + (p - 3 + 9 * e + f) % 10) :
    p ≤ v + 4 ∧ v ≤ p + 7 := by
  have hz : (z + e) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  rcases hE with hE | hE <;> rcases hF with hF | hF <;>
    subst e f <;> omega

private theorem same_ancestor24_output_bounds
    (p v k n u : Nat) (hpLo : 5 ≤ p) (hpHi : p ≤ 8)
    (hvLo : p ≤ v + 4) (hvHi : v ≤ p + 7)
    (hk : k ≤ 1) (hn : n ≤ 1)
    (hHigh : k = (v + n) / 10)
    (hu : u = v % 10 + (p + k) % 10) :
    p + 1 ≤ u ∧ u ≤ p + 10 := by
  have hSmall : p + k < 10 := by
    have hSum : p + k ≤ 8 + 1 := Nat.add_le_add hpHi hk
    omega
  rw [Nat.mod_eq_of_lt hSmall] at hu
  have hVL : 1 ≤ v := by omega
  have hVH : v ≤ 15 := by omega
  omega

private theorem forward_upper_fourteen_impossible
    (u t r a b c : Nat) (hu : u ≤ 14)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 1 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 1 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 1 = (r + c) / 10) : False := by
  have hU : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hU with hU | hU | hU | hU | hU | hU <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst u a b c <;> subst t r <;> omega

private theorem forward_low_low_high
    (u t r q a b c : Nat) (hu : 6 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 0 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 1 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ a = 0 ∧ b = 0 ∧ c = 1 := by
  have hU : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hU with hU | hU | hU | hU <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst u a b c <;> subst t r q <;> omega

private theorem forward_low_high_low
    (u t r q a b c : Nat) (hu : 6 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 1 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 0 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    q = 0 ∨ q = 1 ∨ (14 ≤ q ∧ q ≤ 18) := by
  have hU : u = 6 ∨ u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hU with hU | hU | hU | hU <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst u a b c <;> subst t r q <;> omega

private theorem forward_low_high_high
    (u t r q a b c : Nat) (hu : 7 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 1 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 1 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    2 ≤ q ∧ q ≤ 17 := by
  have hU : u = 7 ∨ u = 8 ∨ u = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hU with hU | hU | hU <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst u a b c <;> subst t r q <;> omega

private theorem forward_low_low_low
    (u t r q a b c : Nat) (hu : 8 ≤ u)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 0 = (u + a) / 10)
    (ht : t = (u + 1) % 10 + (u + a) % 10)
    (hT : 0 = (t + b) / 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hR : 0 = (r + c) / 10)
    (hq : q = r % 10 + (r + c) % 10) :
    u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 18 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have hU : u = 8 ∨ u = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hU with hU | hU <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst u a b c <;> subst t r q <;> omega

private theorem future_twelve_lower_three_impossible
    (b c23 c24 e f : Nat)
    (hbLo : 3 ≤ b) (hbHi : b ≤ 18) (he : e ≤ 1) (hf : f ≤ 1)
    (hc23 : c23 = 12 % 10 + (12 + (b + e) / 10) % 10)
    (hc24 : c24 = (b + 1) % 10 + (b + e) % 10)
    (hd23 : (c23 + 1) % 10 + (c23 + (c24 + f) / 10) % 10 ≤ 9)
    (hd24 : (c24 + (c23 + 1) / 10) % 10 + (c24 + f) % 10 ≤ 9) :
    False := by
  have hB : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 := by omega
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  rcases hB with hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB | hB <;>
    rcases hE with hE | hE <;>
    rcases hF with hF | hF <;>
    subst b e f <;> subst c23 c24 <;> omega

private theorem future_three_nine_impossible
    (d e f b c : Nat) (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (hb : b = 9 + (3 + (9 + d) / 10) % 10)
    (hc : c = (b + 1) % 10 + (b + e) % 10)
    (hsmall : c % 10 + (c + f) % 10 ≤ 9) : False := by
  have hD : d = 0 ∨ d = 1 := by omega
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  rcases hD with hD | hD <;>
    rcases hE with hE | hE <;>
    rcases hF with hF | hF <;>
    subst d e f <;> subst b c <;> omega

private theorem future_eighteen_eighteen_impossible
    (d e f b c23 c24 : Nat) (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (hb : b = (18 + 1) % 10 + (18 + (18 + d) / 10) % 10)
    (hc23 : c23 = 17 % 10 + (17 + (b + e) / 10) % 10)
    (hc24 : c24 = (b + 1) % 10 + (b + e) % 10)
    (hsmall : (c23 + 1) % 10 +
      (c23 + (c24 + f) / 10) % 10 ≤ 9) : False := by
  have hD : d = 0 ∨ d = 1 := by omega
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  rcases hD with hD | hD <;>
    rcases hE with hE | hE <;>
    rcases hF with hF | hF <;>
    subst d e f <;> subst b c23 c24 <;> omega

private theorem targeted23_rows
    (p u t r q a b c : Nat)
    (hpLo : 2 ≤ p) (hpHi : p ≤ 9)
    (hu : u = (p + 1) % 10 + 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (_hU : 1 = (u + a) / 10)
    (hT : 1 = (t + b) / 10)
    (hR : 0 = (r + c) / 10)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10) (hNotZero : q ≠ 0) :
    (u = 14 → p = 4 ∧ t = 9 ∧ r = 0 ∧ q = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∧
    (q = 3 → p = 5 ∧ u = 15 ∧ t = 10 ∧ r = 1 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∧
    (q = 4 → p = 5 ∧ u = 15 ∧ t = 10 ∧ r = 2 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∧
    (q = 13 → p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 6 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∧
    (q = 18 → p = 7 ∧ u = 17 ∧ t = 14 ∧ r = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) := by
  have hP : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hP with hP | hP | hP | hP | hP | hP | hP | hP <;>
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst p a b c <;> subst u t r q <;> omega

private theorem future_four_b24_lower
    (q d b : Nat) (hd : d ≤ 1)
    (hq : q = 0 ∨ q = 1 ∨ (14 ≤ q ∧ q ≤ 18))
    (hb : b = q % 10 + (4 + (q + d) / 10) % 10) :
    3 ≤ b := by
  rcases hq with hq | hq | hq
  · subst q
    omega
  · subst q
    omega
  · omega

private theorem future_thirteen_b24_lower
    (q d b : Nat) (hd : d ≤ 1)
    (hqLo : 2 ≤ q) (hqHi : q ≤ 17)
    (hb : b = (q + 1) % 10 + (13 + (q + d) / 10) % 10) :
    3 ≤ b := by
  have hCut : (q + d) / 10 ≤ 1 := by omega
  have hMod : (13 + (q + d) / 10) % 10 = 3 + (q + d) / 10 := by omega
  rw [hMod] at hb
  omega

private theorem seventeen_future24_exclusions
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 25 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h18 : q 18 = 17) (h19 : q 19 = 16)
    (h20 : q 20 = 12) (h21 : q 21 = 10) (h22 : q 22 = 17) :
    q 23 ≠ 0 ∧
    (q 23 = 3 → q 24 ≠ 9) ∧
    (q 23 = 4 → ¬ (q 24 = 0 ∨ q 24 = 1 ∨ (14 ≤ q 24 ∧ q 24 ≤ 18))) ∧
    (q 23 = 13 → ¬ (2 ≤ q 24 ∧ q 24 ≤ 17)) ∧
    (q 23 = 18 → q 24 ≠ 18) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hB0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have ql18bit := row_bit q L 18 hq (by omega)
  have ql19 : carry q 19 = 1 := by
    rw [row_low q 18, h18]
    omega
  have ql20 : carry q 20 = 1 := by
    rw [row_low q 19, h19, ql19]
  have qh20bit := row_bit q L (L - 20) hq (Nat.sub_le L 20)
  have qh19 : carry q (L - 19) = 1 := by
    have he : carry q (L - 19) =
        (q 19 + carry q (L - 20)) / 10 :=
      row_high q L 19 hq (by omega)
    rw [h19] at he
    omega
  have b19 : B 19 = 15 := by
    have he : B 19 = (q 19 + carry q 19) % 10 +
        (q 18 + carry q (L - 19)) % 10 :=
      row_grow q L 18 hq (by omega) hg
    rw [h19, ql19, h18, qh19] at he
    exact he
  have bl19bit := row_bit B (L + 1) 19 hB (by omega)
  have bh20bit := row_bit B (L + 1) ((L + 1) - 20) hB
    (Nat.sub_le (L + 1) 20)
  have bl20 : carry B 20 = 1 := by
    rw [row_low B 19, b19]
    omega
  have ec19 : C 19 = 10 + carry B 19 +
      carry B ((L + 1) - 20) := by
    have he : C 19 = (B 19 + carry B 19) % 10 +
        (B 19 + carry B ((L + 1) - 20)) % 10 :=
      row_ng B (L + 1) 19 hB (by omega) hB0
    rw [b19] at he
    omega
  have cl19bit := row_bit C (L + 1) 19 hC (by omega)
  have cl20 : carry C 20 = 1 := by
    rw [row_low C 19, ec19]
    omega
  have qbit : ∀ i, carry q (L - i) ≤ 1 := by
    intro i
    exact row_bit q L (L - i) hq (Nat.sub_le L i)
  have bbit : ∀ i, carry B ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit B (L + 1) ((L + 1) - i) hB (Nat.sub_le (L + 1) i)
  have cbit : ∀ i, carry C ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit C (L + 1) ((L + 1) - i) hC (Nat.sub_le (L + 1) i)
  have qh20 : carry q (L - 20) = 1 := by
    have hr := row_high q L 20 hq (by omega)
    have hb := qbit 21
    rw [h20] at hr
    omega
  have eb20 : B 20 = (q 20 + 1) % 10 + (q 19 + carry q (L - 20)) % 10 := by
    simpa only [ql20] using row_grow q L 19 hq (by omega) hg
  have b20 : B 20 = 10 := by
    rw [h20, h19, qh20] at eb20
    exact eb20
  have ql21 : carry q 21 = 1 := by
    rw [row_low q 20, h20, ql20]
  have bl21 : carry B 21 = 1 := by
    rw [row_low B 20, b20, bl20]
  have c20 : C 20 = 1 + carry B ((L + 1) - 21) := by
    have he : C 20 = (B 20 + 1) % 10 +
        (B 20 + carry B ((L + 1) - 21)) % 10 := by
      simpa only [bl20] using row_ng B (L + 1) 20 hB (by omega) hB0
    have hb := bbit 21
    rw [b20] at he
    omega
  have cl21 : carry C 21 = 0 := by
    have hb := bbit 21
    rw [row_low C 20, c20, cl20]
    omega
  have qh22 : carry q (L - 22) = (q 22 + carry q (L - 23)) / 10 :=
    row_high q L 22 hq (by omega)
  have qh21 : carry q (L - 21) =
      (q 21 + (q 22 + carry q (L - 23)) / 10) / 10 := by
    have he := row_high q L 21 hq (by omega)
    rw [qh22] at he
    exact he
  have ql22 : carry q 22 = (q 21 + 1) / 10 := by
    rw [row_low q 21, ql21]
  have bl22 : carry B 22 = (B 21 + 1) / 10 := by
    rw [row_low B 21, bl21]
  have cl22 : carry C 22 = C 21 / 10 := by
    rw [row_low C 21, cl21, Nat.add_zero]
  have bh22 : carry B ((L + 1) - 22) =
      (B 22 + carry B ((L + 1) - 23)) / 10 :=
    row_high B (L + 1) 22 hB (by omega)
  have ch22 : carry C ((L + 1) - 22) =
      (C 22 + carry C ((L + 1) - 23)) / 10 :=
    row_high C (L + 1) 22 hC (by omega)
  have eb21 : B 21 = (q 21 + 1) % 10 +
      (12 + (q 21 + (q 22 + carry q (L - 23)) / 10) / 10) % 10 := by
    have he := row_grow q L 20 hq (by omega) hg
    rw [ql21, h20, qh21] at he
    exact he
  have eb22 : B 22 = (q 22 + (q 21 + 1) / 10) % 10 +
      (q 21 + (q 22 + carry q (L - 23)) / 10) % 10 := by
    have he := row_grow q L 21 hq (by omega) hg
    rw [ql22, qh22] at he
    exact he
  have ec21 : C 21 = (B 21 + 1) % 10 +
      (B 21 + (B 22 + carry B ((L + 1) - 23)) / 10) % 10 := by
    have he := row_ng B (L + 1) 21 hB (by omega) hB0
    rw [bl21, bh22] at he
    exact he
  have ec22 : C 22 = (B 22 + (B 21 + 1) / 10) % 10 +
      (B 22 + carry B ((L + 1) - 23)) % 10 := by
    have he := row_ng B (L + 1) 22 hB (by omega) hB0
    rw [bl22] at he
    exact he
  have ed21 : C 21 % 10 +
      (C 21 + (C 22 + carry C ((L + 1) - 23)) / 10) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 21 hC (by omega) hC0
    simp only [cl21, Nat.add_zero, ch22] at he
    rw [← he]
    exact hsmall 21 (by omega)
  have ed22 : (C 22 + C 21 / 10) % 10 +
      (C 22 + carry C ((L + 1) - 23)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 22 hC (by omega) hC0
    rw [cl22] at he
    rw [← he]
    exact hsmall 22 (by omega)
  have b21 : B 21 = 4 := by
    have hb := qbit 23
    rw [h21, h22] at eb21
    omega
  have b22 : B 22 = 9 := by
    have hb := qbit 23
    rw [h21, h22] at eb22
    omega
  have ql23 : carry q 23 = 1 := by
    rw [row_low q 22, h22, ql22, h21]
  have qh23 : carry q (L - 23) =
      (q 23 + carry q (L - 24)) / 10 :=
    row_high q L 23 hq (by omega)
  have eb23 : B 23 = (q 23 + 1) % 10 +
      (17 + (q 23 + carry q (L - 24)) / 10) % 10 := by
    have he := row_grow q L 22 hq (by omega) hg
    rw [ql23, h22, qh23] at he
    exact he
  have bh23 : carry B ((L + 1) - 23) =
      (B 23 + carry B ((L + 1) - 24)) / 10 :=
    row_high B (L + 1) 23 hB (by omega)
  have c21raw : C 21 = 9 + carry B ((L + 1) - 23) := by
    have hb := bbit 23
    rw [b21, b22] at ec21
    omega
  have c22raw : C 22 = 9 + (9 + carry B ((L + 1) - 23)) % 10 := by
    rw [b21, b22] at ec22
    exact ec22
  have bh23one : carry B ((L + 1) - 23) = 1 := by
    have hb := bbit 23
    have hc := cbit 23
    by_cases hone : carry B ((L + 1) - 23) = 1
    · exact hone
    · have hz : carry B ((L + 1) - 23) = 0 := by omega
      rw [c21raw, c22raw, hz] at ed22
      omega
  have c21 : C 21 = 10 := by
    rw [c21raw, bh23one]
  have c22 : C 22 = 9 := by
    rw [c22raw, bh23one]
  have bl23 : carry B 23 = 0 := by
    rw [row_low B 22, b22, bl22, b21]
  have cl23 : carry C 23 = 1 := by
    rw [row_low C 22, c22, cl22, c21]
  have ql24 : carry q 24 = (q 23 + 1) / 10 := by
    rw [row_low q 23, ql23]
  have qh24 : carry q (L - 24) = (q 24 + carry q (L - 25)) / 10 :=
    row_high q L 24 hq (by omega)
  have bl24 : carry B 24 = B 23 / 10 := by
    rw [row_low B 23, bl23, Nat.add_zero]
  have bh24 : carry B ((L + 1) - 24) =
      (B 24 + carry B ((L + 1) - 25)) / 10 :=
    row_high B (L + 1) 24 hB (by omega)
  have cl24 : carry C 24 = (C 23 + 1) / 10 := by
    rw [row_low C 23, cl23]
  have ch24 : carry C ((L + 1) - 24) =
      (C 24 + carry C ((L + 1) - 25)) / 10 :=
    row_high C (L + 1) 24 hC (by omega)
  have eb24 : B 24 = (q 24 + (q 23 + 1) / 10) % 10 +
      (q 23 + carry q (L - 24)) % 10 := by
    simpa only [ql24] using row_grow q L 23 hq (by omega) hg
  have ec23 : C 23 = B 23 % 10 +
      (B 23 + carry B ((L + 1) - 24)) % 10 := by
    simpa only [bl23, Nat.add_zero] using row_ng B (L + 1) 23 hB (by omega) hB0
  have ec24 : C 24 = (B 24 + B 23 / 10) % 10 +
      (B 24 + carry B ((L + 1) - 25)) % 10 := by
    simpa only [bl24] using row_ng B (L + 1) 24 hB (by omega) hB0
  have ed23 : (C 23 + 1) % 10 +
      (C 23 + carry C ((L + 1) - 24)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 23 hC (by omega) hC0
    rw [cl23] at he
    rw [← he]
    exact hsmall 23 (by omega)
  have ed24 : (C 24 + (C 23 + 1) / 10) % 10 +
      (C 24 + carry C ((L + 1) - 25)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 24 hC (by omega) hC0
    rw [cl24] at he
    rw [← he]
    exact hsmall 24 (by omega)
  have b23lower : 9 ≤ B 23 := by
    have hb := bbit 24
    rw [bh23] at bh23one
    omega
  have hNotZero : q 23 ≠ 0 := by
    intro hz
    have hb := qbit 24
    rw [hz] at eb23
    omega
  refine ⟨hNotZero, ?_, ?_, ?_, ?_⟩
  · intro h3 h9
    have b23 : B 23 = 11 := by
      have hb := qbit 24
      have hcut : (3 + carry q (L - 24)) / 10 = 0 := by omega
      rw [h3, hcut] at eb23
      exact eb23
    have eb24' : B 24 = 9 + (3 + (9 + carry q (L - 25)) / 10) % 10 := by
      simpa only [h3, h9, qh24] using eb24
    have bRange : 12 ≤ B 24 ∧ B 24 ≤ 13 := by
      have hd := qbit 25
      have hcut : (9 + carry q (L - 25)) / 10 ≤ 1 := by omega
      have hsm : 3 + (9 + carry q (L - 25)) / 10 < 10 := by omega
      rw [Nat.mod_eq_of_lt hsm] at eb24'
      omega
    have bh24one : carry B ((L + 1) - 24) = 1 := by
      have hb := bbit 25
      rw [bh24]
      omega
    have c23 : C 23 = 3 := by
      rw [b23, bh24one] at ec23
      exact ec23
    have ec24' : C 24 = (B 24 + 1) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 := by
      simpa only [b23] using ec24
    have ed24' : C 24 % 10 + (C 24 + carry C ((L + 1) - 25)) % 10 ≤ 9 := by
      simpa only [c23, Nat.add_zero] using ed24
    exact future_three_nine_impossible
      (carry q (L - 25)) (carry B ((L + 1) - 25)) (carry C ((L + 1) - 25))
      (B 24) (C 24) (qbit 25) (bbit 25) (cbit 25) eb24' ec24' ed24'
  · intro h4 hRange
    have b23 : B 23 = 12 := by
      have hb := qbit 24
      have hcut : (4 + carry q (L - 24)) / 10 = 0 := by omega
      rw [h4, hcut] at eb23
      exact eb23
    have eb24' : B 24 = q 24 % 10 +
        (4 + (q 24 + carry q (L - 25)) / 10) % 10 := by
      simpa only [h4, qh24, Nat.add_zero] using eb24
    have bLower : 3 ≤ B 24 := future_four_b24_lower (q 24) (carry q (L - 25))
      (B 24) (qbit 25) hRange eb24'
    have ec23' : C 23 = 12 % 10 +
        (12 + (B 24 + carry B ((L + 1) - 25)) / 10) % 10 := by
      simpa only [b23, bh24] using ec23
    have ec24' : C 24 = (B 24 + 1) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 := by
      simpa only [b23] using ec24
    have ed23' : (C 23 + 1) % 10 +
        (C 23 + (C 24 + carry C ((L + 1) - 25)) / 10) % 10 ≤ 9 := by
      simpa only [ch24] using ed23
    exact future_twelve_lower_three_impossible (B 24) (C 23) (C 24)
      (carry B ((L + 1) - 25)) (carry C ((L + 1) - 25))
      bLower (hB.2.2.1 24 (by omega)) (bbit 25) (cbit 25) ec23' ec24' ed23' ed24
  · intro h13 hRange
    have b23 : B 23 = 12 := by
      have hb := qbit 24
      have hcut : (13 + carry q (L - 24)) / 10 = 1 := by omega
      rw [h13, hcut] at eb23
      exact eb23
    have eb24' : B 24 = (q 24 + 1) % 10 +
        (13 + (q 24 + carry q (L - 25)) / 10) % 10 := by
      simpa only [h13, qh24, Nat.add_zero] using eb24
    have bLower : 3 ≤ B 24 := future_thirteen_b24_lower (q 24) (carry q (L - 25))
      (B 24) (qbit 25) hRange.1 hRange.2 eb24'
    have ec23' : C 23 = 12 % 10 +
        (12 + (B 24 + carry B ((L + 1) - 25)) / 10) % 10 := by
      simpa only [b23, bh24] using ec23
    have ec24' : C 24 = (B 24 + 1) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 := by
      simpa only [b23] using ec24
    have ed23' : (C 23 + 1) % 10 +
        (C 23 + (C 24 + carry C ((L + 1) - 25)) / 10) % 10 ≤ 9 := by
      simpa only [ch24] using ed23
    exact future_twelve_lower_three_impossible (B 24) (C 23) (C 24)
      (carry B ((L + 1) - 25)) (carry C ((L + 1) - 25))
      bLower (hB.2.2.1 24 (by omega)) (bbit 25) (cbit 25) ec23' ec24' ed23' ed24
  · intro h2318 h2418
    have b23 : B 23 = 17 := by
      have hb := qbit 24
      have hcut : (18 + carry q (L - 24)) / 10 = 1 := by omega
      rw [h2318, hcut] at eb23
      exact eb23
    have eb24' : B 24 = (18 + 1) % 10 +
        (18 + (18 + carry q (L - 25)) / 10) % 10 := by
      simpa only [h2318, h2418, qh24] using eb24
    have ec23' : C 23 = 17 % 10 +
        (17 + (B 24 + carry B ((L + 1) - 25)) / 10) % 10 := by
      simpa only [b23, bh24] using ec23
    have ec24' : C 24 = (B 24 + 1) % 10 +
        (B 24 + carry B ((L + 1) - 25)) % 10 := by
      simpa only [b23] using ec24
    have ed23' : (C 23 + 1) % 10 +
        (C 23 + (C 24 + carry C ((L + 1) - 25)) / 10) % 10 ≤ 9 := by
      simpa only [ch24] using ed23
    exact future_eighteen_eighteen_impossible
      (carry q (L - 25)) (carry B ((L + 1) - 25)) (carry C ((L + 1) - 25))
      (B 24) (C 23) (C 24) (qbit 25) (bbit 25) (cbit 25) eb24' ec23' ec24' ed23'

private theorem same_seventeen_ancestor24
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

private theorem same_history_five_exclusions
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

theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_column24_exclusion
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
      Q (columnSum d L) L 23 ≠ 18) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrevious :=
    P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirrorFifteenExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror_fifteen_exclusion
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrevious, ?_⟩
  intro hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten hQ22seventeen
  have hMiddleRows :=
    (hPrevious.1.1.1.1.2 hUten hU14 hU15 hQ17seven hQ18seventeen).1
  have hBase := hPrevious.1.2 hUten hU14 hU15 hQ17seven hQ18seventeen
    hU20eleven hQ20twelve hQ21ten
  have hState : columnSum d L 22 = 6 ∧
      carry (columnSum d L) (L - 23) = 1 ∧ T (columnSum d L) L 22 = 13 :=
    ⟨hBase.2.1, hBase.2.2.1, hBase.2.2.2.1⟩
  clear hBase
  have hCurrent := hPrevious.2 hUten hU14 hU15 hQ17seven hQ18seventeen
    hU20eleven hQ20twelve hQ21ten
  clear hPrevious
  have hQ19 : Q (columnSum d L) L 19 = 16 := by
    clear hCurrent hState hcan hcU hcT hcR hQ hg h0 h1 h2 hpal
      hQone hUthree hUfour hUfive hUseven hUeight hUnine hUten hU14 hU15
      hQ17seven hQ18seventeen hQ21ten hQ22seventeen
    unfold TwentiethMiddleRows at hMiddleRows
    omega
  clear hMiddleRows
  obtain ⟨_, hTwo, a, p, V, W, hFrame, hMirror, hP23lower⟩ := hCurrent
  obtain ⟨ha, hp, hV24, hWV, hLW, hGrowA, hGrowP, hAP, hPU,
      hA20, hAl21, hAh21, hA21add, hP20, hP21eq, hAl22, hPl22⟩ := hFrame
  obtain ⟨hA0, hP0, hA21, hP21, hP22, hPh22, hPl23, hPh23,
      hA22, hAl23, hP23upper, hU23, hU23lower⟩ := hMirror
  have hL26 : 26 ≤ L := by omega
  have hRh23 : carry (R (columnSum d L) L) (L - 23) = 0 := by
    rcases hTwo.2.2 with ⟨_, hBit⟩ | ⟨h18, _⟩
    · exact hBit
    · exact False.elim ((by decide : (17 : Nat) ≠ 18) (hQ22seventeen.symm.trans h18))
  have hAad : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
  have hPad : Admissible W (columnSum p W) :=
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
  obtain ⟨hB, hsmall⟩ :=
    actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hFuture := seventeen_future24_exclusions (Q (columnSum d L) L) L
    hQad hB (Nat.le_trans (by decide) hL26) hg h0 h1 hsmall
    hQ18seventeen hQ19 hQ20twelve hQ21ten hQ22seventeen
  exact same_history_five_exclusions (columnSum a V) (columnSum p W) (columnSum d L) V W L
    hAad hPad hUad hTad hRad hV24 hWV hLW hGrowA hGrowP hAP hPU
    hA0 hA22 hAl23 hPl23 hP23lower hP23upper hU23 hcU hcT hcR
    hState.1 hState.2.2 hTwo.1 hState.2.1 hTwo.2.1 hRh23 hFuture

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_column24_exclusion
end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenColumn24Exclusion
