import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined

/-!
SOURCE_ONLY_UNCOMPILED. Exact additive Mirror23 consumer of the complete Refined result.
The same A/P witnesses and the accepted generic mirror-tail theorem force high U23.
Only the Q21=10 subcase is strengthened; no branch realization or global contradiction is claimed.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror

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

private theorem selected_outer_one
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hQ : Q U L 0 = 11) :
    U 0 = 1 := by
  have ub := row_bit U L (L - 1) hU (Nat.sub_le _ _)
  have tb := row_bit (T U L) L (L - 1) hT (Nat.sub_le _ _)
  have rb := row_bit (R U L) L (L - 1) hR (Nat.sub_le _ _)
  have hu : 0 = (U 0 + carry U (L - 1)) / 10 := by
    simpa only [hcU, Nat.sub_zero] using row_high U L 0 hU hU.1
  have ht : 0 = (T U L 0 + carry (T U L) (L - 1)) / 10 := by
    simpa only [hcT, Nat.sub_zero] using row_high (T U L) L 0 hT hT.1
  have hr : 0 = (R U L 0 + carry (R U L) (L - 1)) / 10 := by
    simpa only [hcR, Nat.sub_zero] using row_high (R U L) L 0 hR hR.1
  have ul : carry U 0 = 0 := rfl
  have tl : carry (T U L) 0 = 0 := rfl
  have rl : carry (R U L) 0 = 0 := rfl
  have et : T U L 0 = U 0 % 10 + (U 0 + carry U (L - 1)) % 10 := by
    simpa only [T, ul, Nat.add_zero] using row_ng U L 0 hU hU.1 hcU
  have er : R U L 0 = T U L 0 % 10 +
      (T U L 0 + carry (T U L) (L - 1)) % 10 := by
    simpa only [R, tl, Nat.add_zero] using row_ng (T U L) L 0 hT hT.1 hcT
  have eq : Q U L 0 = R U L 0 % 10 +
      (R U L 0 + carry (R U L) (L - 1)) % 10 := by
    simpa only [Q, rl, Nat.add_zero] using row_ng (R U L) L 0 hR hR.1 hcR
  have um : U 0 % 10 = U 0 := Nat.mod_eq_of_lt (by omega)
  have uam : (U 0 + carry U (L - 1)) % 10 =
      U 0 + carry U (L - 1) := Nat.mod_eq_of_lt (by omega)
  have tm : T U L 0 % 10 = T U L 0 := Nat.mod_eq_of_lt (by omega)
  have tam : (T U L 0 + carry (T U L) (L - 1)) % 10 =
      T U L 0 + carry (T U L) (L - 1) := Nat.mod_eq_of_lt (by omega)
  have rm : R U L 0 % 10 = R U L 0 := Nat.mod_eq_of_lt (by omega)
  have ram : (R U L 0 + carry (R U L) (L - 1)) % 10 =
      R U L 0 + carry (R U L) (L - 1) := Nat.mod_eq_of_lt (by omega)
  rw [um, uam] at et
  rw [tm, tam] at er
  rw [rm, ram] at eq
  clear hU hT hR hcU hcT hcR hu ht hr um uam tm tam rm ram ul tl rl
  omega

private theorem same_outer_ancestor_digits
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hU0 : U 0 = 1) :
    A 0 = 9 ∧ P 0 = 10 := by
  have ap := next_column_overflow_outer A V hA.1 hGrowA
  have pu := next_column_overflow_outer P W hP.1 hGrowP
  rw [hAP 0 (by omega)] at ap
  rw [hPU 0 (by omega), hU0] at pu
  have ab := hA.2.2.1 0 hA.1
  have pb := hP.2.2.1 0 hP.1
  have pp := hP.2.1
  have al := row_bit A V 1 hA (by have := hA.1; omega)
  have pl := row_bit P W 1 hP (by have := hP.1; omega)
  clear hA hP hGrowA hGrowP hAP hPU hU0
  omega

private theorem ten_nine_predecessor_scalar
    (p ph : Nat) (hp : p ≤ 18) (hph : ph ≤ 1)
    (he : 6 = (p + 1) % 10 + (16 + ph) % 10) :
    p = 9 ∧ ph = 0 := by
  omega

private theorem ten_future22_sixteen_scalar
    (s q ah bh ch b21 b22 c21 c22 : Nat)
    (hah : ah ≤ 1) (hbh : bh ≤ 1) (hch : ch ≤ 1)
    (hb21 : b21 = (s + 1) % 10 + (12 + (s + (q + ah) / 10) / 10) % 10)
    (hb22 : b22 = (q + (s + 1) / 10) % 10 + (s + (q + ah) / 10) % 10)
    (hc21 : c21 = (b21 + 1) % 10 + (b21 + (b22 + bh) / 10) % 10)
    (hc22 : c22 = (b22 + (b21 + 1) / 10) % 10 + (b22 + bh) % 10)
    (hd21 : c21 % 10 + (c21 + (c22 + ch) / 10) % 10 ≤ 9)
    (hd22 : (c22 + c21 / 10) % 10 + (c22 + ch) % 10 ≤ 9) :
    s = 10 → q ≠ 16 := by
  intro hs hq
  have hA : ah = 0 ∨ ah = 1 := by omega
  have hB : bh = 0 ∨ bh = 1 := by omega
  have hC : ch = 0 ∨ ch = 1 := by omega
  rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst s q ah bh ch <;> omega

private theorem mirror_selected_state
    (u t r q x a b c : Nat)
    (hRefined : ElevenTwelveRefinedRows u q x)
    (hRows : ElevenTwelveNextRows u t r q a b c)
    (hq : q = 10) :
    u = 8 ∧ x = 6 ∧ t = 17 ∧ r = 15 := by
  have hux : u = 8 ∧ x = 6 := by
    unfold ElevenTwelveRefinedRows at hRefined
    omega
  have htr : t = 17 ∧ r = 15 := by
    unfold ElevenTwelveNextRows at hRows
    omega
  exact ⟨hux.1, hux.2, htr.1, htr.2⟩

private theorem mirror_rows_scalar
    (t r q b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (ht : t = 6 % 10 + (6 + 1) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = (r + 1) % 10 + (r + c) % 10)
    (hNot16 : q ≠ 16) :
    t = 13 ∧
      ((r = 7 ∧ q = 15 ∧ b = 0 ∧ c = 0) ∨
       (r = 8 ∧ q = 17 ∧ b = 1 ∧ c = 0) ∨
       (r = 8 ∧ q = 18 ∧ b = 1 ∧ c = 1)) := by
  have ht13 : t = 13 := ht
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  refine ⟨ht13, ?_⟩
  rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst t b c <;> omega

private theorem mirror_future22_exclusion
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 23 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h18 : q 18 = 17) (h19 : q 19 = 16)
    (h20 : q 20 = 12) (h21 : q 21 = 10) :
    q 22 ≠ 16 := by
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
    rw [cl21, Nat.add_zero, ch22] at he
    simp only [Nat.add_zero] at he
    rw [← he]
    exact hsmall 21 (by omega)
  have ed22 : (C 22 + C 21 / 10) % 10 +
      (C 22 + carry C ((L + 1) - 23)) % 10 ≤ 9 := by
    have he := row_ng C (L + 1) 22 hC (by omega) hC0
    rw [cl22] at he
    rw [← he]
    exact hsmall 22 (by omega)
  exact ten_future22_sixteen_scalar (q 21) (q 22) (carry q (L - 23))
    (carry B ((L + 1) - 23)) (carry C ((L + 1) - 23))
    (B 21) (B 22) (C 21) (C 22)
    (qbit 23) (bbit 23) (cbit 23) eb21 eb22 ec21 ec22 ed21 ed22 h21

private theorem same_mirror23_frame
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hV : 24 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hPhead : P 0 ≠ 9)
    (hA21 : A 21 = 6) (hAh21 : carry A (V - 21) = 0)
    (hAl22 : carry A 22 = 0) (hP21 : P 21 = 16)
    (hPl22 : carry P 22 = 1) (hU22 : U 22 = 6) :
    P 22 = 9 ∧ carry P (W - 22) = 0 ∧
    carry P 23 = 1 ∧ carry P (W - 23) = 0 ∧
    carry U (L - 23) = 1 ∧
    A 22 = 3 + 9 * carry A (V - 22) ∧
    carry A 23 = carry A (V - 22) ∧
    P 23 ≤ 9 ∧ U 23 = (P 23 + 1) % 10 + 9 ∧ 9 ≤ U 23 := by
  have hPh22bit := row_bit P W (W - 22) hP (Nat.sub_le W 22)
  have hEmit22 : 6 = (P 22 + 1) % 10 +
      (16 + carry P (W - 22)) % 10 := by
    have he := row_grow P W 21 hP (by omega) hGrowP
    rw [hPU 22 (by omega), hU22, hPl22, hP21] at he
    exact he
  obtain ⟨hP22, hPh22⟩ := ten_nine_predecessor_scalar
    (P 22) (carry P (W - 22)) (hP.2.2.1 22 (by omega))
    hPh22bit hEmit22
  have hPh23bit := row_bit P W (W - 23) hP (Nat.sub_le W 23)
  have hPh23 : carry P (W - 23) = 0 := by
    have he : 0 = (9 + carry P (W - 23)) / 10 := by
      simpa only [hPh22, hP22] using row_high P W 22 hP (by omega)
    omega
  have hPl23 : carry P 23 = 1 := by
    rw [row_low P 22, hP22, hPl22]
  have hUh23 : carry U (L - 23) = 1 :=
    ZeroGapGrowingNineMirrorTailForcesHighCut.growing_nine_mirror_boundary_forces_high_output_cut
      P U W L 23 hP hU hGrowP hLW.symm
      (fun i hi => hPU i (by omega))
      (by decide) (by omega) hPhead hP22 hPl23 hPh23
  have hPrevious22 : A (22 - 1) =
      6 + 9 * carry A (V - (22 - 1)) := by
    change A 21 = 6 + 9 * carry A (V - 21)
    rw [hA21, hAh21]
  obtain ⟨hA22, hAl23⟩ := matched_e_step A V 22 6 3
    hA (by decide) (by omega) hGrowA (by decide) (by decide)
    hPrevious22 (hAl22.trans hAh21.symm)
    ((hAP 22 (by omega)).trans hP22)
  have hP23 : P 23 ≤ 9 := by
    have he : 0 = (P 23 + carry P (W - 24)) / 10 := by
      simpa only [hPh23] using row_high P W 23 hP (by omega)
    omega
  have hU23 : U 23 = (P 23 + 1) % 10 + 9 := by
    have he := row_grow P W 22 hP (by omega) hGrowP
    rw [hPU 23 (by omega), hPl23, hP22, hPh23] at he
    exact he
  have hU23lower : 9 ≤ U 23 := by
    rw [hU23]
    omega
  exact ⟨hP22, hPh22, hPl23, hPh23, hUh23,
    hA22, hAl23, hP23, hU23, hU23lower⟩

private theorem mirror_actual22_rows
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hL : 26 ≤ L)
    (hU20 : U 20 = 11) (hU21 : U 21 = 8)
    (hT21 : T U L 21 = 17) (hR21 : R U L 21 = 15)
    (hU22 : U 22 = 6) (hUh23 : carry U (L - 23) = 1)
    (hNot16 : Q U L 22 ≠ 16) :
    T U L 22 = 13 ∧
      ((R U L 22 = 7 ∧ Q U L 22 = 15 ∧
          carry (T U L) (L - 23) = 0 ∧ carry (R U L) (L - 23) = 0) ∨
       (R U L 22 = 8 ∧ Q U L 22 = 17 ∧
          carry (T U L) (L - 23) = 1 ∧ carry (R U L) (L - 23) = 0) ∨
       (R U L 22 = 8 ∧ Q U L 22 = 18 ∧
          carry (T U L) (L - 23) = 1 ∧ carry (R U L) (L - 23) = 1)) := by
  have hUl20bit := row_bit U L 20 hU (by omega)
  have hUl21 : carry U 21 = 1 := by
    rw [row_low U 20, hU20]
    omega
  have hUl22 : carry U 22 = 0 := by
    rw [row_low U 21, hU21, hUl21]
  have hTl21bit := row_bit (T U L) L 21 hT (by omega)
  have hTl22 : carry (T U L) 22 = 1 := by
    rw [row_low (T U L) 21, hT21]
    omega
  have hRl21bit := row_bit (R U L) L 21 hR (by omega)
  have hRl22 : carry (R U L) 22 = 1 := by
    rw [row_low (R U L) 21, hR21]
    omega
  have et22 : T U L 22 = 6 % 10 + (6 + 1) % 10 := by
    simpa only [T, hUl22, hU22, hUh23, Nat.add_zero] using
      row_ng U L 22 hU (by omega) hcU
  have er22 : R U L 22 = (T U L 22 + 1) % 10 +
      (T U L 22 + carry (T U L) (L - 23)) % 10 := by
    simpa only [R, hTl22] using
      row_ng (T U L) L 22 hT (by omega) hcT
  have eq22 : Q U L 22 = (R U L 22 + 1) % 10 +
      (R U L 22 + carry (R U L) (L - 23)) % 10 := by
    simpa only [Q, hRl22] using
      row_ng (R U L) L 22 hR (by omega) hcR
  exact mirror_rows_scalar (T U L 22) (R U L 22) (Q U L 22)
    (carry (T U L) (L - 23)) (carry (R U L) (L - 23))
    (row_bit (T U L) L (L - 23) hT (Nat.sub_le L 23))
    (row_bit (R U L) L (L - 23) hR (Nat.sub_le L 23))
    et22 er22 eq22 hNot16

theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror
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
        9 ≤ columnSum d L 23)) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrevious :=
    OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hPrevious, ?_⟩
  intro hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten
  have hMiddleRows :=
    (hPrevious.1.1.2 hUten hU14 hU15 hQ17seven hQ18seventeen).1
  have hRows21 :=
    (hPrevious.1.2 hUten hU14 hU15 hQ17seven hQ18seventeen
      hU20eleven hQ20twelve).2
  have hCurrent := hPrevious.2 hUten hU14 hU15 hQ17seven hQ18seventeen
    hU20eleven hQ20twelve
  clear hPrevious
  have hQ19 : Q (columnSum d L) L 19 = 16 := by
    unfold TwentiethMiddleRows at hMiddleRows
    omega
  clear hMiddleRows
  obtain ⟨hL26, hRefined, a, p, V, W, hFrame⟩ := hCurrent
  obtain ⟨hU21, hU22, hT21, hR21⟩ := mirror_selected_state
    (columnSum d L 21) (T (columnSum d L) L 21)
    (R (columnSum d L) L 21) (Q (columnSum d L) L 21)
    (columnSum d L 22) (carry (columnSum d L) (L - 22))
    (carry (T (columnSum d L) L) (L - 22))
    (carry (R (columnSum d L) L) (L - 22))
    hRefined hRows21 hQ21ten
  clear hRefined hRows21
  have hFrameKeep := hFrame
  obtain ⟨ha, hp, hV24, hWV, hLW, hGrowA, hGrowP, hAP, hPU,
      hA20, hAl21, hAh21, hA21add, hP20, hP21eq, hAl22, hPl22⟩ := hFrame
  have hA21 : columnSum a V 21 = 6 := by omega
  have hP21 : columnSum p W 21 = 16 := by
    simpa only [hU21] using hP21eq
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
  have hU0 : columnSum d L 0 = 1 :=
    selected_outer_one (columnSum d L) L hUad hTad hRad hcU hcT hcR hQ
  obtain ⟨hA0, hP0⟩ := same_outer_ancestor_digits
    (columnSum a V) (columnSum p W) (columnSum d L) V W
    hAad hPad hGrowA hGrowP hAP hPU hU0
  have hPhead : columnSum p W 0 ≠ 9 := by
    rw [hP0]
    decide
  obtain ⟨hP22, hPh22, hPl23, hPh23, hUh23,
      hA22, hAl23, hP23upper, hU23, hU23lower⟩ := same_mirror23_frame
    (columnSum a V) (columnSum p W) (columnSum d L) V W L
    hAad hPad hUad hV24 hWV hLW hGrowA hGrowP hAP hPU hPhead
    hA21 hAh21 hAl22 hP21 hPl22 hU22
  obtain ⟨hB, hsmall⟩ :=
    actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hNot16 := mirror_future22_exclusion (Q (columnSum d L) L) L
    hQad hB (by omega) hg h0 h1 hsmall hQ18seventeen hQ19 hQ20twelve hQ21ten
  obtain ⟨hT22, hThreeRows⟩ := mirror_actual22_rows (columnSum d L) L
    hUad hTad hRad hcU hcT hcR hL26 hU20eleven hU21 hT21 hR21 hU22 hUh23 hNot16
  exact ⟨hU21, hU22, hUh23, hT22, hThreeRows, a, p, V, W, hFrameKeep,
    hA0, hP0, hA21, hP21, hP22, hPh22, hPl23, hPh23,
    hA22, hAl23, hP23upper, hU23, hU23lower⟩

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_mirror

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenMirror
