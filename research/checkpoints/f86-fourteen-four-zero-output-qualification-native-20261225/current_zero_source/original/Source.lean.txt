import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport

/-!
SOURCE_ONLY_UNCOMPILED. A SAME-history finite obstruction excludes U15=0
under U10=14 and U14=4. The complete reviewed Fifteenth conclusion remains.
The zero-residual predecessor edge is proved here; the accepted Nineteen
finite-width nine-state mechanism is reused as exact private proof text.
No model or native process is run. Dependency admissions remain separate.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

private theorem first_eight_coordinates (q : Nat → Nat)
    (a0 a1 a2 a3 a4 a5 a6 a7 : Nat)
    (h : [q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7] =
      [a0, a1, a2, a3, a4, a5, a6, a7]) :
    q 0 = a0 ∧ q 1 = a1 ∧ q 2 = a2 ∧ q 3 = a3 ∧
      q 4 = a4 ∧ q 5 = a5 ∧ q 6 = a6 ∧ q 7 = a7 := by
  obtain ⟨h0, h⟩ := List.cons.inj h
  obtain ⟨h1, h⟩ := List.cons.inj h
  obtain ⟨h2, h⟩ := List.cons.inj h
  obtain ⟨h3, h⟩ := List.cons.inj h
  obtain ⟨h4, h⟩ := List.cons.inj h
  obtain ⟨h5, h⟩ := List.cons.inj h
  obtain ⟨h6, h⟩ := List.cons.inj h
  obtain ⟨h7, _⟩ := List.cons.inj h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem grand_width_fifteen (A : Nat → Nat) (V x : Nat)
    (hA : Admissible V A) (hV : 8 ≤ V) (hx : 4 ≤ x)
    (hA1 : A 1 = 16) (hA2 : A 2 = 11) (hA4 : A 4 = 7)
    (hA5 : A 5 = 2) (hA6 : A 6 = 9) (hA7 : A 7 = x + 7) :
    15 ≤ V := by
  by_cases hV15 : 15 ≤ V
  · exact hV15
  · have hCases : V = 8 ∨ V = 9 ∨ V = 10 ∨ V = 11 ∨
        V = 12 ∨ V = 13 ∨ V = 14 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hs : A 1 = A 6 := hA.2.2.2.1 1 (by decide)
      rw [hA1, hA6] at hs
      omega
    · have hs : A 2 = A 6 := hA.2.2.2.1 2 (by decide)
      rw [hA2, hA6] at hs
      omega
    · have hs : A 4 = A 5 := hA.2.2.2.1 4 (by decide)
      rw [hA4, hA5] at hs
      omega
    · have hs : A 4 = A 6 := hA.2.2.2.1 4 (by decide)
      rw [hA4, hA6] at hs
      omega
    · have hs : A 5 = A 6 := hA.2.2.2.1 5 (by decide)
      rw [hA5, hA6] at hs
      omega
    · have hs : A 5 = A 7 := hA.2.2.2.1 5 (by decide)
      rw [hA5, hA7] at hs
      omega
    · have hs : A 6 = A 7 := hA.2.2.2.1 6 (by decide)
      rw [hA6, hA7] at hs
      omega

private theorem delayed_eleven_bound (b : Nat) (hb : b ≤ 1) :
    (11 + b) % 10 ≤ 2 := by
  omega

private theorem incoming_nine_from_one (p b : Nat) (hp : p ≤ 11) (hb : b ≤ 1)
    (he : 9 = p % 10 + (1 + (p + b) / 10) % 10) : p = 8 := by
  have hl : p / 10 = 0 ∨ p / 10 = 1 := by omega
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh <;> omega

private theorem incoming_eight_from_eleven (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 1)
    (he : 8 = (a + 1) % 10 + (11 + (a + b) / 10) % 10) :
    a = 6 ∨ a = 15 := by
  have hl : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  have hh : (a + b) / 10 = 0 ∨ (a + b) / 10 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh <;> omega

private theorem delayed_six_fifteen (a b : Nat) (ha : a = 6 ∨ a = 15) (hb : b ≤ 1) :
    5 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 7 := by
  rcases ha with rfl | rfl <;> omega

private theorem incoming_ninth_coupling (p b z : Nat)
    (hp0 : 5 ≤ p) (hp1 : p ≤ 16) (hb : b ≤ 1)
    (he : z = p % 10 + (8 + (p + b) / 10) % 10) :
    (z = 9 → p = 10) ∧ (z = 14 → p = 6 ∨ p = 15) ∧
    (z = 16 → p = 8) ∧ (z = 17 → p = 9 ∧ b = 0) ∧
    (z = 18 → p = 9 ∧ b = 1) := by
  have hl : p / 10 = 0 ∨ p / 10 = 1 := by omega
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals intro hz
  all_goals rcases hl with hl | hl
  all_goals rcases hh with hh | hh
  all_goals omega

private theorem incoming_four_nine
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 15 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hA0 : A 0 = 9) (hA1 : A 1 = 16) (hA2 : A 2 = 11) (hA3 : A 3 = 9)
    (hA4 : A 4 = 7) (hA5 : A 5 = 2) (hA6 : A 6 = 9) (hA7 : A 7 = 11)
    (hP0 : P 0 = 10) (hP1 : P 1 = 6) (hP2 : P 2 = 9) (hP3 : P 3 = 1)
    (hP4 : P 4 = 17) (hP5 : P 5 = 9) (hP6 : P 6 = 12) (hP7 : P 7 = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hU8 : U 8 = 9) :
    (A 8 = 6 ∨ A 8 = 15) ∧ P 8 = 8 ∧ 5 ≤ P 9 ∧ P 9 ≤ 16 ∧
    (U 9 = 9 → P 9 = 10) ∧ (U 9 = 14 → P 9 = 6 ∨ P 9 = 15) ∧
    (U 9 = 16 → P 9 = 8) ∧ (U 9 = 17 → P 9 = 9 ∧ carry P (W - 10) = 0) ∧
    (U 9 = 18 → P 9 = 9 ∧ carry P (W - 10) = 1) := by
  have hi7A : 7 < V := by omega
  have hi8A : 8 < V := by omega
  have hi9A : 9 < V := by omega
  have hi7P : 7 < W := by omega
  have hi8P : 8 < W := by omega
  have hi9P : 9 < W := by omega
  have hALow8 : carry A 8 = 1 := by
    simp only [carry, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7]
  have hPLow8 : carry P 8 = 0 := by
    simp only [carry, hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7]
  have hABit8 : carry A (V - 8) ≤ 1 :=
    carry_bounded A V hA.2.2.1 (V - 8) (Nat.sub_le V 8)
  have hABit9 : carry A (V - 9) ≤ 1 :=
    carry_bounded A V hA.2.2.1 (V - 9) (Nat.sub_le V 9)
  have hPBit9 : carry P (W - 9) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 9) (Nat.sub_le W 9)
  have hADelay7 : extended A V (V - 8) = (11 + carry A (V - 8)) % 10 := by
    simpa only [Nat.sub_sub, hA7] using folded_delay_update A V 7 hi7A hA.2.2.2.1
  have hPEmit8 := folded_emission_overflow A V 8 hi8A hGrowA
  rw [hAP 8 (by omega), hALow8, hADelay7] at hPEmit8
  have hDigit8 : (A 8 + 1) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hDelayBound := delayed_eleven_bound (carry A (V - 8)) hABit8
  have hP8Bound : P 8 ≤ 11 := by omega
  have hPHigh8 : carry P (W - 8) = (P 8 + carry P (W - 9)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition P W 8 hi8P hP.2.2.2.1).2
  have hPDelay7 : extended P W (W - 8) = (1 + carry P (W - 8)) % 10 := by
    simpa only [Nat.sub_sub, hP7] using folded_delay_update P W 7 hi7P hP.2.2.2.1
  have hUEmit8 := folded_emission_overflow P W 8 hi8P hGrowP
  rw [hPU 8 (by omega), hU8, hPLow8, Nat.add_zero, hPDelay7, hPHigh8] at hUEmit8
  have hP8 : P 8 = 8 := incoming_nine_from_one (P 8) (carry P (W - 9)) hP8Bound hPBit9 hUEmit8
  have hAHigh8 : carry A (V - 8) = (A 8 + carry A (V - 9)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition A V 8 hi8A hA.2.2.2.1).2
  have hA8 : A 8 = 6 ∨ A 8 = 15 := by
    apply incoming_eight_from_eleven (A 8) (carry A (V - 9)) (hA.2.2.1 8 hi8A) hABit9
    simpa only [hP8, hAHigh8] using hPEmit8
  have hADelay8 : extended A V (V - 9) = (A 8 + carry A (V - 9)) % 10 := by
    simpa only [Nat.sub_sub] using folded_delay_update A V 8 hi8A hA.2.2.2.1
  have hPEmit9 := folded_emission_overflow A V 9 hi9A hGrowA
  rw [hAP 9 (by omega), hADelay8] at hPEmit9
  have hDigit9 : (A 9 + carry A 9) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hDelay9 := delayed_six_fifteen (A 8) (carry A (V - 9)) hA8 hABit9
  have hP9lo : 5 ≤ P 9 := by omega
  have hP9hi : P 9 ≤ 16 := by omega
  have hPLow9 : carry P 9 = 0 := by
    change (P 8 + carry P 8) / 10 = 0
    rw [hP8, hPLow8]
  have hPBit10 : carry P (W - 10) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 10) (Nat.sub_le W 10)
  have hPHigh9 : carry P (W - 9) = (P 9 + carry P (W - 10)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition P W 9 hi9P hP.2.2.2.1).2
  have hPDelay8 : extended P W (W - 9) = (8 + carry P (W - 9)) % 10 := by
    simpa only [Nat.sub_sub, hP8] using folded_delay_update P W 8 hi8P hP.2.2.2.1
  have hUEmit9 := folded_emission_overflow P W 9 hi9P hGrowP
  rw [hPU 9 (by omega), hPLow9, Nat.add_zero, hPDelay8, hPHigh9] at hUEmit9
  have hCoupling := incoming_ninth_coupling (P 9) (carry P (W - 10)) (U 9)
    hP9lo hP9hi hPBit10 hUEmit9
  exact ⟨hA8, hP8, hP9lo, hP9hi, hCoupling⟩

private theorem grand_ninth_cases (a8 a9 b : Nat)
    (ha8 : a8 = 6 ∨ a8 = 15) (ha9 : a9 ≤ 18) (hb : b ≤ 1)
    (he : 9 = (a9 + (a8 + 1) / 10) % 10 +
      (a8 + (a9 + b) / 10) % 10) :
    a9 = 3 ∨ a9 = 12 := by
  have hhi : (a9 + b) / 10 = 0 ∨ (a9 + b) / 10 = 1 := by omega
  rcases ha8 with rfl | rfl
  all_goals rcases hhi with hhi | hhi
  all_goals rw [hhi] at he
  all_goals omega

private theorem grand_tenth_cases (a9 a10 l b : Nat)
    (ha9 : a9 = 3 ∨ a9 = 12) (ha10 : a10 ≤ 18)
    (hl : l ≤ 1) (hb : b ≤ 1)
    (he : 5 = (a10 + (a9 + l) / 10) % 10 +
      (a9 + (a10 + b) / 10) % 10) :
    a10 = 2 ∨ a10 = 11 := by
  have hhi : (a10 + b) / 10 = 0 ∨ (a10 + b) / 10 = 1 := by omega
  rcases ha9 with rfl | rfl
  all_goals rcases hhi with hhi | hhi
  all_goals rw [hhi] at he
  all_goals omega

private theorem delayed_two_eleven_bound (a b : Nat)
    (ha : a = 2 ∨ a = 11) (hb : b ≤ 1) :
    (a + b) % 10 ≤ 3 := by
  rcases ha with rfl | rfl <;> omega

private theorem predecessor_four (p b : Nat)
    (hp : p ≤ 12) (hb : b ≤ 1)
    (he : 9 = p % 10 + (5 + (p + b) / 10) % 10) :
    p = 4 := by
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  rcases hh with hh | hh
  all_goals rw [hh] at he
  all_goals omega

private theorem grand_eleventh_cases (a10 a11 l b : Nat)
    (ha10 : a10 = 2 ∨ a10 = 11) (ha11 : a11 ≤ 18)
    (hl : l ≤ 1) (hb : b ≤ 1)
    (he : 4 = (a11 + (a10 + l) / 10) % 10 +
      (a10 + (a11 + b) / 10) % 10) :
    a11 = 2 ∨ a11 = 11 := by
  have hhi : (a11 + b) / 10 = 0 ∨ (a11 + b) / 10 = 1 := by omega
  rcases ha10 with rfl | rfl
  all_goals rcases hhi with hhi | hhi
  all_goals rw [hhi] at he
  all_goals omega

private theorem predecessor_five (p b : Nat)
    (hcut : 0 = (p + b) / 10) (he : 14 = p % 10 + 9) : p = 5 := by
  have hs : p ≤ 9 := by omega
  have hm : p % 10 = p := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  omega

private theorem predecessor_five_after_four (p b : Nat)
    (hp : p ≤ 12) (hb : b ≤ 1)
    (he : 9 = p % 10 + (4 + (p + b) / 10) % 10) :
    p = 5 := by
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  rcases hh with hh | hh
  all_goals rw [hh] at he
  all_goals omega

private theorem predecessor_four_or_thirteen (p b : Nat)
    (hp : p ≤ 18) (hb : b ≤ 1)
    (he : 9 = p % 10 + (5 + (p + b) / 10) % 10) :
    p = 4 ∨ p = 13 := by
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  rcases hh with hh | hh
  all_goals rw [hh] at he
  all_goals omega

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
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem incoming_zero_base (x alpha delta back low : Nat)
    (hx : x ≤ 18) (hAlpha : alpha ≤ 1) (hDelta : delta ≤ 1)
    (hBack : back = (x + delta) / 10)
    (hLow : low = (x + alpha) / 10)
    (hBalance : x + back = 10 * low) :
    x = 9 * back ∧ low = back := by
  by_cases hSmall : x ≤ 8
  · have hB : (x + delta) / 10 = 0 := Nat.div_eq_of_lt (by omega)
    have hL : (x + alpha) / 10 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hB] at hBack
    rw [hL] at hLow
    constructor <;> omega
  · by_cases hNine : x = 9
    · have hb : back ≤ 1 := by omega
      have hl : low ≤ 1 := by omega
      constructor <;> omega
    · have hB : (x + delta) / 10 = 1 := by omega
      have hL : (x + alpha) / 10 = 1 := by omega
      rw [hB] at hBack
      rw [hL] at hLow
      constructor <;> omega

private theorem matched_zero_step
    (e : Nat → Nat) (E i base : Nat)
    (he : Admissible E e) (hi0 : 0 < i) (hi : i < E)
    (heg : carry e E = 1)
    (hPrevious : e (i - 1) = base + 9 * carry e (E - (i - 1)))
    (hLow : carry e i = carry e (E - (i - 1)))
    (hNext : nextColumns e E i = base) :
    e i = 9 * carry e (E - i) ∧
      carry e (i + 1) = carry e (E - i) := by
  have hAlpha : carry e (E - (i - 1)) ≤ 1 :=
    carry_bounded e E he.2.2.1 (E - (i - 1)) (Nat.sub_le _ _)
  have hDelta : carry e (E - (i + 1)) ≤ 1 :=
    carry_bounded e E he.2.2.1 (E - (i + 1)) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [hNext, hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance : e i + carry e (E - i) = 10 * carry e (i + 1) := by
    omega
  have hBack := back_equation e E i he hi
  have hLowEquation : carry e (i + 1) =
      (e i + carry e (E - (i - 1))) / 10 := by
    change (e i + carry e i) / 10 = _
    rw [hLow]
  exact incoming_zero_base (e i) (carry e (E - (i - 1)))
    (carry e (E - (i + 1))) (carry e (E - i)) (carry e (i + 1))
    (he.2.2.1 i hi) hAlpha hDelta hBack hLowEquation hBalance

private theorem growing_emission_adjacent
    (q : Nat → Nat) (N i : Nat) (hq : Admissible N q)
    (hg : carry q N = 1) (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i = (q i + carry q i) % 10 +
      (q (i - 1) + carry q (N - i)) % 10 := by
  have hPrev : i - 1 + 1 = i := by omega
  have hIndex : N - 1 - (i - 1) = N - i := by omega
  have hd := folded_delay_update q N (i - 1) (by omega) hq.2.2.2.1
  rw [hPrev, hIndex] at hd
  have he := folded_emission_overflow q N i hi hg
  rw [hd] at he
  exact he

private theorem incoming_zero_sixteenth_bound
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 14 ≤ V) (hW : 16 ≤ W)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA8 : A 8 = 6 ∨ A 8 = 15) (hALow8 : carry A 8 = 1)
    (hP8 : P 8 = 8) (hPLow8 : carry P 8 = 0)
    (hP9 : P 9 = 9) (hPHigh10 : carry P (W - 10) = 0)
    (hP1 : P 1 = 6)
    (hU10 : U 10 = 14) (hU11 : U 11 = 9) (hU12 : U 12 = 9) (hU13 : U 13 = 9)
    (hU14 : U 14 = 4) (hU15 : U 15 = 0) :
    17 ≤ W ∧ U 16 ≤ 10 := by
  have hAi : ∀ i, i ≤ 13 → i < V := by
    intro i hi
    exact Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le (by decide : 13 < 14) hV)
  have hPi : ∀ i, i ≤ 14 → i < W := by
    intro i hi
    exact Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le (by decide : 14 < 16) hW)
  have hALow9 : carry A 9 = (A 8 + 1) / 10 := by
    change (A 8 + carry A 8) / 10 = _
    rw [hALow8]
  have hAHigh9 : carry A (V - 9) =
      (A 9 + carry A (V - 10)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition A V 9 (hAi 9 (by decide)) hA.2.2.2.1).2
  have hADelay8 : extended A V (V - 9) =
      (A 8 + carry A (V - 9)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update A V 8 (hAi 8 (by decide)) hA.2.2.2.1
  have hPEmit9 := folded_emission_overflow A V 9 (hAi 9 (by decide)) hGrowA
  rw [hAP 9 (Nat.lt_trans (hAi 9 (by decide)) (Nat.lt_succ_self V)),
    hP9, hALow9, hADelay8, hAHigh9] at hPEmit9
  have hA9 : A 9 = 3 ∨ A 9 = 12 :=
    grand_ninth_cases (A 8) (A 9) (carry A (V - 10)) hA8
      (hA.2.2.1 9 (hAi 9 (by decide)))
      (carry_bounded A V hA.2.2.1 (V - 10) (Nat.sub_le V 10)) hPEmit9
  have hPLow9 : carry P 9 = 0 := by
    change (P 8 + carry P 8) / 10 = 0
    rw [hP8, hPLow8]
  have hPLow10 : carry P 10 = 0 := by
    change (P 9 + carry P 9) / 10 = 0
    rw [hP9, hPLow9]
  have hPRec10 : 0 = (P 10 + carry P (W - 11)) / 10 := by
    have h := (folded_carry_transition P W 10 (hPi 10 (by decide)) hP.2.2.2.1).2
    simpa only [Nat.sub_sub, hPHigh10] using h
  have hPDelay9 : extended P W (W - 10) = 9 := by
    have h := folded_delay_update P W 9 (hPi 9 (by decide)) hP.2.2.2.1
    simpa only [Nat.sub_sub, hP9, hPHigh10] using h
  have hUEmit10 := folded_emission_overflow P W 10 (hPi 10 (by decide)) hGrowP
  rw [hPU 10 (Nat.lt_trans (hPi 10 (by decide)) (Nat.lt_succ_self W)),
    hU10, hPLow10, Nat.add_zero, hPDelay9] at hUEmit10
  have hP10 : P 10 = 5 :=
    predecessor_five (P 10) (carry P (W - 11)) hPRec10 hUEmit10
  have hALow10 : carry A 10 = (A 9 + carry A 9) / 10 := rfl
  have hAHigh10 : carry A (V - 10) =
      (A 10 + carry A (V - 11)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition A V 10 (hAi 10 (by decide)) hA.2.2.2.1).2
  have hADelay9 : extended A V (V - 10) =
      (A 9 + carry A (V - 10)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update A V 9 (hAi 9 (by decide)) hA.2.2.2.1
  have hPEmit10 := folded_emission_overflow A V 10 (hAi 10 (by decide)) hGrowA
  rw [hAP 10 (Nat.lt_trans (hAi 10 (by decide)) (Nat.lt_succ_self V)),
    hP10, hALow10, hADelay9, hAHigh10] at hPEmit10
  have hA10 : A 10 = 2 ∨ A 10 = 11 :=
    grand_tenth_cases (A 9) (A 10) (carry A 9) (carry A (V - 11))
      hA9 (hA.2.2.1 10 (hAi 10 (by decide)))
      (carry_bounded A V hA.2.2.1 9 (Nat.le_of_lt (hAi 9 (by decide))))
      (carry_bounded A V hA.2.2.1 (V - 11) (Nat.sub_le V 11)) hPEmit10
  have hADelay10 : extended A V (V - 11) =
      (A 10 + carry A (V - 11)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update A V 10 (hAi 10 (by decide)) hA.2.2.2.1
  have hPEmit11 := folded_emission_overflow A V 11 (hAi 11 (by decide)) hGrowA
  rw [hAP 11 (Nat.lt_trans (hAi 11 (by decide)) (Nat.lt_succ_self V)),
    hADelay10] at hPEmit11
  have hP11Bound : P 11 ≤ 12 := by
    calc
      P 11 = (A 11 + carry A 11) % 10 +
          (A 10 + carry A (V - 11)) % 10 := hPEmit11
      _ ≤ 9 + 3 := Nat.add_le_add
        (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
        (delayed_two_eleven_bound (A 10) (carry A (V - 11)) hA10
          (carry_bounded A V hA.2.2.1 (V - 11) (Nat.sub_le V 11)))
  have hPLow11 : carry P 11 = 0 := by
    change (P 10 + carry P 10) / 10 = 0
    rw [hP10, hPLow10]
  have hPRec11 : carry P (W - 11) =
      (P 11 + carry P (W - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition P W 11 (hPi 11 (by decide)) hP.2.2.2.1).2
  have hPDelay10 : extended P W (W - 11) =
      (P 10 + carry P (W - 11)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update P W 10 (hPi 10 (by decide)) hP.2.2.2.1
  have hUEmit11 := folded_emission_overflow P W 11 (hPi 11 (by decide)) hGrowP
  rw [hPU 11 (Nat.lt_trans (hPi 11 (by decide)) (Nat.lt_succ_self W)),
    hU11, hPLow11, Nat.add_zero, hPDelay10, hP10, hPRec11] at hUEmit11
  have hP11 : P 11 = 4 :=
    predecessor_four (P 11) (carry P (W - 12)) hP11Bound
      (carry_bounded P W hP.2.2.1 (W - 12) (Nat.sub_le W 12)) hUEmit11
  have hALow11 : carry A 11 = (A 10 + carry A 10) / 10 := rfl
  have hAHigh11 : carry A (V - 11) =
      (A 11 + carry A (V - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition A V 11 (hAi 11 (by decide)) hA.2.2.2.1).2
  have hPEmit11' : 4 = (A 11 + (A 10 + carry A 10) / 10) % 10 +
      (A 10 + (A 11 + carry A (V - 12)) / 10) % 10 := by
    simpa only [hP11, hALow11, hAHigh11] using hPEmit11
  have hA11 : A 11 = 2 ∨ A 11 = 11 :=
    grand_eleventh_cases (A 10) (A 11) (carry A 10) (carry A (V - 12))
      hA10 (hA.2.2.1 11 (hAi 11 (by decide)))
      (carry_bounded A V hA.2.2.1 10 (Nat.le_of_lt (hAi 10 (by decide))))
      (carry_bounded A V hA.2.2.1 (V - 12) (Nat.sub_le V 12)) hPEmit11'
  have hALow12 : carry A 12 = (A 11 + carry A 11) / 10 := rfl
  have hAHigh12 : carry A (V - 12) =
      (A 12 + carry A (V - 13)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition A V 12 (hAi 12 (by decide)) hA.2.2.2.1).2
  have hADelay11 : extended A V (V - 12) =
      (A 11 + carry A (V - 12)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update A V 11 (hAi 11 (by decide)) hA.2.2.2.1
  have hPEmit12 := folded_emission_overflow A V 12 (hAi 12 (by decide)) hGrowA
  rw [hAP 12 (Nat.lt_trans (hAi 12 (by decide)) (Nat.lt_succ_self V)),
    hALow12, hADelay11, hAHigh12] at hPEmit12
  have hPLow12 : carry P 12 = 0 := by
    change (P 11 + carry P 11) / 10 = 0
    rw [hP11, hPLow11]
  have hPRec12 : carry P (W - 12) =
      (P 12 + carry P (W - 13)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition P W 12 (hPi 12 (by decide)) hP.2.2.2.1).2
  have hPDelay11 : extended P W (W - 12) =
      (P 11 + carry P (W - 12)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update P W 11 (hPi 11 (by decide)) hP.2.2.2.1
  have hUEmit12 := folded_emission_overflow P W 12 (hPi 12 (by decide)) hGrowP
  rw [hPU 12 (Nat.lt_trans (hPi 12 (by decide)) (Nat.lt_succ_self W)),
    hU12, hPLow12, Nat.add_zero, hPDelay11, hP11, hPRec12] at hUEmit12
  have hP12Bound : P 12 ≤ 12 := by
    calc
      P 12 = (A 12 + (A 11 + carry A 11) / 10) % 10 +
          (A 11 + (A 12 + carry A (V - 13)) / 10) % 10 := hPEmit12
      _ ≤ 9 + 3 := Nat.add_le_add
        (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
        (delayed_two_eleven_bound (A 11) ((A 12 + carry A (V - 13)) / 10)
          hA11 (by
            have hmax := hA.2.2.1 12 (hAi 12 (by decide))
            have hbit := carry_bounded A V hA.2.2.1 (V - 13) (Nat.sub_le V 13)
            omega))
  have hP12 : P 12 = 5 :=
    predecessor_five_after_four (P 12) (carry P (W - 13)) hP12Bound
      (carry_bounded P W hP.2.2.1 (W - 13) (Nat.sub_le W 13)) hUEmit12
  have hPLow13 : carry P 13 = 0 := by
    change (P 12 + carry P 12) / 10 = 0
    rw [hP12, hPLow12]
  have hPRec13 : carry P (W - 13) =
      (P 13 + carry P (W - 14)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition P W 13 (hPi 13 (by decide)) hP.2.2.2.1).2
  have hPDelay12 : extended P W (W - 13) =
      (P 12 + carry P (W - 13)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update P W 12 (hPi 12 (by decide)) hP.2.2.2.1
  have hUEmit13 := folded_emission_overflow P W 13 (hPi 13 (by decide)) hGrowP
  rw [hPU 13 (Nat.lt_trans (hPi 13 (by decide)) (Nat.lt_succ_self W)),
    hU13, hPLow13, Nat.add_zero, hPDelay12, hP12, hPRec13] at hUEmit13
  have hP13 : P 13 = 4 ∨ P 13 = 13 :=
    predecessor_four_or_thirteen (P 13) (carry P (W - 14))
      (hP.2.2.1 13 (hPi 13 (by decide)))
      (carry_bounded P W hP.2.2.1 (W - 14) (Nat.sub_le W 14)) hUEmit13
  have hPLow14 : carry P 14 = P 13 / 10 := by
    change (P 13 + carry P 13) / 10 = P 13 / 10
    rw [hPLow13, Nat.add_zero]
  have hPBit14 : carry P (W - 14) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 14) (Nat.sub_le W 14)
  have hMatched13 : P 13 = 4 + 9 * carry P (W - 13) ∧
      carry P 14 = carry P (W - 13) := by
    rcases hP13 with hp | hp
    · rw [hp] at hPRec13 hPLow14
      constructor <;> omega
    · rw [hp] at hPRec13 hPLow14
      constructor <;> omega
  have hStep14 := matched_zero_step P W 14 4 hP (by decide)
    (hPi 14 (by decide)) hGrowP hMatched13.1 hMatched13.2
    ((hPU 14 (by omega)).trans hU14)
  have hStep15 := matched_zero_step P W 15 0 hP (by decide)
    (by omega) hGrowP (by simpa only [Nat.zero_add] using hStep14.1)
    hStep14.2 ((hPU 15 (by omega)).trans hU15)
  have hW17 : 17 ≤ W := by
    by_cases hw : 17 ≤ W
    · exact hw
    · have hW16 : W = 16 := by omega
      have hs := hP.2.2.2.1 1 (by omega)
      rw [hP1, hW16] at hs
      change (6 : Nat) = P 14 at hs
      have hp14 := hStep14.1
      omega
  have hPBit15 : carry P (W - 15) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 15) (Nat.sub_le W 15)
  have hPBit16 : carry P (W - 16) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 16) (Nat.sub_le W 16)
  have hEmit16 := growing_emission_adjacent P W 16 hP hGrowP (by decide) (by omega)
  rw [hPU 16 (by omega)] at hEmit16
  have hU16 : U 16 ≤ 10 := by
    have hCases : carry P (W - 15) = 0 ∨ carry P (W - 15) = 1 := by omega
    rcases hCases with hzero | hone
    · have hp15 : P 15 = 0 := by
        simpa only [hzero, Nat.mul_zero] using hStep15.1
      have hl16 : carry P 16 = 0 := hStep15.2.trans hzero
      rw [hp15, hl16, Nat.add_zero, Nat.zero_add] at hEmit16
      have hm : P 16 % 10 < 10 := Nat.mod_lt _ (by decide)
      have hbmod : carry P (W - 16) % 10 = carry P (W - 16) :=
        Nat.mod_eq_of_lt (by omega)
      rw [hbmod] at hEmit16
      omega
    · have hp15 : P 15 = 9 := by
        simpa only [hone, Nat.mul_one] using hStep15.1
      have hl16 : carry P 16 = 1 := hStep15.2.trans hone
      have hRec15 : carry P (W - 15) =
          (P 15 + carry P (W - 16)) / 10 := by
        simpa only [Nat.sub_sub] using
          (folded_carry_transition P W 15 (by omega) hP.2.2.2.1).2
      have hback16 : carry P (W - 16) = 1 := by
        rw [hone, hp15] at hRec15
        omega
      rw [hp15, hl16, hback16] at hEmit16
      have hm : (P 16 + 1) % 10 < 10 := Nat.mod_lt _ (by decide)
      omega
  exact ⟨hW17, hU16⟩

private theorem nine_cut (b : Nat) (hb : b ≤ 1)
    (h : (9 + b) / 10 = 1) : b = 1 := by
  omega

private theorem residue_nine_cut (x b : Nat) (hx : x ≤ 18) (hb : b ≤ 1)
    (h : (x % 10 + b) / 10 = 1) : x = 9 ∧ b = 1 := by
  have hm : x % 10 < 10 := Nat.mod_lt x (by decide)
  omega

private theorem reflected_succ_index (L i : Nat) :
    (L + 1) - (i + 1) = L - i := by
  omega

private theorem reflected_previous_index (L i : Nat) :
    L - 1 - i = L - (i + 1) := by
  omega

private def NineState (q B : Nat → Nat) (L i : Nat) : Prop :=
  q i = 9 ∧ carry q i = 0 ∧
  carry q (L - i) = 1 ∧ carry B (L - i) = 1

/-- A one-column transport on two SAME complete symmetric rows. -/

private theorem nine_state_step
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hg : carry q L = 1)
    (hB : Admissible (L + 1) (nextColumns q L))
    (i : Nat) (hi : i + 1 < L)
    (hstate : NineState q (nextColumns q L) L i) :
    NineState q (nextColumns q L) L (i + 1) := by
  let B := nextColumns q L
  obtain ⟨hqi, hlow, hhigh, hBhigh⟩ := hstate
  have hi0 : i < L := Nat.lt_trans (Nat.lt_succ_self i) hi
  have hqbit : carry q (L - (i + 1)) ≤ 1 :=
    carry_bounded q L hq.2.2.1 (L - (i + 1)) (Nat.sub_le L (i + 1))
  have hBbit : carry B (L - (i + 1)) ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 (L - (i + 1))
      (Nat.le_trans (Nat.sub_le L (i + 1)) (Nat.le_succ L))
  have hqrec : carry q (L - i) =
      (q i + carry q (L - (i + 1))) / 10 := by
    simpa only [reflected_previous_index] using
      (folded_carry_transition q L i hi0 hq.2.2.2.1).2
  have hqnext : carry q (L - (i + 1)) = 1 := by
    apply nine_cut _ hqbit
    rw [hqi] at hqrec
    exact hqrec.symm.trans hhigh
  have hlownext : carry q (i + 1) = 0 := by
    change (q i + carry q i) / 10 = 0
    rw [hqi, hlow]
  have hdelay : extended q L (L - (i + 1)) = 0 := by
    have h := folded_delay_update q L i hi0 hq.2.2.2.1
    simpa only [reflected_previous_index, hqi, hqnext] using h
  have hBnext : B (i + 1) = q (i + 1) % 10 := by
    have h := folded_emission_overflow q L (i + 1) hi hg
    simpa only [B, hlownext, Nat.add_zero, hdelay] using h
  have hBrec : carry B (L - i) =
      (B (i + 1) + carry B (L - (i + 1))) / 10 := by
    have h := (folded_carry_transition B (L + 1) (i + 1)
      (Nat.lt_trans hi (Nat.lt_succ_self L)) hB.2.2.2.1).2
    simpa only [reflected_succ_index, Nat.add_sub_cancel] using h
  have hquot : (q (i + 1) % 10 + carry B (L - (i + 1))) / 10 = 1 := by
    rw [hBnext] at hBrec
    exact hBrec.symm.trans hBhigh
  obtain ⟨hqnine, hBnextcut⟩ :=
    residue_nine_cut (q (i + 1)) (carry B (L - (i + 1)))
      (hq.2.2.1 (i + 1) hi) hBbit hquot
  exact ⟨hqnine, hlownext, hqnext, hBnextcut⟩

/-- Such a nine state cannot persist in a finite symmetric row with q0=11. -/

private theorem growth_nine_impossible
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hg : carry q L = 1) (hq0 : q 0 = 11)
    (i : Nat) (hi : i < L)
    (hstate : NineState q (nextColumns q L) L i) : False := by
  have hB : Admissible (L + 1) (nextColumns q L) := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next q L hq
  have hprop : ∀ n, i + n < L → NineState q (nextColumns q L) L (i + n) := by
    intro n
    induction n with
    | zero =>
        intro _h
        exact hstate
    | succ n ih =>
        intro hn
        have hj : (i + n) + 1 < L := hn
        have hj0 : i + n < L := Nat.lt_trans (Nat.lt_succ_self (i + n)) hj
        have hnext := nine_state_step q L hq hg hB (i + n) hj (ih hj0)
        exact hnext
  have hlast : i + (L - 1 - i) = L - 1 := by omega
  have hlastbound : i + (L - 1 - i) < L := by omega
  have hlastnine : q (L - 1) = 9 := by
    have h := (hprop (L - 1 - i) hlastbound).1
    rw [hlast] at h
    exact h
  have hsym := hq.2.2.2.1 0 hq.1
  rw [Nat.sub_zero, hq0, hlastnine] at hsym
  exact (by decide : (11 : Nat) ≠ 9) hsym

private theorem nine_zero_cut (b : Nat) (_hb : b ≤ 1)
    (h : (9 + b) / 10 = 0) : b = 0 := by
  omega

private theorem companion_cut_zero
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hg : carry q L = 1) (hq0 : q 0 = 11) (hi : i < L)
    (hNine : q i = 9) (hLow : carry q i = 0)
    (hHigh : carry q (L - i) = 1) :
    carry (nextColumns q L) (L - i) = 0 := by
  have hB : Admissible (L + 1) (nextColumns q L) := by
    simpa only [nextWidth, hg, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next q L hq
  have hb : carry (nextColumns q L) (L - i) ≤ 1 :=
    carry_bounded (nextColumns q L) (L + 1) hB.2.2.1 (L - i) (by omega)
  by_cases hz : carry (nextColumns q L) (L - i) = 0
  · exact hz
  · have ho : carry (nextColumns q L) (L - i) = 1 := by omega
    exact False.elim (growth_nine_impossible q L hq hg hq0 i hi
      ⟨hNine, hLow, hHigh, ho⟩)

private theorem seventeen_double_large (x b : Nat)
    (hx : 17 ≤ x) (hX : x ≤ 18) (hb : b ≤ 1) :
    14 ≤ x % 10 + (x + b) % 10 := by
  omega

private theorem fourteen_shape_full (q9 q10 k : Nat)
    (h : TwelveSupport 14 q9 q10 k) :
    (q9 = 1 ∧ q10 = 9 ∧ k = 1) ∨
      (q9 = 2 ∧ q10 = 0 ∧ k = 0) := by
  simp only [TwelveSupport, twelveRows, List.mem_cons, List.not_mem_nil,
    Prod.mk.injEq, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals omega

private theorem physical_zero_impossible
    (U : Nat → Nat) (L : Nat) (hL : 18 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQad : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hQ0 : Q U L 0 = 11) (hQ9 : Q U L 9 = 1)
    (hQ10 : Q U L 10 = 9) (hQHigh10 : carry (Q U L) (L - 10) = 1)
    (hQ11 : Q U L 11 = 9) (hQ12 : Q U L 12 = 9)
    (hQ13 : Q U L 13 = 9) (hQ14 : Q U L 14 = 9)
    (hF : FourFourFifteenthSupport U L) (hZero : U 15 = 0)
    (hIncoming : U 16 ≤ 10)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9) :
    False := by
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hcB
  change carry C (L + 1) = 0 at hcC
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [C, nextWidth, hcB, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have hQLow10 : carry (Q U L) 10 = 0 := by
    have hb := carry_bounded (Q U L) L hQad.2.2.1 9 (by omega)
    change (Q U L 9 + carry (Q U L) 9) / 10 = 0
    rw [hQ9]
    omega
  have hQBit11 : carry (Q U L) (L - 11) ≤ 1 :=
    carry_bounded (Q U L) L hQad.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hQRec10 : carry (Q U L) (L - 10) =
      (Q U L 10 + carry (Q U L) (L - 11)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (Q U L) L 10 (by omega) hQad.2.2.2.1).2
  have hQHigh11 : carry (Q U L) (L - 11) = 1 := by
    rw [hQ10, hQHigh10] at hQRec10
    exact nine_cut _ hQBit11 hQRec10.symm
  have hQLow11 : carry (Q U L) 11 = 0 := by
    change (Q U L 10 + carry (Q U L) 10) / 10 = 0
    rw [hQ10, hQLow10]
  have hQBit12 : carry (Q U L) (L - 12) ≤ 1 :=
    carry_bounded (Q U L) L hQad.2.2.1 (L - 12) (Nat.sub_le L 12)
  have hQRec11 : carry (Q U L) (L - 11) =
      (Q U L 11 + carry (Q U L) (L - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (Q U L) L 11 (by omega) hQad.2.2.2.1).2
  have hQHigh12 : carry (Q U L) (L - 12) = 1 := by
    rw [hQ11, hQHigh11] at hQRec11
    exact nine_cut _ hQBit12 hQRec11.symm
  have hQLow12 : carry (Q U L) 12 = 0 := by
    change (Q U L 11 + carry (Q U L) 11) / 10 = 0
    rw [hQ11, hQLow11]
  have hQBit13 : carry (Q U L) (L - 13) ≤ 1 :=
    carry_bounded (Q U L) L hQad.2.2.1 (L - 13) (Nat.sub_le L 13)
  have hQRec12 : carry (Q U L) (L - 12) =
      (Q U L 12 + carry (Q U L) (L - 13)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (Q U L) L 12 (by omega) hQad.2.2.2.1).2
  have hQHigh13 : carry (Q U L) (L - 13) = 1 := by
    rw [hQ12, hQHigh12] at hQRec12
    exact nine_cut _ hQBit13 hQRec12.symm
  have hQLow13 : carry (Q U L) 13 = 0 := by
    change (Q U L 12 + carry (Q U L) 12) / 10 = 0
    rw [hQ12, hQLow12]
  have hQBit14 : carry (Q U L) (L - 14) ≤ 1 :=
    carry_bounded (Q U L) L hQad.2.2.1 (L - 14) (Nat.sub_le L 14)
  have hQRec13 : carry (Q U L) (L - 13) =
      (Q U L 13 + carry (Q U L) (L - 14)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (Q U L) L 13 (by omega) hQad.2.2.2.1).2
  have hQHigh14 : carry (Q U L) (L - 14) = 1 := by
    rw [hQ13, hQHigh13] at hQRec13
    exact nine_cut _ hQBit14 hQRec13.symm
  have hQLow14 : carry (Q U L) 14 = 0 := by
    change (Q U L 13 + carry (Q U L) 13) / 10 = 0
    rw [hQ13, hQLow13]
  have hQBit15 : carry (Q U L) (L - 15) ≤ 1 :=
    carry_bounded (Q U L) L hQad.2.2.1 (L - 15) (Nat.sub_le L 15)
  have hQRec14 : carry (Q U L) (L - 14) =
      (Q U L 14 + carry (Q U L) (L - 15)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (Q U L) L 14 (by omega) hQad.2.2.2.1).2
  have hQHigh15 : carry (Q U L) (L - 15) = 1 := by
    rw [hQ14, hQHigh14] at hQRec14
    exact nine_cut _ hQBit15 hQRec14.symm
  have hQLow15 : carry (Q U L) 15 = 0 := by
    change (Q U L 14 + carry (Q U L) 14) / 10 = 0
    rw [hQ14, hQLow14]
  have hBBack11 : carry B ((L + 1) - 11) = 0 := by
    have h := companion_cut_zero (Q U L) L 10 hQad hg hQ0 (by omega)
      hQ10 hQLow10 hQHigh10
    have hind : (L + 1) - 11 = L - 10 := by omega
    rw [hind]
    exact h
  have hB10 : B 10 = 11 := by
    simpa only [B, hQ10, hQLow10, hQ9, hQHigh10] using
      growing_emission_adjacent (Q U L) L 10 hQad hg (by decide) (by omega)
  have hBLow10 : carry B 10 ≤ 1 := carry_bounded B (L + 1) hB.2.2.1 10 (by omega)
  have hBLow11 : carry B 11 = 1 := by
    change (B 10 + carry B 10) / 10 = 1
    rw [hB10]
    omega
  have hC10 : C 10 ≤ 3 := by
    have he : C 10 = (B 10 + carry B 10) % 10 +
        (B 10 + carry B ((L + 1) - 11)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B (L + 1) 10 (by omega) hB.2.2.2.1 hcB
    rw [hB10, hBBack11] at he
    omega
  have hCLow11 : carry C 11 = 0 := by
    have hb := carry_bounded C (L + 1) hC.2.2.1 10 (by omega)
    change (C 10 + carry C 10) / 10 = 0
    omega
  have hB11 : B 11 = 9 := by
    simpa only [B, hQ11, hQLow11, hQ10, hQHigh11] using
      growing_emission_adjacent (Q U L) L 11 hQad hg (by decide) (by omega)
  have hBBit12 : carry B ((L + 1) - 12) ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 12) (Nat.sub_le _ _)
  have hBRec11 : carry B ((L + 1) - 11) =
      (B 11 + carry B ((L + 1) - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition B (L + 1) 11 (by omega) hB.2.2.2.1).2
  have hBBack12 : carry B ((L + 1) - 12) = 0 := by
    rw [hB11, hBBack11] at hBRec11
    exact nine_zero_cut _ hBBit12 hBRec11.symm
  have hC11 : C 11 = 9 := by
    have he : C 11 = (B 11 + carry B 11) % 10 +
        (B 11 + carry B ((L + 1) - 12)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B (L + 1) 11 (by omega) hB.2.2.2.1 hcB
    simpa only [hB11, hBLow11, hBBack12] using he
  have hBLow12 : carry B 12 = 1 := by
    change (B 11 + carry B 11) / 10 = 1
    rw [hB11, hBLow11]
  have hCLow12 : carry C 12 = 0 := by
    change (C 11 + carry C 11) / 10 = 0
    rw [hC11, hCLow11]
  have hB12 : B 12 = 9 := by
    simpa only [B, hQ12, hQLow12, hQ11, hQHigh12] using
      growing_emission_adjacent (Q U L) L 12 hQad hg (by decide) (by omega)
  have hBBit13 : carry B ((L + 1) - 13) ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 13) (Nat.sub_le _ _)
  have hBRec12 : carry B ((L + 1) - 12) =
      (B 12 + carry B ((L + 1) - 13)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition B (L + 1) 12 (by omega) hB.2.2.2.1).2
  have hBBack13 : carry B ((L + 1) - 13) = 0 := by
    rw [hB12, hBBack12] at hBRec12
    exact nine_zero_cut _ hBBit13 hBRec12.symm
  have hC12 : C 12 = 9 := by
    have he : C 12 = (B 12 + carry B 12) % 10 +
        (B 12 + carry B ((L + 1) - 13)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B (L + 1) 12 (by omega) hB.2.2.2.1 hcB
    simpa only [hB12, hBLow12, hBBack13] using he
  have hBLow13 : carry B 13 = 1 := by
    change (B 12 + carry B 12) / 10 = 1
    rw [hB12, hBLow12]
  have hCLow13 : carry C 13 = 0 := by
    change (C 12 + carry C 12) / 10 = 0
    rw [hC12, hCLow12]
  have hB13 : B 13 = 9 := by
    simpa only [B, hQ13, hQLow13, hQ12, hQHigh13] using
      growing_emission_adjacent (Q U L) L 13 hQad hg (by decide) (by omega)
  have hBBit14 : carry B ((L + 1) - 14) ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 14) (Nat.sub_le _ _)
  have hBRec13 : carry B ((L + 1) - 13) =
      (B 13 + carry B ((L + 1) - 14)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition B (L + 1) 13 (by omega) hB.2.2.2.1).2
  have hBBack14 : carry B ((L + 1) - 14) = 0 := by
    rw [hB13, hBBack13] at hBRec13
    exact nine_zero_cut _ hBBit14 hBRec13.symm
  have hC13 : C 13 = 9 := by
    have he : C 13 = (B 13 + carry B 13) % 10 +
        (B 13 + carry B ((L + 1) - 14)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B (L + 1) 13 (by omega) hB.2.2.2.1 hcB
    simpa only [hB13, hBLow13, hBBack14] using he
  have hBLow14 : carry B 14 = 1 := by
    change (B 13 + carry B 13) / 10 = 1
    rw [hB13, hBLow13]
  have hCLow14 : carry C 14 = 0 := by
    change (C 13 + carry C 13) / 10 = 0
    rw [hC13, hCLow13]
  have hB14 : B 14 = 9 := by
    simpa only [B, hQ14, hQLow14, hQ13, hQHigh14] using
      growing_emission_adjacent (Q U L) L 14 hQad hg (by decide) (by omega)
  have hBBit15 : carry B ((L + 1) - 15) ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 15) (Nat.sub_le _ _)
  have hBRec14 : carry B ((L + 1) - 14) =
      (B 14 + carry B ((L + 1) - 15)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition B (L + 1) 14 (by omega) hB.2.2.2.1).2
  have hBBack15 : carry B ((L + 1) - 15) = 0 := by
    rw [hB14, hBBack14] at hBRec14
    exact nine_zero_cut _ hBBit15 hBRec14.symm
  have hC14 : C 14 = 9 := by
    have he : C 14 = (B 14 + carry B 14) % 10 +
        (B 14 + carry B ((L + 1) - 15)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B (L + 1) 14 (by omega) hB.2.2.2.1 hcB
    simpa only [hB14, hBLow14, hBBack15] using he
  have hBLow15 : carry B 15 = 1 := by
    change (B 14 + carry B 14) / 10 = 1
    rw [hB14, hBLow14]
  have hCLow15 : carry C 15 = 0 := by
    change (C 14 + carry C 14) / 10 = 0
    rw [hC14, hCLow14]
  have hCBit15 : carry C ((L + 1) - 15) ≤ 1 :=
    carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 15) (Nat.sub_le _ _)
  have hCBit16 : carry C ((L + 1) - 16) ≤ 1 :=
    carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 16) (Nat.sub_le _ _)
  have hCBack15 : carry C ((L + 1) - 15) = 1 := by
    have he : nextColumns C (L + 1) 14 =
        (C 14 + carry C 14) % 10 + (C 14 + carry C ((L + 1) - 15)) % 10 := by
      simpa only [Nat.sub_sub] using
        folded_emission_no_overflow C (L + 1) 14 (by omega) hC.2.2.2.1 hcC
    rw [hC14, hCLow14] at he
    have hs := hsmall 14 (by omega)
    omega
  have hC15Lower : 9 ≤ C 15 := by
    have hr : carry C ((L + 1) - 15) =
        (C 15 + carry C ((L + 1) - 16)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition C (L + 1) 15 (by omega) hC.2.2.2.1).2
    rw [hCBack15] at hr
    omega
  obtain ⟨hULow15, hTLow15, hRLow15, _hU15Bound, hT15Form, _hQOne, _hQTwo⟩ := hF
  have ha16 : carry U (L - 16) ≤ 1 :=
    carry_bounded U L hU.2.2.1 (L - 16) (Nat.sub_le L 16)
  have hb16 : carry (T U L) (L - 16) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 16) (Nat.sub_le L 16)
  have hc16 : carry (R U L) (L - 16) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 16) (Nat.sub_le L 16)
  have hT15 : T U L 15 = carry U (L - 16) := by
    simpa only [hZero, Nat.mul_zero, Nat.zero_add] using hT15Form
  have hT15Small : T U L 15 ≤ 1 := by omega
  have hR15Form : R U L 15 = 2 * T U L 15 + 1 + carry (T U L) (L - 16) := by
    have he : R U L 15 = (T U L 15 + 1) % 10 +
        (T U L 15 + carry (T U L) (L - 16)) % 10 := by
      simpa only [R, Nat.sub_sub, hTLow15] using
        folded_emission_no_overflow (T U L) L 15 (by omega) hT.2.2.2.1 hcT
    have hlt1 : T U L 15 + 1 < 10 := by omega
    have hlt2 : T U L 15 + carry (T U L) (L - 16) < 10 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at he
    omega
  have hR15Small : R U L 15 ≤ 4 := by omega
  have hQ15Form : Q U L 15 = 2 * R U L 15 + 1 + carry (R U L) (L - 16) := by
    have he : Q U L 15 = (R U L 15 + 1) % 10 +
        (R U L 15 + carry (R U L) (L - 16)) % 10 := by
      simpa only [Q, Nat.sub_sub, hRLow15] using
        folded_emission_no_overflow (R U L) L 15 (by omega) hR.2.2.2.1 hcR
    have hlt1 : R U L 15 + 1 < 10 := by omega
    have hlt2 : R U L 15 + carry (R U L) (L - 16) < 10 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at he
    omega
  have hQBit16 : carry (Q U L) (L - 16) ≤ 1 :=
    carry_bounded (Q U L) L hQad.2.2.1 (L - 16) (Nat.sub_le L 16)
  have hQRec15 : carry (Q U L) (L - 15) =
      (Q U L 15 + carry (Q U L) (L - 16)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (Q U L) L 15 (by omega) hQad.2.2.2.1).2
  have hQ15Lower : 9 ≤ Q U L 15 := by
    rw [hQHigh15] at hQRec15
    omega
  have hA16 : carry U (L - 16) = 1 := by omega
  have hB16 : carry (T U L) (L - 16) = 1 := by omega
  have hT15One : T U L 15 = 1 := by omega
  have hR15Four : R U L 15 = 4 := by omega
  have hQ15Exact : Q U L 15 = 9 + carry (R U L) (L - 16) := by omega
  have hBBit16 : carry B ((L + 1) - 16) ≤ 1 :=
    carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 16) (Nat.sub_le _ _)
  have hCases : carry (R U L) (L - 16) = 1 ∨ carry (R U L) (L - 16) = 0 := by omega
  rcases hCases with hGamma | hGamma
  · have hQ15Ten : Q U L 15 = 10 := by omega
    have hB15Zero : B 15 = 0 := by
      simpa only [B, hQ15Ten, hQLow15, hQ14, hQHigh15] using
        growing_emission_adjacent (Q U L) L 15 hQad hg (by decide) (by omega)
    have he : C 15 = (B 15 + carry B 15) % 10 +
        (B 15 + carry B ((L + 1) - 16)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B (L + 1) 15 (by omega) hB.2.2.2.1 hcB
    rw [hB15Zero, hBLow15] at he
    omega
  · have hQ15Nine : Q U L 15 = 9 := by omega
    have hB15Nine : B 15 = 9 := by
      simpa only [B, hQ15Nine, hQLow15, hQ14, hQHigh15] using
        growing_emission_adjacent (Q U L) L 15 hQad hg (by decide) (by omega)
    have hBBack16 : carry B ((L + 1) - 16) = 0 := by
      have hr : carry B ((L + 1) - 15) =
          (B 15 + carry B ((L + 1) - 16)) / 10 := by
        simpa only [Nat.sub_sub] using
          (folded_carry_transition B (L + 1) 15 (by omega) hB.2.2.2.1).2
      rw [hBBack15, hB15Nine] at hr
      exact nine_zero_cut _ hBBit16 hr.symm
    have hC15Nine : C 15 = 9 := by
      have he : C 15 = (B 15 + carry B 15) % 10 +
          (B 15 + carry B ((L + 1) - 16)) % 10 := by
        simpa only [C, Nat.sub_sub] using
          folded_emission_no_overflow B (L + 1) 15 (by omega) hB.2.2.2.1 hcB
      simpa only [hB15Nine, hBLow15, hBBack16] using he
    have hBLow16 : carry B 16 = 1 := by
      change (B 15 + carry B 15) / 10 = 1
      rw [hB15Nine, hBLow15]
    have hCLow16 : carry C 16 = 0 := by
      change (C 15 + carry C 15) / 10 = 0
      rw [hC15Nine, hCLow15]
    have hULow16 : carry U 16 = 0 := by
      change (U 15 + carry U 15) / 10 = 0
      rw [hZero, hULow15]
    have hTLow16 : carry (T U L) 16 = 0 := by
      change (T U L 15 + carry (T U L) 15) / 10 = 0
      rw [hT15One, hTLow15]
    have hRLow16 : carry (R U L) 16 = 0 := by
      change (R U L 15 + carry (R U L) 15) / 10 = 0
      rw [hR15Four, hRLow15]
    have ha17 : carry U (L - 17) ≤ 1 :=
      carry_bounded U L hU.2.2.1 (L - 17) (Nat.sub_le L 17)
    have hb17 : carry (T U L) (L - 17) ≤ 1 :=
      carry_bounded (T U L) L hT.2.2.1 (L - 17) (Nat.sub_le L 17)
    have hc17 : carry (R U L) (L - 17) ≤ 1 :=
      carry_bounded (R U L) L hR.2.2.1 (L - 17) (Nat.sub_le L 17)
    have hURec16 : carry U (L - 16) = (U 16 + carry U (L - 17)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition U L 16 (by omega) hU.2.2.2.1).2
    have hTRec16 : carry (T U L) (L - 16) =
        (T U L 16 + carry (T U L) (L - 17)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition (T U L) L 16 (by omega) hT.2.2.2.1).2
    have hU16Lower : 9 ≤ U 16 := by
      rw [hA16] at hURec16
      omega
    have hT16Lower : 9 ≤ T U L 16 := by
      rw [hB16] at hTRec16
      omega
    have hT16Form : T U L 16 = U 16 % 10 + (U 16 + carry U (L - 17)) % 10 := by
      simpa only [T, Nat.sub_sub, hULow16, Nat.add_zero] using
        folded_emission_no_overflow U L 16 (by omega) hU.2.2.2.1 hcU
    have hU16Nine : U 16 = 9 := by
      by_cases hn : U 16 = 9
      · exact hn
      · have ht : U 16 = 10 := by omega
        rw [ht] at hT16Form
        omega
    have hA17 : carry U (L - 17) = 1 := by
      rw [hA16, hU16Nine] at hURec16
      exact nine_cut _ ha17 hURec16.symm
    have hT16Nine : T U L 16 = 9 := by
      simpa only [hU16Nine, hA17] using hT16Form
    have hB17 : carry (T U L) (L - 17) = 1 := by
      rw [hB16, hT16Nine] at hTRec16
      exact nine_cut _ hb17 hTRec16.symm
    have hR16Nine : R U L 16 = 9 := by
      have he : R U L 16 = (T U L 16 + carry (T U L) 16) % 10 +
          (T U L 16 + carry (T U L) (L - 17)) % 10 := by
        simpa only [R, Nat.sub_sub] using
          folded_emission_no_overflow (T U L) L 16 (by omega) hT.2.2.2.1 hcT
      simpa only [hT16Nine, hTLow16, hB17] using he
    have hC17 : carry (R U L) (L - 17) = 0 := by
      have hr : carry (R U L) (L - 16) =
          (R U L 16 + carry (R U L) (L - 17)) / 10 := by
        simpa only [Nat.sub_sub] using
          (folded_carry_transition (R U L) L 16 (by omega) hR.2.2.2.1).2
      rw [hGamma, hR16Nine] at hr
      exact nine_zero_cut _ hc17 hr.symm
    have hQ16Eighteen : Q U L 16 = 18 := by
      have he : Q U L 16 = (R U L 16 + carry (R U L) 16) % 10 +
          (R U L 16 + carry (R U L) (L - 17)) % 10 := by
        simpa only [Q, Nat.sub_sub] using
          folded_emission_no_overflow (R U L) L 16 (by omega) hR.2.2.2.1 hcR
      simpa only [hR16Nine, hRLow16, hC17] using he
    have hQHigh16 : carry (Q U L) (L - 16) = 1 := by
      rw [hQHigh15, hQ15Nine] at hQRec15
      exact nine_cut _ hQBit16 hQRec15.symm
    have hQLow16 : carry (Q U L) 16 = 0 := by
      change (Q U L 15 + carry (Q U L) 15) / 10 = 0
      rw [hQ15Nine, hQLow15]
    have hB16Eight : B 16 = 8 := by
      simpa only [B, hQ16Eighteen, hQLow16, hQ15Nine, hQHigh16] using
        growing_emission_adjacent (Q U L) L 16 hQad hg (by decide) (by omega)
    have hBBit17 : carry B ((L + 1) - 17) ≤ 1 :=
      carry_bounded B (L + 1) hB.2.2.1 ((L + 1) - 17) (Nat.sub_le _ _)
    have hCBit17 : carry C ((L + 1) - 17) ≤ 1 :=
      carry_bounded C (L + 1) hC.2.2.1 ((L + 1) - 17) (Nat.sub_le _ _)
    have hC16Bounds : 17 ≤ C 16 ∧ C 16 ≤ 18 := by
      have he : C 16 = (B 16 + carry B 16) % 10 +
          (B 16 + carry B ((L + 1) - 17)) % 10 := by
        simpa only [C, Nat.sub_sub] using
          folded_emission_no_overflow B (L + 1) 16 (by omega) hB.2.2.2.1 hcB
      rw [hB16Eight, hBLow16] at he
      constructor <;> omega
    have hEmitD16 : nextColumns C (L + 1) 16 =
        C 16 % 10 + (C 16 + carry C ((L + 1) - 17)) % 10 := by
      simpa only [Nat.sub_sub, hCLow16, Nat.add_zero] using
        folded_emission_no_overflow C (L + 1) 16 (by omega) hC.2.2.2.1 hcC
    have hLarge := seventeen_double_large (C 16) (carry C ((L + 1) - 17))
      hC16Bounds.1 hC16Bounds.2 hCBit17
    rw [← hEmitD16] at hLarge
    have hSmall := hsmall 16 (by omega)
    omega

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

private theorem actual_incoming_zero_bound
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
    columnSum d L 10 = 14 → columnSum d L 11 = 9 →
    columnSum d L 12 = 9 → columnSum d L 13 = 9 →
    columnSum d L 14 = 4 → columnSum d L 15 = 0 →
    18 ≤ L ∧ columnSum d L 16 ≤ 10 := by
  intro hUfour hUfive hUseven hUeight hUnine hU10 hU11 hU12 hU13 hU14 hU15
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive, _hUsix, _hAzero, _hBzero, _hCone, _hDone,
        _hQthree, _hQfour, _hQfive, _hQlarge, _hLten, _hNextCases,
        a, p, V, W, ha, hp, hVeight, hWV, hLW, hGrowA, hGrowP,
        hAP, hPU, hGrand, hPred, _hPcut⟩ := hEight
      have hAad : Admissible V (columnSum a V) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
      have hPad : Admissible W (columnSum p W) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
      have hGrand' : [columnSum a V 0, columnSum a V 1, columnSum a V 2, columnSum a V 3,
          columnSum a V 4, columnSum a V 5, columnSum a V 6, columnSum a V 7] = [9,16,11,9,7,2,9,11] := by
        simpa only [hUseven] using hGrand
      have hPred' : [columnSum p W 0, columnSum p W 1, columnSum p W 2, columnSum p W 3,
          columnSum p W 4, columnSum p W 5, columnSum p W 6, columnSum p W 7] = [10,6,9,1,17,9,12,1] := by
        simpa only [hUseven] using hPred
      obtain ⟨hA0,hA1,hA2,hA3,hA4,hA5,hA6,hA7⟩ :=
        first_eight_coordinates (columnSum a V) 9 16 11 9 7 2 9 11 hGrand'
      obtain ⟨hP0,hP1,hP2,hP3,hP4,hP5,hP6,hP7⟩ :=
        first_eight_coordinates (columnSum p W) 10 6 9 1 17 9 12 1 hPred'
      have hV15 : 15 ≤ V := grand_width_fifteen (columnSum a V) V 4 hAad hVeight
        (by decide) hA1 hA2 hA4 hA5 hA6 hA7
      have hV14 : 14 ≤ V := Nat.le_trans (by decide : 14 ≤ 15) hV15
      have hW16 : 16 ≤ W := by omega
      have hIncoming := incoming_four_nine
        (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hV15 hWV hGrowA hGrowP
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7
        hAP hPU hUeight
      obtain ⟨hA8,hP8,_hP9lo,_hP9hi,_h9,_h14,_h16,h17,_h18⟩ := hIncoming
      obtain ⟨hP9,hPHigh10⟩ := h17 hUnine
      have hALow8 : carry (columnSum a V) 8 = 1 := by
        simp only [carry,hA0,hA1,hA2,hA3,hA4,hA5,hA6,hA7]
      have hPLow8 : carry (columnSum p W) 8 = 0 := by
        simp only [carry,hP0,hP1,hP2,hP3,hP4,hP5,hP6,hP7]
      obtain ⟨hW17,hBound⟩ := incoming_zero_sixteenth_bound
        (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hV14 hW16 hGrowA hGrowP hAP hPU
        hA8 hALow8 hP8 hPLow8 hP9 hPHigh10 hP1
        hU10 hU11 hU12 hU13 hU14 hU15
      exact ⟨by omega,hBound⟩
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

theorem actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_zero_exclusion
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
    (columnSum d L 10 = 14 → columnSum d L 14 = 4 →
      FourFourFifteenthSupport (columnSum d L) L)
    ) ∧
    (columnSum d L 10 = 14 → columnSum d L 14 = 4 →
      1 ≤ columnSum d L 15) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenFourteenFourFifteenthSupport.actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hOld, ?_⟩
  intro hUten hUfourteen
  by_cases hZero : columnSum d L 15 = 0
  · have hF := hOld.2 hUten hUfourteen
    have hTwelve : TwelveSupport 14 (Q (columnSum d L) L 9)
        (Q (columnSum d L) L 10) (carry (Q (columnSum d L) L) (L - 10)) := by
      simpa only [hUten] using hOld.1.1.1.1.1.2.1
    have hShape := fourteen_shape_full _ _ _ hTwelve
    rcases hShape with ⟨hq9,hq10,hqcut⟩ | ⟨hq9,_hq10,_hqcut⟩
    · have hPlateau := hOld.1.1.1.1.2 hUten
      have hThird := hOld.1.1.1.2 hUten
      have hFourth := hOld.1.1.2 hUten
      obtain ⟨hU11,hU12,_hT11,_hT12,_hR11,_hR12,_ha12,_ha13,_hb12,_hb13,hJoinTwo⟩ := hPlateau
      obtain ⟨hU13,_hT13,_hR13,_ha14,_hb14,hJoinThree⟩ := hThird
      have hQPair : Q (columnSum d L) L 11 = 9 ∧ Q (columnSum d L) L 12 = 9 := by
        rcases hJoinTwo with ⟨_h,q11,q12,_c11,_c12⟩ | ⟨h,_q11,_q12,_c11,_c12⟩
        · exact ⟨q11,q12⟩
        · omega
      have hQ13 : Q (columnSum d L) L 13 = 9 := by
        rcases hJoinThree with ⟨_h,q13,_c13⟩ | ⟨h,_q13,_c13⟩
        · exact q13
        · omega
      have hQ14 : Q (columnSum d L) L 14 = 9 := by
        rcases hFourth with hRegular | hThree
        · rcases hRegular.2.2.2.2.2 with ⟨_h,q14,_c14⟩ | ⟨h,_q14,_c14⟩
          · exact q14
          · omega
        · have hWrong : columnSum d L 14 = 3 := hThree.1
          omega
      have hIncoming := actual_incoming_zero_bound
        t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
        hUfour hUfive hUseven hUeight hUnine hUten hU11 hU12 hU13 hUfourteen hZero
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
      obtain ⟨hB,hsmall⟩ := actual_growing_data
        t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
      exact False.elim (physical_zero_impossible (columnSum d L) L hIncoming.1
        hUad hTad hRad hQad hB hcU hcT hcR hg h0 h1 hQ hq9 hq10 hqcut
        hQPair.1 hQPair.2 hQ13 hQ14 hF hZero hIncoming.2 hsmall)
    · have hLower := hF.2.2.2.2.2.2 hq9
      omega
  · omega

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_zero_exclusion

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion
