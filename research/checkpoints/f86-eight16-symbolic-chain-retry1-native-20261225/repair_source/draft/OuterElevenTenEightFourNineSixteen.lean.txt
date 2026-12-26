import P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext

/-!
SOURCE_ONLY_UNCOMPILED. Actual Eight16 incoming and tenth-index support.
The original seventeen binders and fourteen premises are unchanged.
All five branch conditions remain implications in the conclusion.
Only accepted Eight49 is imported. Private transport text from a separate
reviewed source is copied with exact provenance, never imported as an
unaccepted theorem. No numerical model, old enumeration, or Lean process
has been run for this source. Every incoming edge uses the same actual
grandpredecessor and predecessor. Q2=7 is obtained from the accepted
canonical successor theorem before deriving low carry Q9=0.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- Necessary joint (U10,Q9) support; no row existence is asserted. -/
def SixteenTenthSupport (w q : Nat) : Prop :=
  (w = 9 ∧ q = 10) ∨ (w = 9 ∧ q = 11) ∨
  (w = 11 ∧ q = 14) ∨ (w = 12 ∧ q = 14) ∨ (w = 13 ∧ q = 14) ∨
  (w = 14 ∧ q = 14) ∨ (w = 14 ∧ q = 15) ∨
  (w = 15 ∧ q = 15) ∨ (w = 16 ∧ q = 15) ∨ (w = 16 ∧ q = 16) ∨
  (w = 17 ∧ q = 16) ∨ (w = 18 ∧ q = 16)

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by
  omega

#check bit_cases

private theorem width_bounds (V W L : Nat) (hV : 15 ≤ V)
    (hWV : W = V + 1) (hLW : L = W + 1) : 16 ≤ W ∧ 17 ≤ L := by
  omega

#check width_bounds

private theorem at_most_ten_lt (L i : Nat) (hL : 15 ≤ L) (hi : i ≤ 10) :
    i < L := by
  omega

#check at_most_ten_lt

private theorem at_most_ten_le (L i : Nat) (hL : 15 ≤ L) (hi : i ≤ 10) :
    i ≤ L := by
  omega

#check at_most_ten_le

private theorem weaken_width (L : Nat) (hL : 17 ≤ L) : 15 ≤ L := by
  omega

#check weaken_width

private theorem next_width_bound (L : Nat) (hL : 17 ≤ L) : 15 ≤ L + 1 := by
  omega

#check next_width_bound

private theorem row_bit (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (i : Nat) (hi : i ≤ L) : carry q i ≤ 1 :=
  carry_bounded q L hq.2.2.1 i hi

#check row_bit

private theorem low_step (q : Nat → Nat) (i : Nat) :
    carry q (i + 1) = (q i + carry q i) / 10 := by
  rfl

#check low_step

private theorem high_step (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) :
    carry q (L - i) = (q i + carry q (L - (i + 1))) / 10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    (folded_carry_transition q L i hi hq.2.2.2.1).2

#check high_step

private theorem ng_step (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : Admissible L q) (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - (i + 1))) % 10 := by
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using
    folded_emission_no_overflow q L i hi hq.2.2.2.1 hc

#check ng_step

private theorem grow_step (q : Nat → Nat) (L i : Nat)
    (hi : i + 1 < L) (hq : Admissible L q) (hc : carry q L = 1) :
    nextColumns q L (i + 1) =
      (q (i + 1) + carry q (i + 1)) % 10 +
      (q i + carry q (L - (i + 1))) % 10 := by
  have hi' : i < L := Nat.lt_trans (Nat.lt_succ_self i) hi
  have he := folded_emission_overflow q L (i + 1) hi hc
  rw [folded_delay_update q L i hi' hq.2.2.2.1] at he
  simpa only [Nat.sub_sub, Nat.add_comm 1 i] using he

#check grow_step

private theorem small_sum_div (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := by
  omega

#check small_sum_div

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

#check first_eight_coordinates

/-- The width is forced by symmetry of the SAME grandpredecessor. -/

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

#check grand_width_fifteen

private theorem delayed_eleven_bound (b : Nat) (hb : b ≤ 1) :
    (11 + b) % 10 ≤ 2 := by
  omega

#check delayed_eleven_bound

private theorem incoming_nine_from_one (p b : Nat) (hp : p ≤ 11) (hb : b ≤ 1)
    (he : 9 = p % 10 + (1 + (p + b) / 10) % 10) : p = 8 := by
  have hl : p / 10 = 0 ∨ p / 10 = 1 := by omega
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh <;> omega

#check incoming_nine_from_one

private theorem incoming_eight_from_eleven (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 1)
    (he : 8 = (a + 1) % 10 + (11 + (a + b) / 10) % 10) :
    a = 6 ∨ a = 15 := by
  have hl : (a + 1) / 10 = 0 ∨ (a + 1) / 10 = 1 := by omega
  have hh : (a + b) / 10 = 0 ∨ (a + b) / 10 = 1 := by omega
  rcases hl with hl | hl <;> rcases hh with hh | hh <;> omega

#check incoming_eight_from_eleven

private theorem delayed_six_fifteen (a b : Nat) (ha : a = 6 ∨ a = 15) (hb : b ≤ 1) :
    5 ≤ (a + b) % 10 ∧ (a + b) % 10 ≤ 7 := by
  rcases ha with rfl | rfl <;> omega

#check delayed_six_fifteen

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

#check incoming_ninth_coupling

/-- Only the supplied SAME canonical A -> P -> U growing edges are used. -/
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

#check incoming_four_nine

/-- A small scalar consequence of the actual ninth growing emission. -/
private theorem a9_from_eight (x z b : Nat)
    (hx : x = 6 ∨ x = 15) (hz : z ≤ 18) (hb : b ≤ 1)
    (he : 8 = (z + (x + 1) / 10) % 10 + (x + (z + b) / 10) % 10) :
    z = 2 ∨ z = 11 := by
  have hh : (z + b) / 10 = 0 ∨ (z + b) / 10 = 1 := by omega
  rcases hx with rfl | rfl
  · change 8 = z % 10 + (6 + (z + b) / 10) % 10 at he
    rcases hh with hh | hh <;> rw [hh] at he <;> omega
  · change 8 = (z + 1) % 10 + (15 + (z + b) / 10) % 10 at he
    rcases hh with hh | hh <;> rw [hh] at he <;> omega

#check a9_from_eight

private theorem delayed_two_eleven (x b : Nat)
    (hx : x = 2 ∨ x = 11) (hb : b ≤ 1) :
    1 ≤ (x + b) % 10 ∧ (x + b) % 10 ≤ 3 := by
  rcases hx with rfl | rfl <;> omega

#check delayed_two_eleven

private theorem positive_sum_bound (p x y : Nat)
    (hx : x ≤ 9) (hy0 : 1 ≤ y) (hy1 : y ≤ 3) (he : p = x + y) :
    1 ≤ p ∧ p ≤ 12 := by omega

#check positive_sum_bound

private theorem eight_bit_mod (b : Nat) (hb : b ≤ 1) :
    (8 + b) % 10 = 8 + b := by omega

#check eight_bit_mod

private theorem incoming_tenth_lower (p b w : Nat)
    (hp0 : 1 ≤ p) (hp1 : p ≤ 12) (hb : b ≤ 1)
    (he : w = p % 10 + 8 + (p + b) / 10) : 9 ≤ w := by
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  rcases hh with hh | hh <;> omega

#check incoming_tenth_lower

/-- No independent prefix is introduced: both growing edges are supplied
for the SAME A, P, and U. The low carries come from the retained prefixes. -/
private theorem incoming_sixteen
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 15 ≤ V) (hWV : W = V + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hALow8 : carry A 8 = 1) (hPLow8 : carry P 8 = 0)
    (hA8 : A 8 = 6 ∨ A 8 = 15) (hP8 : P 8 = 8) (hP9 : P 9 = 8)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i) :
    (A 9 = 2 ∨ A 9 = 11) ∧ 1 ≤ P 10 ∧ P 10 ≤ 12 ∧
    carry A 9 = (A 8 + 1) / 10 ∧ carry P 9 = 0 ∧ carry P 10 = 0 ∧
    U 10 = P 10 % 10 + 8 + carry P (W - 10) ∧
    carry P (W - 10) = (P 10 + carry P (W - 11)) / 10 ∧
    9 ≤ U 10 := by
  have hW : 15 ≤ W := by omega
  have hi9A : 9 < V := at_most_ten_lt V 9 hV (by decide)
  have hi10A : 10 < V := at_most_ten_lt V 10 hV (by decide)
  have hi10P : 10 < W := at_most_ten_lt W 10 hW (by decide)
  have hALow9 : carry A 9 = (A 8 + 1) / 10 := by
    rw [low_step A 8, hALow8]
  have hAHigh9 := high_step A V 9 hi9A hA
  have hAcut10 := row_bit A V hA (V - 10) (Nat.sub_le V 10)
  have hA9emit := grow_step A V 8 hi9A hA hGrowA
  rw [hAP 9 (Nat.lt_trans hi9A (Nat.lt_succ_self V)), hP9,
    hALow9, hAHigh9] at hA9emit
  have hA9 := a9_from_eight (A 8) (A 9) (carry A (V - 10))
    hA8 (hA.2.2.1 9 hi9A) hAcut10 hA9emit
  have hP10emit := grow_step A V 9 hi10A hA hGrowA
  rw [hAP 10 (Nat.lt_trans hi10A (Nat.lt_succ_self V))] at hP10emit
  have hDigit : (A 10 + carry A 10) % 10 ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hDelay := delayed_two_eleven (A 9) (carry A (V - 10)) hA9 hAcut10
  have hP10range := positive_sum_bound (P 10)
    ((A 10 + carry A 10) % 10) ((A 9 + carry A (V - 10)) % 10)
    hDigit hDelay.1 hDelay.2 hP10emit
  have hPLow9 : carry P 9 = 0 := by
    rw [low_step P 8, hP8, hPLow8]
  have hPLow10 : carry P 10 = 0 := by
    rw [low_step P 9, hP9, hPLow9]
  have hPcut10 := row_bit P W hP (W - 10) (Nat.sub_le W 10)
  have hPcut11 := row_bit P W hP (W - 11) (Nat.sub_le W 11)
  have hPHigh10 := high_step P W 10 hi10P hP
  have hU10 : U 10 = P 10 % 10 + 8 + carry P (W - 10) := by
    have h := grow_step P W 9 hi10P hP hGrowP
    rw [hPU 10 (Nat.lt_trans hi10P (Nat.lt_succ_self W)), hPLow10,
      hP9, Nat.add_zero, eight_bit_mod _ hPcut10, ← Nat.add_assoc] at h
    exact h
  have hU10lo : 9 ≤ U 10 := incoming_tenth_lower
    (P 10) (carry P (W - 11)) (U 10)
    hP10range.1 hP10range.2 hPcut11 (by rw [← hPHigh10]; exact hU10)
  exact ⟨hA9, hP10range.1, hP10range.2, hALow9, hPLow9,
    hPLow10, hU10, hPHigh10, hU10lo⟩

#check incoming_sixteen

private theorem sixteen_div (a : Nat) (ha : a ≤ 1) :
    (16 + a) / 10 = 1 := by omega

#check sixteen_div

private theorem twelve_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (12 + a + b) / 10 = 1 := by omega

#check twelve_div

private theorem first_sixteen (a : Nat) (ha : a ≤ 1) :
    (16 + 0) % 10 + (16 + a) % 10 = 12 + a := by omega

#check first_sixteen

private theorem second_sixteen (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (12 + a + 0) % 10 + (12 + a + b) % 10 = 4 + 2 * a + b := by omega

#check second_sixteen

private theorem third_sixteen (a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    (4 + 2 * a + b + 1) % 10 + (4 + 2 * a + b + c) % 10 =
      9 + 4 * a + 2 * b + c := by omega

#check third_sixteen

private theorem six_emission (b : Nat) (hb : b ≤ 1) :
    (6 + b) % 10 + (6 + 1) % 10 = 13 + b := by omega

#check six_emission

private theorem thirteen_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (13 + a + b) / 10 = 1 := by omega

#check thirteen_div

private theorem four_div (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    (4 + 2 * a + b + 1) / 10 = 0 := by omega

#check four_div

/-- This small lemma isolates the only potentially forbidden Q9 value.
Every quotient belongs to the supplied SAME-row transition. -/
private theorem nine_boundary_scalar
    (w u v s x r a b c q z : Nat)
    (hw : 9 ≤ w) (hu : u ≤ 1) (hs : s ≤ 1) (hr : r ≤ 1)
    (ha : a = (w + u) / 10)
    (hv : v = (w + 1) % 10 + (w + u) % 10)
    (hb : b = (v + s) / 10)
    (hx : x = (v + 1) % 10 + (v + s) % 10)
    (hc : c = (x + r) / 10)
    (hq : q = 9 + 4 * a + 2 * b + c)
    (hz : z = x % 10 + (x + r) % 10) (hq9 : q = 9) :
    w = 9 ∧ u = 0 ∧ v = 9 ∧ s = 0 ∧ x = 9 ∧ r = 0 ∧ z = 18 := by
  have hzero : a = 0 ∧ b = 0 ∧ c = 0 := by
    clear hv hx hz ha hb hc
    omega
  have hwu : w = 9 ∧ u = 0 := by
    have h := hzero.1
    clear hv hx hz hb hc hq hq9
    omega
  have hv9 : v = 9 := by rw [hwu.1, hwu.2] at hv; exact hv
  have hs0 : s = 0 := by
    have h := hzero.2.1
    clear ha hx hc hq hz hq9
    omega
  have hx9 : x = 9 := by rw [hv9, hs0] at hx; exact hx
  have hr0 : r = 0 := by
    have h := hzero.2.2
    clear ha hv hb hq hz hq9
    omega
  have hz18 : z = 18 := by rw [hx9, hr0] at hz; exact hz
  exact ⟨hwu.1, hwu.2, hv9, hs0, hx9, hr0, hz18⟩

#check nine_boundary_scalar

/-- Ten explicit digit values and three actual carry bits. This is a
small symbolic proof split, not a new model or an inverse census. -/
private theorem twelve_pair_scalar
    (w u v s x r a b c q : Nat)
    (hw0 : 9 ≤ w) (hw1 : w ≤ 18)
    (hu : u ≤ 1) (hs : s ≤ 1) (hr : r ≤ 1)
    (ha : a = (w + u) / 10)
    (hv : v = (w + 1) % 10 + (w + u) % 10)
    (hb : b = (v + s) / 10)
    (hx : x = (v + 1) % 10 + (v + s) % 10)
    (hc : c = (x + r) / 10)
    (hq : q = 9 + 4 * a + 2 * b + c)
    (hallowed : q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 14 ∨ q = 15 ∨ q = 16)
    (hnot : q ≠ 9) : SixteenTenthSupport w q := by
  have hw : w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨
      w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18 := by
    clear hu hs hr ha hv hb hx hc hq hallowed hnot
    omega
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases bit_cases u hu with rfl | rfl
  all_goals rcases bit_cases s hs with rfl | rfl
  all_goals rcases bit_cases r hr with rfl | rfl
  all_goals subst a
  all_goals subst v
  all_goals subst b
  all_goals subst x
  all_goals subst c
  all_goals subst q
  all_goals unfold SixteenTenthSupport
  all_goals revert hallowed hnot
  all_goals decide

#check twelve_pair_scalar

private theorem actual_tail_equations
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L))
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hU5 : U 5 = 8) (hU6 : U 6 = 3) (hU7 : U 7 = 4)
    (hU8 : U 8 = 9) (hU9 : U 9 = 16) :
    Q U L 9 = 9 + 4 * carry U (L - 10) +
      2 * carry (T U L) (L - 10) + carry (R U L) (L - 10) ∧
    T U L 10 = (U 10 + 1) % 10 + (U 10 + carry U (L - 11)) % 10 ∧
    R U L 10 = (T U L 10 + 1) % 10 +
      (T U L 10 + carry (T U L) (L - 11)) % 10 ∧
    Q U L 10 = (R U L 10 + 0) % 10 +
      (R U L 10 + carry (R U L) (L - 11)) % 10 := by
  have hL15 := weaken_width L hL
  have hi6 : 6 < L := at_most_ten_lt L 6 hL15 (by decide)
  have hi7 : 7 < L := at_most_ten_lt L 7 hL15 (by decide)
  have hi8 : 8 < L := at_most_ten_lt L 8 hL15 (by decide)
  have hi9 : 9 < L := at_most_ten_lt L 9 hL15 (by decide)
  have hi10 : 10 < L := at_most_ten_lt L 10 hL15 (by decide)
  let a := carry U (L - 10)
  let b := carry (T U L) (L - 10)
  let c := carry (R U L) (L - 10)
  have ha : a ≤ 1 := row_bit U L hU (L - 10) (Nat.sub_le L 10)
  have hb : b ≤ 1 := row_bit (T U L) L hT (L - 10) (Nat.sub_le L 10)
  have hc : c ≤ 1 := row_bit (R U L) L hR (L - 10) (Nat.sub_le L 10)
  have hU5bit := row_bit U L hU 5 (at_most_ten_le L 5 hL15 (by decide))
  have hULow6 : carry U 6 = 0 := by
    change (U 5 + carry U 5) / 10 = 0
    rw [hU5]
    exact small_sum_div 8 (carry U 5) (by decide) hU5bit
  have hULow7 : carry U 7 = 0 := by
    rw [low_step U 6, hU6, hULow6]
  have hULow8 : carry U 8 = 0 := by
    rw [low_step U 7, hU7, hULow7]
  have hULow9 : carry U 9 = 0 := by
    rw [low_step U 8, hU8, hULow8]
  have hULow10 : carry U 10 = 1 := by
    rw [low_step U 9, hU9, hULow9]
  have hUHigh9 : carry U (L - 9) = 1 := by
    have h := high_step U L 9 hi9 hU
    rw [hU9] at h
    exact h.trans (sixteen_div a ha)
  have hUHigh8 : carry U (L - 8) = 1 := by
    rw [high_step U L 8 hi8 hU, hU8, hUHigh9]
  have hUHigh7 : carry U (L - 7) = 0 := by
    rw [high_step U L 7 hi7 hU, hU7, hUHigh8]
  have hT6 : T U L 6 = 6 := by
    have h := ng_step U L 6 hi6 hU hcU
    rw [hU6, hULow6, hUHigh7] at h
    exact h
  have hT7 : T U L 7 = 9 := by
    have h := ng_step U L 7 hi7 hU hcU
    rw [hU7, hULow7, hUHigh8] at h
    exact h
  have hT8 : T U L 8 = 9 := by
    have h := ng_step U L 8 hi8 hU hcU
    rw [hU8, hULow8, hUHigh9] at h
    exact h
  have hT9 : T U L 9 = 12 + a := by
    have h := ng_step U L 9 hi9 hU hcU
    rw [hU9, hULow9] at h
    exact h.trans (first_sixteen a ha)
  have hT6bit := row_bit (T U L) L hT 6 (Nat.le_of_lt hi6)
  have hTLow7 : carry (T U L) 7 = 0 := by
    rw [low_step (T U L) 6, hT6]
    exact small_sum_div 6 (carry (T U L) 6) (by decide) hT6bit
  have hTLow8 : carry (T U L) 8 = 0 := by
    rw [low_step (T U L) 7, hT7, hTLow7]
  have hTLow9 : carry (T U L) 9 = 0 := by
    rw [low_step (T U L) 8, hT8, hTLow8]
  have hTLow10 : carry (T U L) 10 = 1 := by
    rw [low_step (T U L) 9, hT9, hTLow9]
    exact twelve_div a 0 ha (by decide)
  have hTHigh9 : carry (T U L) (L - 9) = 1 := by
    have h := high_step (T U L) L 9 hi9 hT
    rw [hT9] at h
    exact h.trans (twelve_div a b ha hb)
  have hTHigh8 : carry (T U L) (L - 8) = 1 := by
    rw [high_step (T U L) L 8 hi8 hT, hT8, hTHigh9]
  have hTHigh7 : carry (T U L) (L - 7) = 1 := by
    rw [high_step (T U L) L 7 hi7 hT, hT7, hTHigh8]
  have hR6 : R U L 6 = 13 + carry (T U L) 6 := by
    have h := ng_step (T U L) L 6 hi6 hT hcT
    rw [hT6, hTHigh7] at h
    exact h.trans (six_emission (carry (T U L) 6) hT6bit)
  have hR7 : R U L 7 = 9 := by
    have h := ng_step (T U L) L 7 hi7 hT hcT
    rw [hT7, hTLow7, hTHigh8] at h
    exact h
  have hR8 : R U L 8 = 9 := by
    have h := ng_step (T U L) L 8 hi8 hT hcT
    rw [hT8, hTLow8, hTHigh9] at h
    exact h
  have hR9 : R U L 9 = 4 + 2 * a + b := by
    have h := ng_step (T U L) L 9 hi9 hT hcT
    rw [hT9, hTLow9] at h
    exact h.trans (second_sixteen a b ha hb)
  have hR6bit := row_bit (R U L) L hR 6 (Nat.le_of_lt hi6)
  have hRLow7 : carry (R U L) 7 = 1 := by
    rw [low_step (R U L) 6, hR6]
    exact thirteen_div (carry (T U L) 6) (carry (R U L) 6) hT6bit hR6bit
  have hRLow8 : carry (R U L) 8 = 1 := by
    rw [low_step (R U L) 7, hR7, hRLow7]
  have hRLow9 : carry (R U L) 9 = 1 := by
    rw [low_step (R U L) 8, hR8, hRLow8]
  have hRLow10 : carry (R U L) 10 = 0 := by
    rw [low_step (R U L) 9, hR9, hRLow9]
    exact four_div a b ha hb
  have hQ9 : Q U L 9 = 9 + 4 * a + 2 * b + c := by
    have h := ng_step (R U L) L 9 hi9 hR hcR
    rw [hR9, hRLow9] at h
    exact h.trans (third_sixteen a b c ha hb hc)
  have hT10 := ng_step U L 10 hi10 hU hcU
  rw [hULow10] at hT10
  have hR10 := ng_step (T U L) L 10 hi10 hT hcT
  rw [hTLow10] at hR10
  have hQ10 := ng_step (R U L) L 10 hi10 hR hcR
  rw [hRLow10] at hQ10
  exact ⟨hQ9, hT10, hR10, hQ10⟩

#check actual_tail_equations

/-- The exact canonical Q prefix supplies this low carry. It is not a
free bit and is not inferred from a relaxed finite prefix. -/
private theorem low_q_nine (q : Nat → Nat)
    (h0 : q 0 = 11) (h1 : q 1 = 2) (h2 : q 2 = 7)
    (h3 : q 3 = 9) (h4 : q 4 = 9) (h5 : q 5 = 9)
    (h6 : q 6 = 9) (h7 : q 7 = 9) (h8 : q 8 = 9) :
    carry q 9 = 0 := by
  simp only [carry, h0, h1, h2, h3, h4, h5, h6, h7, h8]

#check low_q_nine

private theorem eighteen_bit_div (b : Nat) (hb : b ≤ 1) :
    (18 + b) / 10 = 1 := by omega

#check eighteen_bit_div

/-- The forbidden boundary would produce actual adjacent columns B9=9
and B10=8 after the SAME growth. Compatible rejects that pair. -/
private theorem q9_nine_impossible
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQad : Admissible L (Q U L))
    (hg : carry (Q U L) L = 1)
    (hU10 : 9 ≤ U 10) (hQ8 : Q U L 8 = 9)
    (hLowQ9 : carry (Q U L) 9 = 0)
    (hQ9eq : Q U L 9 = 9 + 4 * carry U (L - 10) +
      2 * carry (T U L) (L - 10) + carry (R U L) (L - 10))
    (hT10 : T U L 10 = (U 10 + 1) % 10 + (U 10 + carry U (L - 11)) % 10)
    (hR10 : R U L 10 = (T U L 10 + 1) % 10 +
      (T U L 10 + carry (T U L) (L - 11)) % 10)
    (hQ10 : Q U L 10 = (R U L 10 + 0) % 10 +
      (R U L 10 + carry (R U L) (L - 11)) % 10)
    (hAdjacent : Compatible (nextColumns (Q U L) L 9)
      (nextColumns (Q U L) L 10)) : Q U L 9 ≠ 9 := by
  intro hBad
  have hL15 := weaken_width L hL
  have hi9 : 9 < L := at_most_ten_lt L 9 hL15 (by decide)
  have hi10 : 10 < L := at_most_ten_lt L 10 hL15 (by decide)
  have hu := row_bit U L hU (L - 11) (Nat.sub_le L 11)
  have hs := row_bit (T U L) L hT (L - 11) (Nat.sub_le L 11)
  have hr := row_bit (R U L) L hR (L - 11) (Nat.sub_le L 11)
  have he := row_bit (Q U L) L hQad (L - 11) (Nat.sub_le L 11)
  have hScalar := nine_boundary_scalar
    (U 10) (carry U (L - 11)) (T U L 10) (carry (T U L) (L - 11))
    (R U L 10) (carry (R U L) (L - 11)) (carry U (L - 10))
    (carry (T U L) (L - 10)) (carry (R U L) (L - 10))
    (Q U L 9) (Q U L 10) hU10 hu hs hr
    (high_step U L 10 hi10 hU) hT10
    (high_step (T U L) L 10 hi10 hT) hR10
    (high_step (R U L) L 10 hi10 hR) hQ9eq
    (by simpa only [Nat.add_zero] using hQ10) hBad
  have hQ10eighteen : Q U L 10 = 18 := hScalar.2.2.2.2.2.2
  have hHigh10 : carry (Q U L) (L - 10) = 1 := by
    have h := high_step (Q U L) L 10 hi10 hQad
    rw [hQ10eighteen] at h
    exact h.trans (eighteen_bit_div _ he)
  have hHigh9 : carry (Q U L) (L - 9) = 1 := by
    rw [high_step (Q U L) L 9 hi9 hQad, hBad, hHigh10]
  have hLow10 : carry (Q U L) 10 = 0 := by
    rw [low_step (Q U L) 9, hBad, hLowQ9]
  have hB9 : nextColumns (Q U L) L 9 = 9 := by
    have h := grow_step (Q U L) L 8 hi9 hQad hg
    rw [hBad, hLowQ9, hQ8, hHigh9] at h
    exact h
  have hB10 : nextColumns (Q U L) L 10 = 8 := by
    have h := grow_step (Q U L) L 9 hi10 hQad hg
    rw [hQ10eighteen, hLow10, hBad, hHigh10] at h
    exact h
  rw [hB9, hB10] at hAdjacent
  exact (by decide : ¬ Compatible 9 8) hAdjacent

#check q9_nine_impossible

private theorem physical_sixteen_support
    (U : Nat → Nat) (L : Nat) (hL : 17 ≤ L) (hU : Admissible L U)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hU5 : U 5 = 8) (hU6 : U 6 = 3) (hU7 : U 7 = 4)
    (hU8 : U 8 = 9) (hU9 : U 9 = 16) (hU10 : 9 ≤ U 10)
    (hQ8 : Q U L 8 = 9) (hLowQ9 : carry (Q U L) 9 = 0)
    (hAllowed : Q U L 9 = 9 ∨ Q U L 9 = 10 ∨ Q U L 9 = 11 ∨
      Q U L 9 = 14 ∨ Q U L 9 = 15 ∨ Q U L 9 = 16)
    (hAdjacent : Compatible (nextColumns (Q U L) L 9)
      (nextColumns (Q U L) L 10)) :
    SixteenTenthSupport (U 10) (Q U L 9) := by
  have hT : Admissible L (T U L) := by
    simpa only [nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hQad : Admissible L (Q U L) := by
    simpa only [nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R U L) L hR
  have hi10 : 10 < L := at_most_ten_lt L 10 (weaken_width L hL) (by decide)
  have hEq := actual_tail_equations U L hL hU hT hR hcU hcT hcR
    hU5 hU6 hU7 hU8 hU9
  have hNot := q9_nine_impossible U L hL hU hT hR hQad hg hU10 hQ8 hLowQ9
    hEq.1 hEq.2.1 hEq.2.2.1 hEq.2.2.2 hAdjacent
  exact twelve_pair_scalar (U 10) (carry U (L - 11)) (T U L 10)
    (carry (T U L) (L - 11)) (R U L 10) (carry (R U L) (L - 11))
    (carry U (L - 10)) (carry (T U L) (L - 10))
    (carry (R U L) (L - 10)) (Q U L 9)
    hU10 (hU.2.2.1 10 hi10)
    (row_bit U L hU (L - 11) (Nat.sub_le L 11))
    (row_bit (T U L) L hT (L - 11) (Nat.sub_le L 11))
    (row_bit (R U L) L hR (L - 11) (Nat.sub_le L 11))
    (high_step U L 10 hi10 hU) hEq.2.1
    (high_step (T U L) L 10 hi10 hT) hEq.2.2.1
    (high_step (R U L) L 10 hi10 hR) hEq.1 hAllowed hNot

#check physical_sixteen_support

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega


#check seven_index

private theorem actual_future_constraints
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
    (∀ i, i + 1 < L + 1 →
      Compatible (nextColumns (Q (columnSum d L) L) L i)
        (nextColumns (Q (columnSum d L) L) L (i + 1))) ∧
    (∀ i, i < L + 1 →
      nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)
        (L + 1)) (L + 1) i ≤ 9) := by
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
  constructor
  · intro i hi
    have hcompat := canonical_three_nongrowth_adjacent
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
      (by rw [← hBrow]; exact h0)
      (by rw [← hBrow]; exact h1)
      (by rw [← hBrow]; exact h2) hpal7 i hi
    simpa only [← hBrow] using hcompat
  · have hsmall := canonical_three_nongrowth_small
      (step (step (step (step (orbit 196 t)))))
      (extended (Q (columnSum d L) L) L) (L + 1) hBcan
      (by rw [← hBrow]; exact h0)
      (by rw [← hBrow]; exact h1)
      (by rw [← hBrow]; exact h2) hpal7
    simpa only [← hBrow] using hsmall

#check actual_future_constraints

/-- SAME actual history, with all five branch restrictions in the conclusion. -/
theorem actual196_0001000_ten_eight_four_nine_sixteen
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
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 16 →
    17 ≤ L ∧ Q (columnSum d L) L 6 = 9 ∧ Q (columnSum d L) L 7 = 9 ∧
    Q (columnSum d L) L 8 = 9 ∧ carry (Q (columnSum d L) L) 9 = 0 ∧
    9 ≤ columnSum d L 10 ∧ columnSum d L 10 ≤ 18 ∧
    SixteenTenthSupport (columnSum d L 10) (Q (columnSum d L) L 9) ∧
    (∃ (a p : Nat → Nat) (V W : Nat),
      Canonical (orbit 196 (t - 2)) a V ∧ Canonical (orbit 196 (t - 1)) p W ∧
      15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
      (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
      (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
      (columnSum a V 8 = 6 ∨ columnSum a V 8 = 15) ∧
      (columnSum a V 9 = 2 ∨ columnSum a V 9 = 11) ∧
      columnSum p W 8 = 8 ∧ columnSum p W 9 = 8 ∧
      1 ≤ columnSum p W 10 ∧ columnSum p W 10 ≤ 12 ∧
      carry (columnSum a V) 9 = (columnSum a V 8 + 1) / 10 ∧
      carry (columnSum p W) 9 = 0 ∧ carry (columnSum p W) 10 = 0 ∧
      columnSum d L 10 = columnSum p W 10 % 10 + 8 +
        carry (columnSum p W) (W - 10) ∧
      carry (columnSum p W) (W - 10) =
        (columnSum p W 10 + carry (columnSum p W) (W - 11)) / 10) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hPrior := OuterElevenTenEightFourNineNext.actual196_0001000_ten_eight_four_nine_next
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
    hUfour hUfive hUseven hUeight
  have hTail : Q (columnSum d L) L 6 = 9 ∧ Q (columnSum d L) L 7 = 9 ∧
      Q (columnSum d L) L 8 = 9 ∧
      (Q (columnSum d L) L 9 = 9 ∨ Q (columnSum d L) L 9 = 10 ∨
       Q (columnSum d L) L 9 = 11 ∨ Q (columnSum d L) L 9 = 14 ∨
       Q (columnSum d L) L 9 = 15 ∨ Q (columnSum d L) L 9 = 16) := by
    rcases hPrior.1 with ⟨h6, h7, h8, hCases⟩ | ⟨_, _, _, hCases⟩
    · rcases hCases with ⟨hBad, _⟩ | ⟨_, hAllowed⟩
      · rcases hBad with hBad | hBad | hBad
        · exact False.elim ((by decide : (16 : Nat) ≠ 9) (hUnine.symm.trans hBad))
        · exact False.elim ((by decide : (16 : Nat) ≠ 14) (hUnine.symm.trans hBad))
        · exact False.elim ((by decide : (16 : Nat) ≠ 17) (hUnine.symm.trans hBad))
      · exact ⟨h6, h7, h8, hAllowed⟩
    · rcases hCases with ⟨hBad, _⟩ | ⟨hBad, _⟩ | ⟨hBad, _⟩
      · rcases hBad with hBad | hBad
        · exact False.elim ((by decide : (16 : Nat) ≠ 9) (hUnine.symm.trans hBad))
        · exact False.elim ((by decide : (16 : Nat) ≠ 14) (hUnine.symm.trans hBad))
      · exact False.elim ((by decide : (16 : Nat) ≠ 17) (hUnine.symm.trans hBad))
      · exact False.elim ((by decide : (16 : Nat) ≠ 18) (hUnine.symm.trans hBad))
  obtain ⟨hQsix, hQseven, hQeight, hAllowed⟩ := hTail
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive, hUsix, _hAzero, _hBzero, _hCone, _hDone,
        hQthree, hQfour, hQfive, _hQlarge, _hLten, _hNextCases,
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
      have hVfifteen : 15 ≤ V := grand_width_fifteen (columnSum a V) V 4 hAad hVeight
        (by decide) hA1 hA2 hA4 hA5 hA6 hA7
      have hLseventeen : 17 ≤ L := (width_bounds V W L hVfifteen hWV hLW).2
      have hIncoming := incoming_four_nine (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hVfifteen hWV hGrowA hGrowP
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7 hAP hPU hUeight
      obtain ⟨hA8, hP8, _hP9lo, _hP9hi, _hCase9, _hCase14, hCase16, _⟩ := hIncoming
      have hP9 : columnSum p W 9 = 8 := hCase16 hUnine
      have hALow8 : carry (columnSum a V) 8 = 1 := by
        simp only [carry, hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7]
      have hPLow8 : carry (columnSum p W) 8 = 0 := by
        simp only [carry, hP0, hP1, hP2, hP3, hP4, hP5, hP6, hP7]
      obtain ⟨hA9, hP10lo, hP10hi, hALow9, hPLow9, hPLow10,
        hUemit10, hPHigh10, hU10lo⟩ := incoming_sixteen
        (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hVfifteen hWV hGrowA hGrowP hALow8 hPLow8 hA8 hP8 hP9 hAP hPU
      have htime : t - 1 + 1 = t := Nat.sub_add_cancel ht
      have horbit := LychrelCertificates.orbit_add 196 (t - 1) 1
      rw [htime] at horbit
      have hstep : step (orbit 196 (t - 1)) = orbit 196 t := by
        change orbit (orbit 196 (t - 1)) 1 = orbit 196 t
        exact horbit.symm
      have htarget : Canonical (step (orbit 196 (t - 1))) d L := by
        rw [hstep]
        exact hcan
      have hpal7 :
          Palindrome (step (step (step (step (step (step (step (orbit 196 t)))))))) := by
        simpa only [seven_index t, orbit] using hpal
      have hpal8 : Palindrome
          (step (step (step (step (step (step (step (step (orbit 196 (t - 1)))))))))) := by
        simpa only [hstep] using hpal7
      have hQtwo : Q (columnSum d L) L 2 = 7 :=
        OuterElevenResidualComposition.canonical_successor_two_forces_third_seven
          (orbit 196 (t - 1)) p d W L hp htarget hL
          hcU hcT hcR hQ hg h0 h1 h2 hpal8 hQone
      have hLowQ9 : carry (Q (columnSum d L) L) 9 = 0 :=
        low_q_nine (Q (columnSum d L) L) hQ hQone hQtwo hQthree hQfour hQfive
          hQsix hQseven hQeight
      have hU : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
      have hi10 : 10 < L := at_most_ten_lt L 10 (weaken_width L hLseventeen) (by decide)
      have hU10hi : columnSum d L 10 ≤ 18 := hU.2.2.1 10 hi10
      have hFuture := actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
      have hAdjacent := hFuture.1 9 (Nat.lt_trans hi10 (Nat.lt_succ_self L))
      have hSupport := physical_sixteen_support (columnSum d L) L hLseventeen hU
        hcU hcT hcR hg hUfive hUsix hUseven hUeight hUnine hU10lo hQeight hLowQ9
        hAllowed hAdjacent
      refine ⟨hLseventeen, hQsix, hQseven, hQeight, hLowQ9, hU10lo, hU10hi, hSupport, ?_⟩
      exact ⟨a, p, V, W, ha, hp, hVfifteen, hWV, hLW, hGrowA, hGrowP,
        hAP, hPU, hA8, hA9, hP8, hP9, hP10lo, hP10hi,
        hALow9, hPLow9, hPLow10, hUemit10, hPHigh10⟩
    · exact False.elim ((by decide : (8 : Nat) ≠ 9) (hUfive.symm.trans hNine.1))

#print axioms actual196_0001000_ten_eight_four_nine_sixteen


end P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen
