import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport

/-!
SOURCE_ONLY_UNCOMPILED. The complete prior result and original telescope are retained.
New Eighteenth constraints join the SAME growing predecessor with the actual future B/C/D rows.
No new width premise, model evaluation, native stage, provider acquisition or admission is claimed.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn

open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn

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

private theorem three_forces_thirteen_nine
    (p x b : Nat) (hp : p = 4 ∨ p = 13) (hx : x ≤ 18) (hb : b ≤ 1)
    (he : 3 = (x + p / 10) % 10 + (p + (x + b) / 10) % 10) :
    p = 13 ∧ x = 9 ∧ b = 0 := by
  have hquot : (x + b) / 10 = 0 ∨ (x + b) / 10 = 1 := by omega
  rcases hp with rfl | rfl
  all_goals rcases hquot with hquot | hquot
  all_goals rw [hquot] at he
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals omega

private theorem incoming_three_seed
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 14 ≤ V) (hW : 16 ≤ W)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA8 : A 8 = 6 ∨ A 8 = 15) (hALow8 : carry A 8 = 1)
    (hP8 : P 8 = 8) (hPLow8 : carry P 8 = 0)
    (hP9 : P 9 = 9) (hPHigh10 : carry P (W - 10) = 0)
    (hU10 : U 10 = 14) (hU11 : U 11 = 9) (hU12 : U 12 = 9) (hU13 : U 13 = 9)
    (hU14 : U 14 = 3) :
    P 13 = 13 ∧ P 14 = 9 ∧ carry P 15 = 1 ∧
      carry P (W - 15) = 0 ∧ 9 ≤ U 15 := by
  have hAi : ∀ i, i ≤ 13 → i < V := by
    intro i hi
    exact Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le (by decide : 13 < 14) hV)
  have hPi : ∀ i, i ≤ 15 → i < W := by
    intro i hi
    exact Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le (by decide : 15 < 16) hW)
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
  have hPRec14 : carry P (W - 14) =
      (P 14 + carry P (W - 15)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition P W 14 (hPi 14 (by decide)) hP.2.2.2.1).2
  have hPDelay13 : extended P W (W - 14) =
      (P 13 + carry P (W - 14)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update P W 13 (hPi 13 (by decide)) hP.2.2.2.1
  have hUEmit14 := folded_emission_overflow P W 14 (hPi 14 (by decide)) hGrowP
  rw [hPU 14 (Nat.lt_trans (hPi 14 (by decide)) (Nat.lt_succ_self W)),
    hPLow14, hPDelay13, hPRec14] at hUEmit14
  have hThree : 3 = (P 14 + P 13 / 10) % 10 +
      (P 13 + (P 14 + carry P (W - 15)) / 10) % 10 := by
    simpa only [hU14] using hUEmit14
  obtain ⟨hP13exact,hP14,hPHigh15⟩ :=
    three_forces_thirteen_nine (P 13) (P 14) (carry P (W - 15))
      hP13 (hP.2.2.1 14 (hPi 14 (by decide)))
      (carry_bounded P W hP.2.2.1 (W - 15) (Nat.sub_le W 15)) hThree
  have hPLow15 : carry P 15 = 1 := by
    change (P 14 + carry P 14) / 10 = 1
    rw [hPLow14, hP13exact, hP14]
  have hPDelay14 : extended P W (W - 15) = 9 := by
    simpa only [Nat.sub_sub, hP14, hPHigh15] using
      folded_delay_update P W 14 (hPi 14 (by decide)) hP.2.2.2.1
  have hUEmit15 := folded_emission_overflow P W 15 (hPi 15 (by decide)) hGrowP
  rw [hPU 15 (Nat.lt_trans (hPi 15 (by decide)) (Nat.lt_succ_self W)),
    hPLow15, hPDelay14] at hUEmit15
  exact ⟨hP13exact, hP14, hPLow15, hPHigh15, by omega⟩

private theorem actual_incoming_three_seed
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
    FourteenTwoColumnPlateau (columnSum d L) L →
    FourteenThirdColumn (columnSum d L) L →
    columnSum d L 10 = 14 →
    columnSum d L 14 = 3 →
    ∃ (p : Nat → Nat) (W : Nat),
      Canonical (orbit 196 (t - 1)) p W ∧ 16 ≤ W ∧ L = W + 1 ∧
      carry (columnSum p W) W = 1 ∧
      (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
      columnSum p W 0 = 10 ∧ columnSum p W 1 = 6 ∧
      columnSum p W 13 = 13 ∧ columnSum p W 14 = 9 ∧
      carry (columnSum p W) 15 = 1 ∧ carry (columnSum p W) (W - 15) = 0 ∧
      9 ≤ columnSum d L 15 := by
  intro hUfour hUfive hUseven hUeight hUnine hPlateau hThird hu14 hU14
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
      have hSeed :=
        incoming_three_seed
          (columnSum a V) (columnSum p W) (columnSum d L) V W
          hAad hPad hV14 hW16 hGrowA hGrowP hAP hPU
          hA8 hALow8 hP8 hPLow8 hP9 hPHigh10 hu14
          hPlateau.1 hPlateau.2.1 hThird.1 hU14
      exact ⟨p, W, hp, hW16, hLW, hGrowP, hPU, hP0, hP1, hSeed⟩
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)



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

private theorem future_prefix_zero (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 18 ≤ L) (hg : carry q L = 1)
    (h12 : q 12 = 0) (h13 : q 13 = 0) :
    carry q 13 = 0 ∧ carry q 14 = 0 ∧ carry q (L - 13) = 0 ∧
    nextColumns q L 13 = 0 ∧ carry (nextColumns q L) 14 = 0 := by
  have l12 := row_bit q L 12 hq (by omega)
  have hq13 : carry q 13 = 0 := by
    rw [row_low q 12, h12]
    omega
  have hq14 : carry q 14 = 0 := by rw [row_low q 13, h13, hq13]
  have b14 := row_bit q L (L - 14) hq (Nat.sub_le L 14)
  have r13 : carry q (L - 13) = (q 13 + carry q (L - 14)) / 10 :=
    row_high q L 13 hq (by omega)
  have hhigh13 : carry q (L - 13) = 0 := by rw [h13] at r13; omega
  have emit : nextColumns q L 13 = (q 13 + carry q 13) % 10 +
      (q 12 + carry q (L - 13)) % 10 :=
    row_grow q L 12 hq (by omega) hg
  have hB13 : nextColumns q L 13 = 0 := by
    simpa only [h12, h13, hq13, hhigh13] using emit
  have lB13 := row_bit (nextColumns q L) (L + 1) 13 hB (by omega)
  have hB14 : carry (nextColumns q L) 14 = 0 := by
    rw [row_low (nextColumns q L) 13, hB13]
    omega
  exact ⟨hq13, hq14, hhigh13, hB13, hB14⟩

private theorem future_zero_pair (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 18 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h12 : q 12 = 0) (h13 : q 13 = 0) (h14 : q 14 = 18) (h15 : q 15 = 0) :
    let B := nextColumns q L
    let C := nextColumns B (L + 1)
    carry q 16 = 0 ∧ B 15 = 9 ∧ C 15 = 9 ∧
    carry B 16 = 0 ∧ carry C 16 = 0 ∧
    carry B ((L + 1) - 16) = 1 ∧ carry C ((L + 1) - 16) = 1 := by
  dsimp only
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change carry B (L + 1) = 0 at hB0
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, hB0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  obtain ⟨_hl13, hl14, _hh13, hB13, hBl14⟩ :=
    future_prefix_zero q L hq hB hL hg h12 h13
  change B 13 = 0 at hB13
  change carry B 14 = 0 at hBl14
  have bbit (i : Nat) : carry B ((L + 1) - i) ≤ 1 :=
    row_bit B (L + 1) ((L + 1) - i) hB (Nat.sub_le (L + 1) i)
  have cbit (i : Nat) : carry C ((L + 1) - i) ≤ 1 :=
    row_bit C (L + 1) ((L + 1) - i) hC (Nat.sub_le (L + 1) i)
  have q16b := row_bit q L (L - 16) hq (Nat.sub_le L 16)
  have rq15 : carry q (L - 15) = (q 15 + carry q (L - 16)) / 10 :=
    row_high q L 15 hq (by omega)
  have hh15 : carry q (L - 15) = 0 := by rw [h15] at rq15; omega
  have hh14 : carry q (L - 14) = 1 := by
    have h : carry q (L - 14) = (q 14 + carry q (L - 15)) / 10 :=
      row_high q L 14 hq (by omega)
    rw [h14, hh15] at h
    exact h
  have hl15 : carry q 15 = 1 := by rw [row_low q 14, h14, hl14]
  have hl16 : carry q 16 = 0 := by rw [row_low q 15, h15, hl15]
  have hB14 : B 14 = 9 := by
    have h : nextColumns q L 14 = (q 14 + carry q 14) % 10 +
        (q 13 + carry q (L - 14)) % 10 :=
      row_grow q L 13 hq (by omega) hg
    simpa only [h14, hl14, h13, hh14] using h
  have hB15 : B 15 = 9 := by
    have h : nextColumns q L 15 = (q 15 + carry q 15) % 10 +
        (q 14 + carry q (L - 15)) % 10 :=
      row_grow q L 14 hq (by omega) hg
    simpa only [h15, hl15, h14, hh15] using h
  have bb15 := bbit 15
  have cc15 := cbit 15
  have cl14 := row_bit C (L + 1) 14 hC (by omega)
  have ec14 : C 14 = (B 14 + carry B 14) % 10 +
      (B 14 + carry B ((L + 1) - 15)) % 10 :=
    row_ng B (L + 1) 14 hB (by omega) hB0
  rw [hB14, hBl14] at ec14
  have ed14 : nextColumns C (L + 1) 14 = (C 14 + carry C 14) % 10 +
      (C 14 + carry C ((L + 1) - 15)) % 10 :=
    row_ng C (L + 1) 14 hC (by omega) hC0
  have hd14 : nextColumns C (L + 1) 14 ≤ 9 := hsmall 14 (by omega)
  have hBh15 : carry B ((L + 1) - 15) = 1 := by
    by_cases hzero : carry B ((L + 1) - 15) = 0
    · have hC18 : C 14 = 18 := by rw [hzero] at ec14; exact ec14
      rw [hC18] at ed14
      omega
    · omega
  have hC14 : C 14 = 9 := by rw [hBh15] at ec14; exact ec14
  have hBh14 : carry B ((L + 1) - 14) = 1 := by
    have h : carry B ((L + 1) - 14) = (B 14 + carry B ((L + 1) - 15)) / 10 :=
      row_high B (L + 1) 14 hB (by omega)
    rw [hB14, hBh15] at h
    exact h
  have bl13 := row_bit B (L + 1) 13 hB (by omega)
  have ec13 : C 13 = (B 13 + carry B 13) % 10 +
      (B 13 + carry B ((L + 1) - 14)) % 10 :=
    row_ng B (L + 1) 13 hB (by omega) hB0
  rw [hB13, hBh14] at ec13
  have hC13 : C 13 ≤ 2 := by omega
  have cl13 := row_bit C (L + 1) 13 hC (by omega)
  have hCl14 : carry C 14 = 0 := by rw [row_low C 13]; omega
  have hCh15 : carry C ((L + 1) - 15) = 1 := by
    rw [hC14, hCl14] at ed14
    omega
  have bb16 := bbit 16
  have rb15 : carry B ((L + 1) - 15) = (B 15 + carry B ((L + 1) - 16)) / 10 :=
    row_high B (L + 1) 15 hB (by omega)
  have hBh16 : carry B ((L + 1) - 16) = 1 := by
    rw [hBh15, hB15] at rb15
    omega
  have hBl15 : carry B 15 = 0 := by rw [row_low B 14, hB14, hBl14]
  have hC15 : C 15 = 9 := by
    have h : nextColumns B (L + 1) 15 = (B 15 + carry B 15) % 10 +
        (B 15 + carry B ((L + 1) - 16)) % 10 :=
      row_ng B (L + 1) 15 hB (by omega) hB0
    simpa only [hB15, hBl15, hBh16] using h
  have cc16 := cbit 16
  have rc15 : carry C ((L + 1) - 15) = (C 15 + carry C ((L + 1) - 16)) / 10 :=
    row_high C (L + 1) 15 hC (by omega)
  have hCh16 : carry C ((L + 1) - 16) = 1 := by
    rw [hCh15, hC15] at rc15
    omega
  have hCl15 : carry C 15 = 0 := by rw [row_low C 14, hC14, hCl14]
  have hBl16 : carry B 16 = 0 := by rw [row_low B 15, hB15, hBl15]
  have hCl16 : carry C 16 = 0 := by rw [row_low C 15, hC15, hCl15]
  exact ⟨hl16, hB15, hC15, hBl16, hCl16, hBh16, hCh16⟩

private theorem future_sixteenth_nine (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 18 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (h15 : q 15 = 0) (hl16 : carry q 16 = 0) (_hq16 : q 16 ≤ 12)
    (hBl16 : carry (nextColumns q L) 16 = 0)
    (hCl16 : carry (nextColumns (nextColumns q L) (L + 1)) 16 = 0)
    (hBh16 : carry (nextColumns q L) ((L + 1) - 16) = 1)
    (hCh16 : carry (nextColumns (nextColumns q L) (L + 1)) ((L + 1) - 16) = 1) :
    let B := nextColumns q L
    let C := nextColumns B (L + 1)
    q 16 = 9 ∧ carry q (L - 17) = 0 ∧ B 16 = 9 ∧ C 16 = 9 ∧
    carry B 17 = 0 ∧ carry C 17 = 0 ∧
    carry B ((L + 1) - 17) = 1 ∧ carry C ((L + 1) - 17) = 1 := by
  dsimp only
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change carry B (L + 1) = 0 at hB0
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, hB0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  change carry B 16 = 0 at hBl16
  change carry C 16 = 0 at hCl16
  change carry B ((L + 1) - 16) = 1 at hBh16
  change carry C ((L + 1) - 16) = 1 at hCh16
  have qb16 := row_bit q L (L - 16) hq (Nat.sub_le L 16)
  have qb17 := row_bit q L (L - 17) hq (Nat.sub_le L 17)
  have bb17 := row_bit B (L + 1) ((L + 1) - 17) hB (Nat.sub_le (L + 1) 17)
  have cb17 := row_bit C (L + 1) ((L + 1) - 17) hC (Nat.sub_le (L + 1) 17)
  have rq16 : carry q (L - 16) = (q 16 + carry q (L - 17)) / 10 :=
    row_high q L 16 hq (by omega)
  have rb16 : carry B ((L + 1) - 16) = (B 16 + carry B ((L + 1) - 17)) / 10 :=
    row_high B (L + 1) 16 hB (by omega)
  have rc16 : carry C ((L + 1) - 16) = (C 16 + carry C ((L + 1) - 17)) / 10 :=
    row_high C (L + 1) 16 hC (by omega)
  have eb16 : B 16 = (q 16 + carry q 16) % 10 +
      (q 15 + carry q (L - 16)) % 10 := row_grow q L 15 hq (by omega) hg
  have ec16 : C 16 = (B 16 + carry B 16) % 10 +
      (B 16 + carry B ((L + 1) - 17)) % 10 :=
    row_ng B (L + 1) 16 hB (by omega) hB0
  rw [hl16, h15] at eb16
  rw [hBh16] at rb16
  rw [hCh16] at rc16
  have hq9 : q 16 = 9 := by
    have hqd : q 16 / 10 = 0 ∨ q 16 / 10 = 1 := by omega
    rcases hqd with hqd | hqd <;> omega
  have hqh16 : carry q (L - 16) = 0 := by
    by_cases hone : carry q (L - 16) = 1
    · have hB10 : B 16 = 10 := by rw [hq9, hone] at eb16; exact eb16
      rw [hB10, hBl16] at ec16
      omega
    · omega
  have hqh17 : carry q (L - 17) = 0 := by
    rw [hqh16, hq9] at rq16
    omega
  have hB9 : B 16 = 9 := by rw [hq9, hqh16] at eb16; exact eb16
  have hBh17 : carry B ((L + 1) - 17) = 1 := by rw [hB9] at rb16; omega
  have hC9 : C 16 = 9 := by rw [hB9, hBl16, hBh17] at ec16; exact ec16
  have hCh17 : carry C ((L + 1) - 17) = 1 := by rw [hC9] at rc16; omega
  have hBl17 : carry B 17 = 0 := by rw [row_low B 16, hB9, hBl16]
  have hCl17 : carry C 17 = 0 := by rw [row_low C 16, hC9, hCl16]
  exact ⟨hq9, hqh17, hB9, hC9, hBl17, hCl17, hBh17, hCh17⟩

private theorem incoming_nine_bound
    (P U : Nat → Nat) (W : Nat)
    (hP : Admissible W P) (hW : 16 ≤ W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP0 : P 0 = 10) (hP1 : P 1 = 6) (hP14 : P 14 = 9)
    (hPLow15 : carry P 15 = 1) (hPHigh15 : carry P (W - 15) = 0)
    (hU15 : U 15 = 9) (hU16 : U 16 = 18) :
    19 ≤ W ∧ P 15 = 9 ∧ P 16 = 8 ∧ (U 17 = 9 → U 18 ≤ 11) := by
  have hW17 : 17 ≤ W := by
    by_cases h : 17 ≤ W
    · exact h
    · have hw : W = 16 := by omega
      have hLow1 : carry P 1 = 1 := by simp only [carry, hP0]
      have hHigh1 : carry P 1 = 0 := by simpa only [hw] using hPHigh15
      omega
  have bit16 := row_bit P W (W - 16) hP (Nat.sub_le W 16)
  have bit17 := row_bit P W (W - 17) hP (Nat.sub_le W 17)
  have rec15 : carry P (W - 15) = (P 15 + carry P (W - 16)) / 10 :=
    row_high P W 15 hP (by omega)
  rw [hPHigh15] at rec15
  have emit15 : U 15 = (P 15 + 1) % 10 + 9 := by
    have h : nextColumns P W 15 = (P 15 + carry P 15) % 10 +
        (P 14 + carry P (W - 15)) % 10 :=
      row_grow P W 14 hP (by omega) hGrowP
    rw [hPU 15 (by omega), hPLow15, hP14, hPHigh15] at h
    exact h
  have hP15 : P 15 = 9 := by rw [hU15] at emit15; omega
  have hHigh16 : carry P (W - 16) = 0 := by rw [hP15] at rec15; omega
  have hLow16 : carry P 16 = 1 := by rw [row_low P 15, hP15, hPLow15]
  have rec16 : carry P (W - 16) = (P 16 + carry P (W - 17)) / 10 :=
    row_high P W 16 hP (by omega)
  rw [hHigh16] at rec16
  have emit16 : U 16 = (P 16 + 1) % 10 + 9 := by
    have h : nextColumns P W 16 = (P 16 + carry P 16) % 10 +
        (P 15 + carry P (W - 16)) % 10 :=
      row_grow P W 15 hP (by omega) hGrowP
    rw [hPU 16 (by omega), hLow16, hP15, hHigh16] at h
    exact h
  have hP16 : P 16 = 8 := by rw [hU16] at emit16; omega
  have hW19 : 19 ≤ W := by
    by_cases h : 19 ≤ W
    · exact h
    · have hw : W = 17 ∨ W = 18 := by omega
      rcases hw with hw | hw
      · have hs : P 0 = P 16 := by
          simpa only [hw] using hP.2.2.2.1 0 (by omega)
        omega
      · have hs : P 1 = P 16 := by
          simpa only [hw] using hP.2.2.2.1 1 (by omega)
        omega
  refine ⟨hW19, hP15, hP16, ?_⟩
  intro hU17
  have hLow17 : carry P 17 = 0 := by rw [row_low P 16, hP16, hLow16]
  have bit18 := row_bit P W (W - 18) hP (Nat.sub_le W 18)
  have rec17 : carry P (W - 17) = (P 17 + carry P (W - 18)) / 10 :=
    row_high P W 17 hP (by omega)
  have emit17 : U 17 = P 17 % 10 + (8 + carry P (W - 17)) % 10 := by
    have h : nextColumns P W 17 = (P 17 + carry P 17) % 10 +
        (P 16 + carry P (W - 17)) % 10 :=
      row_grow P W 16 hP (by omega) hGrowP
    rw [hPU 17 (by omega), hLow17, hP16, Nat.add_zero] at h
    exact h
  have hMod17 : (8 + carry P (W - 17)) % 10 = 8 + carry P (W - 17) :=
    Nat.mod_eq_of_lt (by omega)
  rw [hMod17] at emit17
  have hP17bound := hP.2.2.1 17 (by omega)
  have hP17 : P 17 = 1 ∨ P 17 = 10 := by
    rw [hU17] at emit17
    have hd : P 17 / 10 = 0 ∨ P 17 / 10 = 1 := by omega
    rcases hd with hd | hd <;> omega
  have emit18 : U 18 = (P 18 + carry P 18) % 10 +
      (P 17 + carry P (W - 18)) % 10 := by
    have h : nextColumns P W 18 = (P 18 + carry P 18) % 10 +
        (P 17 + carry P (W - 18)) % 10 :=
      row_grow P W 17 hP (by omega) hGrowP
    rw [hPU 18 (by omega)] at h
    exact h
  have hdigit : (P 18 + carry P 18) % 10 ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hdelay : (P 17 + carry P (W - 18)) % 10 ≤ 2 := by
    rcases hP17 with h | h <;> rw [h] <;> omega
  omega


private theorem incoming_eighteenth_lower
    (P U : Nat → Nat) (W : Nat)
    (hP : Admissible W P) (hW : 19 ≤ W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP1 : P 1 = 6) (hP15 : P 15 = 9) (hP16 : P 16 = 8)
    (hLow15 : carry P 15 = 1) (hU17 : U 17 = 10) :
    (P 17 = 2 ∨ P 17 = 11) ∧ 1 ≤ U 18 ∧
      (U 18 = 1 → 20 ≤ W ∧ P 17 = 11 ∧ P 18 = 9 ∧
        carry P (W - 19) = 0 ∧ 9 ≤ U 19) := by
  have hLow16 : carry P 16 = 1 := by rw [row_low P 15, hP15, hLow15]
  have hLow17 : carry P 17 = 0 := by rw [row_low P 16, hP16, hLow16]
  have bit18 := row_bit P W (W - 18) hP (Nat.sub_le W 18)
  have bit19 := row_bit P W (W - 19) hP (Nat.sub_le W 19)
  have rec17 : carry P (W - 17) = (P 17 + carry P (W - 18)) / 10 :=
    row_high P W 17 hP (by omega)
  have emit17 : U 17 = P 17 % 10 + (8 + carry P (W - 17)) % 10 := by
    have h := row_grow P W 16 hP (by omega) hGrowP
    rw [hPU 17 (by omega), hLow17, hP16, Nat.add_zero] at h
    exact h
  have hP17bound := hP.2.2.1 17 (by omega)
  have hP17cases : P 17 = 2 ∨ P 17 = 11 := by
    rw [hU17, rec17] at emit17
    have hd : P 17 / 10 = 0 ∨ P 17 / 10 = 1 := by omega
    have hh : (P 17 + carry P (W - 18)) / 10 = 0 ∨
        (P 17 + carry P (W - 18)) / 10 = 1 := by omega
    rcases hd with hd | hd <;> rcases hh with hh | hh <;>
      rw [hh] at emit17 <;> omega
  have emit18 : U 18 = (P 18 + carry P 18) % 10 +
      (P 17 + carry P (W - 18)) % 10 := by
    have h := row_grow P W 17 hP (by omega) hGrowP
    rw [hPU 18 (by omega)] at h
    exact h
  have hLower18 : 1 ≤ U 18 := by
    rcases hP17cases with h | h <;> rw [h] at emit18 <;> omega
  refine ⟨hP17cases, hLower18, ?_⟩
  intro hU18
  have hP17 : P 17 = 11 := by
    rcases hP17cases with h | h
    · rw [h, hU18] at emit18
      omega
    · exact h
  have hLow18 : carry P 18 = 1 := by rw [row_low P 17, hP17, hLow17]
  rw [hU18, hP17, hLow18] at emit18
  have hP18bound := hP.2.2.1 18 (by omega)
  have hP18 : P 18 = 9 := by omega
  have hHigh18 : carry P (W - 18) = 0 := by omega
  have rec18 : carry P (W - 18) = (P 18 + carry P (W - 19)) / 10 :=
    row_high P W 18 hP (by omega)
  have hHigh19 : carry P (W - 19) = 0 := by
    rw [hHigh18, hP18] at rec18
    omega
  have hW20 : 20 ≤ W := by
    by_cases hw : 20 ≤ W
    · exact hw
    · have hW19 : W = 19 := by omega
      have hs : P 1 = P 17 := by
        simpa only [hW19] using hP.2.2.2.1 1 (by omega)
      omega
  have hLow19 : carry P 19 = 1 := by rw [row_low P 18, hP18, hLow18]
  have emit19 : U 19 = (P 19 + 1) % 10 + 9 := by
    have h := row_grow P W 18 hP (by omega) hGrowP
    rw [hPU 19 (by omega), hLow19, hP18, hHigh19] at h
    exact h
  exact ⟨hW20, hP17, hP18, hHigh19, by omega⟩

private theorem eighteenth_seven_scalar
    (x v w q a b c : Nat)
    (_hx : x ≤ 18) (_hlo : 1 ≤ x)
    (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (hxh : 0 = (x + a) / 10)
    (hv : v = (x + 1) % 10 + (x + a) % 10)
    (hvh : 0 = (v + b) / 10)
    (hw : w = v % 10 + (v + b) % 10)
    (hwh : 0 = (w + c) / 10)
    (hq : q = w % 10 + (w + c) % 10) :
    x = 1 ∧ v = 3 + a ∧ w = 6 + 2 * a + b ∧
      q = 12 + 4 * a + 2 * b + c := by
  have hxnine : x ≠ 9 := by
    intro h
    rw [h] at hv hxh
    omega
  have hxd : (x + 1) / 10 = 0 := by omega
  have hxi : x = 1 := by omega
  exact ⟨hxi, by omega, by omega, by omega⟩

private theorem eighteenth_eight_scalar
    (x v w q a b c : Nat)
    (_hx : x ≤ 18) (_ha : a ≤ 1) (_hb : b ≤ 1) (_hc : c ≤ 1)
    (hxh : 0 = (x + a) / 10)
    (hv : v = (x + 1) % 10 + (x + a) % 10)
    (hvh : 0 = (v + b) / 10)
    (hw : w = v % 10 + (v + b) % 10)
    (hwh : 1 = (w + c) / 10)
    (hq : q = w % 10 + (w + c) % 10)
    (hqcases : q = 1 ∨ q = 10) :
    (x = 2 ∧ v = 5 ∧ w = 10 ∧ q = 1 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (x = 3 ∧ v = 7 ∧ w = 15 ∧ q = 10 ∧ a = 0 ∧ b = 1 ∧ c = 0) := by
  have hwd : w / 10 = 0 ∨ w / 10 = 1 := by omega
  have hxd : (x + 1) / 10 = 0 ∨ (x + 1) / 10 = 1 := by omega
  rcases hqcases with hqone | hqten
  · left
    rcases hwd with hwd | hwd <;> rcases hxd with hxd | hxd
    all_goals exact ⟨by omega, by omega, by omega, hqone, by omega, by omega, by omega⟩
  · right
    rcases hwd with hwd | hwd <;> rcases hxd with hxd | hxd
    all_goals exact ⟨by omega, by omega, by omega, hqten, by omega, by omega, by omega⟩

private theorem future_eighteenth_filter (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 20 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h16 : q 16 = 9) (hl16 : carry q 16 = 0)
    (hh17 : carry q (L - 17) = 0) (h17 : q 17 = 7 ∨ q 17 = 8)
    (hBl17 : carry (nextColumns q L) 17 = 0)
    (hCl17 : carry (nextColumns (nextColumns q L) (L + 1)) 17 = 0) :
    (q 17 = 7 → q 18 ≠ 14 ∧ q 18 ≠ 15) ∧
      (q 17 = 8 → q 18 = 1 ∨ q 18 = 10) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change carry B (L + 1) = 0 at hB0
  change carry B 17 = 0 at hBl17
  change carry C 17 = 0 at hCl17
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, hB0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have qbit18 := row_bit q L (L - 18) hq (Nat.sub_le L 18)
  have qbit19 := row_bit q L (L - 19) hq (Nat.sub_le L 19)
  have bbit18 := row_bit B (L + 1) ((L + 1) - 18) hB (Nat.sub_le (L + 1) 18)
  have bbit19 := row_bit B (L + 1) ((L + 1) - 19) hB (Nat.sub_le (L + 1) 19)
  have cbit18 := row_bit C (L + 1) ((L + 1) - 18) hC (Nat.sub_le (L + 1) 18)
  have cbit19 := row_bit C (L + 1) ((L + 1) - 19) hC (Nat.sub_le (L + 1) 19)
  have h17lo : 7 ≤ q 17 := by rcases h17 with h | h <;> omega
  have h17hi : q 17 ≤ 8 := by rcases h17 with h | h <;> omega
  have hl17 : carry q 17 = 0 := by rw [row_low q 16, h16, hl16]
  have hl18 : carry q 18 = 0 := by rw [row_low q 17, hl17]; omega
  have eb17 : B 17 = (q 17 + carry q 17) % 10 +
      (q 16 + carry q (L - 17)) % 10 := row_grow q L 16 hq (by omega) hg
  rw [hl17, h16, hh17] at eb17
  have hB17 : B 17 = q 17 + 9 := by omega
  have hBl18 : carry B 18 = 1 := by rw [row_low B 17, hB17, hBl17]; omega
  have ec17 : C 17 = (B 17 + carry B 17) % 10 +
      (B 17 + carry B ((L + 1) - 18)) % 10 :=
    row_ng B (L + 1) 17 hB (by omega) hB0
  rw [hBl17] at ec17
  have hBd17 : B 17 / 10 = 1 := by omega
  have hBhd17 : (B 17 + carry B ((L + 1) - 18)) / 10 = 1 := by omega
  have hC17 : C 17 + 2 = 2 * q 17 + carry B ((L + 1) - 18) := by omega
  have hC17lo : 12 ≤ C 17 := by omega
  have hC17hi : C 17 ≤ 15 := by omega
  have hCl18 : carry C 18 = 1 := by rw [row_low C 17, hCl17]; omega
  have ed17 : nextColumns C (L + 1) 17 = (C 17 + carry C 17) % 10 +
      (C 17 + carry C ((L + 1) - 18)) % 10 :=
    row_ng C (L + 1) 17 hC (by omega) hC0
  rw [hCl17] at ed17
  have hd17 : nextColumns C (L + 1) 17 ≤ 9 := hsmall 17 (by omega)
  have hCd17 : C 17 / 10 = 1 := by omega
  have hChd17 : (C 17 + carry C ((L + 1) - 18)) / 10 = 1 := by omega
  have rq18 : carry q (L - 18) = (q 18 + carry q (L - 19)) / 10 :=
    row_high q L 18 hq (by omega)
  have rb18 : carry B ((L + 1) - 18) =
      (B 18 + carry B ((L + 1) - 19)) / 10 :=
    row_high B (L + 1) 18 hB (by omega)
  have eb18 : B 18 = q 18 % 10 + (q 17 + carry q (L - 18)) % 10 := by
    have h := row_grow q L 17 hq (by omega) hg
    simpa only [hl18, Nat.add_zero] using h
  have ec18 : C 18 = (B 18 + 1) % 10 +
      (B 18 + carry B ((L + 1) - 19)) % 10 := by
    simpa only [hBl18] using row_ng B (L + 1) 18 hB (by omega) hB0
  have ed18 : nextColumns C (L + 1) 18 = (C 18 + 1) % 10 +
      (C 18 + carry C ((L + 1) - 19)) % 10 := by
    simpa only [hCl18] using row_ng C (L + 1) 18 hC (by omega) hC0
  have hd18 : nextColumns C (L + 1) 18 ≤ 9 := hsmall 18 (by omega)
  refine ⟨?_, ?_⟩
  · intro hq17
    have hbad : q 18 = 14 ∨ q 18 = 15 → False := by
      intro hc
      rcases hc with hq18 | hq18
      · have hqh18 : carry q (L - 18) = 1 := by rw [hq18] at rq18; omega
        have hB18 : B 18 = 12 := by rw [hq18, hq17, hqh18] at eb18; exact eb18
        rw [hB18] at ec18
        have hc18lo : 5 ≤ C 18 := by omega
        have hc18hi : C 18 ≤ 6 := by omega
        have hcd : (C 18 + 1) / 10 = 0 := by omega
        have hchd : (C 18 + carry C ((L + 1) - 19)) / 10 = 0 := by omega
        omega
      · have hqh18 : carry q (L - 18) = 1 := by rw [hq18] at rq18; omega
        have hB18 : B 18 = 13 := by rw [hq18, hq17, hqh18] at eb18; exact eb18
        rw [hB18] at ec18
        have hc18lo : 7 ≤ C 18 := by omega
        have hc18hi : C 18 ≤ 8 := by omega
        have hcd : (C 18 + 1) / 10 = 0 := by omega
        have hchd : (C 18 + carry C ((L + 1) - 19)) / 10 = 0 := by omega
        omega
    exact ⟨fun h => hbad (Or.inl h), fun h => hbad (Or.inr h)⟩
  · intro hq17
    have hBh18 : carry B ((L + 1) - 18) = 0 := by omega
    rw [hBh18] at rb18
    have hq18bound := hq.2.2.1 18 (by omega)
    have hcases : q 18 = 0 ∨ q 18 = 1 ∨ q 18 = 10 := by
      have hqd : q 18 / 10 = 0 ∨ q 18 / 10 = 1 := by omega
      have hqh : carry q (L - 18) = 0 ∨ carry q (L - 18) = 1 := by omega
      rw [hq17] at eb18
      rcases hqd with hqd | hqd <;> rcases hqh with hqh | hqh <;>
        rw [hqh] at eb18 <;> omega
    rcases hcases with hq18 | hq18 | hq18
    · have hqh18 : carry q (L - 18) = 0 := by rw [hq18] at rq18; omega
      have hB18 : B 18 = 8 := by rw [hq18, hq17, hqh18] at eb18; exact eb18
      rw [hB18] at ec18
      have hc18lo : 17 ≤ C 18 := by omega
      have hc18hi : C 18 ≤ 18 := by omega
      have hcd : (C 18 + 1) / 10 = 1 := by omega
      have hchd : (C 18 + carry C ((L + 1) - 19)) / 10 = 1 := by omega
      exact False.elim (by omega)
    · exact Or.inl hq18
    · exact Or.inr hq18


theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_eighteenth_support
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
          R (columnSum d L) L 18 = 15 ∧ Q (columnSum d L) L 18 = 10))) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seventeenth_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hOld, ?_⟩
  intro hUten hU14 hU15
  have hBase := hOld.1
  have hFifth := hBase.1.1
  have hTwo := hFifth.1.1.1.1.2 hUten
  have hThird := hFifth.1.1.1.2 hUten
  have hFourth := hFifth.1.1.2 hUten
  obtain ⟨hL20, hQ14, hQ15, hU16, hT16, hR16, hQ16,
      _hUh17, _hTh17, _hRh17, hQh17, hU17, hT17, hR17,
      hQ17, hUh18, hTh18, hQ17eq⟩ := hOld.2 hUten hU14 hU15
  have hQnine : Q (columnSum d L) L 9 = 2 := by
    rcases hFourth with hRegular | hThree
    · rcases hRegular.1 with h | h <;> omega
    · exact hThree.2.1
  have hQ12 : Q (columnSum d L) L 12 = 0 := by
    obtain ⟨_u11, _u12, _t11, _t12, _r11, _r12,
      _uc12, _uc13, _tc12, _tc13, h⟩ := hTwo
    rcases h with h | h
    · omega
    · exact h.2.2.1
  have hQ13 : Q (columnSum d L) L 13 = 0 := by
    obtain ⟨_u13, _t13, _r13, _uc14, _tc14, h⟩ := hThird
    rcases h with h | h
    · omega
    · exact h.2.1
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
  obtain ⟨hBad, hSmall⟩ :=
    actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  obtain ⟨hQl16, _hB15, _hC15, hBl16, hCl16, hBh16, hCh16⟩ :=
    future_zero_pair (Q (columnSum d L) L) L hQad hBad (by omega) hg h0 h1 hSmall
      hQ12 hQ13 hQ14 hQ15
  obtain ⟨_hQ16, _hQh17, _hB16, _hC16, hBl17, hCl17, _hBh17, _hCh17⟩ :=
    future_sixteenth_nine (Q (columnSum d L) L) L hQad hBad (by omega) hg h0
      hQ15 hQl16 (by omega) hBl16 hCl16 hBh16 hCh16
  have hFuture := future_eighteenth_filter (Q (columnSum d L) L) L
    hQad hBad hL20 hg h0 h1 hSmall hQ16 hQl16 hQh17 hQ17 hBl17 hCl17
  obtain ⟨p, W, hp, hW16, hLW, hGrowP, hPU, hP0, hP1,
      _hP13, hP14, hPl15, hPh15, _hLower15⟩ :=
    actual_incoming_three_seed t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine hTwo hThird hUten hU14
  have hPad : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  obtain ⟨hW19, hP15, hP16, _hOldNineBound⟩ :=
    incoming_nine_bound (columnSum p W) (columnSum d L) W hPad hW16 hGrowP hPU
      hP0 hP1 hP14 hPl15 hPh15 hU15 hU16
  obtain ⟨_hP17cases, hLower18, hIncomingOne⟩ :=
    incoming_eighteenth_lower (columnSum p W) (columnSum d L) W
      hPad hW19 hGrowP hPU hP1 hP15 hP16 hPl15 hU17
  have ul16 := row_bit (columnSum d L) L 16 hUad (by omega)
  have tl16 := row_bit (T (columnSum d L) L) L 16 hTad (by omega)
  have rl16 := row_bit (R (columnSum d L) L) L 16 hRad (by omega)
  have hUl17 : carry (columnSum d L) 17 = 1 := by
    rw [row_low (columnSum d L) 16, hU16]
    omega
  have hTl17 : carry (T (columnSum d L) L) 17 = 1 := by
    rw [row_low (T (columnSum d L) L) 16, hT16]
    omega
  have hRl17 : carry (R (columnSum d L) L) 17 = 1 := by
    rw [row_low (R (columnSum d L) L) 16, hR16]
    omega
  have hUl18 : carry (columnSum d L) 18 = 1 := by
    rw [row_low (columnSum d L) 17, hU17, hUl17]
  have hTl18 : carry (T (columnSum d L) L) 18 = 0 := by
    rw [row_low (T (columnSum d L) L) 17, hT17, hTl17]
  have hRl18 : carry (R (columnSum d L) L) 18 = 0 := by
    rw [row_low (R (columnSum d L) L) 17, hR17, hRl17]
  have ub19 := row_bit (columnSum d L) L (L - 19) hUad (Nat.sub_le L 19)
  have tb19 := row_bit (T (columnSum d L) L) L (L - 19) hTad (Nat.sub_le L 19)
  have rb19 := row_bit (R (columnSum d L) L) L (L - 19) hRad (Nat.sub_le L 19)
  have uh18 : 0 = (columnSum d L 18 + carry (columnSum d L) (L - 19)) / 10 := by
    simpa only [hUh18] using row_high (columnSum d L) L 18 hUad (by omega)
  have th18 : 0 = (T (columnSum d L) L 18 + carry (T (columnSum d L) L) (L - 19)) / 10 := by
    simpa only [hTh18] using row_high (T (columnSum d L) L) L 18 hTad (by omega)
  have rh18 : carry (R (columnSum d L) L) (L - 18) =
      (R (columnSum d L) L 18 + carry (R (columnSum d L) L) (L - 19)) / 10 :=
    row_high (R (columnSum d L) L) L 18 hRad (by omega)
  have te18 : T (columnSum d L) L 18 = (columnSum d L 18 + 1) % 10 +
      (columnSum d L 18 + carry (columnSum d L) (L - 19)) % 10 := by
    simpa only [T, hUl18] using row_ng (columnSum d L) L 18 hUad (by omega) hcU
  have re18 : R (columnSum d L) L 18 = T (columnSum d L) L 18 % 10 +
      (T (columnSum d L) L 18 + carry (T (columnSum d L) L) (L - 19)) % 10 := by
    simpa only [R, hTl18, Nat.add_zero] using row_ng (T (columnSum d L) L) L 18 hTad (by omega) hcT
  have qe18 : Q (columnSum d L) L 18 = R (columnSum d L) L 18 % 10 +
      (R (columnSum d L) L 18 + carry (R (columnSum d L) L) (L - 19)) % 10 := by
    simpa only [Q, hRl18, Nat.add_zero] using row_ng (R (columnSum d L) L) L 18 hRad (by omega) hcR
  have hU18bound := hUad.2.2.1 18 (by omega)
  refine ⟨?_, ?_⟩
  · intro hQ17seven
    have hRh18 : carry (R (columnSum d L) L) (L - 18) = 0 := by omega
    have rh18zero : 0 =
        (R (columnSum d L) L 18 + carry (R (columnSum d L) L) (L - 19)) / 10 := by
      simpa only [hRh18] using rh18
    obtain ⟨hU18, hT18eq, hR18eq, hQ18eq⟩ := eighteenth_seven_scalar
      (columnSum d L 18) (T (columnSum d L) L 18) (R (columnSum d L) L 18)
      (Q (columnSum d L) L 18) (carry (columnSum d L) (L - 19))
      (carry (T (columnSum d L) L) (L - 19)) (carry (R (columnSum d L) L) (L - 19))
      hU18bound hLower18 ub19 tb19 rb19 uh18 te18 th18 re18 rh18zero qe18
    obtain ⟨hW20, _hP17, _hP18, _hPh19, hLower19⟩ := hIncomingOne hU18
    have hL21 : 21 ≤ L := by omega
    obtain ⟨hNot14, hNot15⟩ := hFuture.1 hQ17seven
    have hUh19 : carry (columnSum d L) (L - 19) = 1 := by
      by_cases hOne : carry (columnSum d L) (L - 19) = 1
      · exact hOne
      · have hZero : carry (columnSum d L) (L - 19) = 0 := by omega
        have hTzero : carry (T (columnSum d L) L) (L - 19) = 0 := by
          by_cases h : carry (T (columnSum d L) L) (L - 19) = 0
          · exact h
          · have hTOne : carry (T (columnSum d L) L) (L - 19) = 1 := by omega
            have hCases : Q (columnSum d L) L 18 = 14 ∨ Q (columnSum d L) L 18 = 15 := by omega
            rcases hCases with hq | hq
            · exact False.elim (hNot14 hq)
            · exact False.elim (hNot15 hq)
        have ub20 := row_bit (columnSum d L) L (L - 20) hUad (Nat.sub_le L 20)
        have tb20 := row_bit (T (columnSum d L) L) L (L - 20) hTad (Nat.sub_le L 20)
        have uh19 : carry (columnSum d L) (L - 19) =
            (columnSum d L 19 + carry (columnSum d L) (L - 20)) / 10 :=
          row_high (columnSum d L) L 19 hUad (by omega)
        rw [hZero] at uh19
        have hU19 : columnSum d L 19 = 9 := by omega
        have hUh20 : carry (columnSum d L) (L - 20) = 0 := by omega
        have hUl19 : carry (columnSum d L) 19 = 0 := by
          rw [row_low (columnSum d L) 18, hU18, hUl18]
        have hT19 : T (columnSum d L) L 19 = 18 := by
          simpa only [T, hU19, hUl19, hUh20] using
            row_ng (columnSum d L) L 19 hUad (by omega) hcU
        have th19 : carry (T (columnSum d L) L) (L - 19) =
            (T (columnSum d L) L 19 + carry (T (columnSum d L) L) (L - 20)) / 10 :=
          row_high (T (columnSum d L) L) L 19 hTad (by omega)
        rw [hTzero, hT19] at th19
        exact False.elim (by omega)
    have hT18 : T (columnSum d L) L 18 = 4 := by omega
    have hR18 : R (columnSum d L) L 18 = 8 ∨ R (columnSum d L) L 18 = 9 := by omega
    have hq18bound := hQad.2.2.1 18 (by omega)
    have hQ18 : Q (columnSum d L) L 18 = 16 ∨ Q (columnSum d L) L 18 = 17 ∨
        Q (columnSum d L) L 18 = 18 := by omega
    exact ⟨hL21, hU18, hT18, hR18, hQ18, hUh19, hLower19⟩
  · intro hQ17eight
    have hRh18 : carry (R (columnSum d L) L) (L - 18) = 1 := by omega
    have rh18one : 1 =
        (R (columnSum d L) L 18 + carry (R (columnSum d L) L) (L - 19)) / 10 := by
      simpa only [hRh18] using rh18
    have hQ18cases := hFuture.2 hQ17eight
    have hCases := eighteenth_eight_scalar
      (columnSum d L 18) (T (columnSum d L) L 18) (R (columnSum d L) L 18)
      (Q (columnSum d L) L 18) (carry (columnSum d L) (L - 19))
      (carry (T (columnSum d L) L) (L - 19)) (carry (R (columnSum d L) L) (L - 19))
      hU18bound ub19 tb19 rb19 uh18 te18 th18 re18 rh18one qe18 hQ18cases
    rcases hCases with h | h
    · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · exact Or.inr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_three_nine_eighteenth_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport
