import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeZeroCut

/-!
SOURCE_ONLY_UNCOMPILED. Correlated column15 support for the SAME original196 U14=3 branch.
The entire ThreeZeroCut conclusion is retained. Its generic supplier and consumer remain
uncompiled dependencies at this source freeze. No new premise or numerical model is used.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport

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
      columnSum p W 0 = 10 ∧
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
      exact ⟨p, W, hp, hW16, hLW, hGrowP, hPU, hP0, hSeed⟩
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)


private theorem incoming_sixteenth_bounds
    (P U : Nat → Nat) (W : Nat)
    (hP : Admissible W P) (hW : 16 ≤ W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP0 : P 0 = 10) (hP14 : P 14 = 9)
    (hPLow15 : carry P 15 = 1) (hPHigh15 : carry P (W - 15) = 0) :
    17 ≤ W ∧ (U 15 = 9 → 9 ≤ U 16) ∧
      (10 ≤ U 15 → U 16 ≤ U 15) := by
  have hW17 : 17 ≤ W := by
    by_cases h : 17 ≤ W
    · exact h
    · have hw : W = 16 := by omega
      have hLow1 : carry P 1 = 1 := by simp only [carry, hP0]
      have hHigh1 : carry P 1 = 0 := by simpa only [hw] using hPHigh15
      omega
  have hi14 : 14 < W := by omega
  have hi15 : 15 < W := by omega
  have hi16 : 16 < W := by omega
  have hBit16 : carry P (W - 16) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 16) (Nat.sub_le W 16)
  have hRec15 : 0 = (P 15 + carry P (W - 16)) / 10 := by
    simpa only [Nat.sub_sub, hPHigh15] using
      (folded_carry_transition P W 15 hi15 hP.2.2.2.1).2
  have hP15Bound : P 15 ≤ 9 := by omega
  have hDelay14 : extended P W (W - 15) = 9 := by
    simpa only [Nat.sub_sub, hP14, hPHigh15] using
      folded_delay_update P W 14 hi14 hP.2.2.2.1
  have hEmit15 : U 15 = (P 15 + 1) % 10 + 9 := by
    have h := folded_emission_overflow P W 15 hi15 hGrowP
    rw [hPU 15 (by omega), hPLow15, hDelay14] at h
    exact h
  have hDelay15 : extended P W (W - 16) =
      (P 15 + carry P (W - 16)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update P W 15 hi15 hP.2.2.2.1
  have hEmit16 : U 16 = (P 16 + carry P 16) % 10 +
      (P 15 + carry P (W - 16)) % 10 := by
    have h := folded_emission_overflow P W 16 hi16 hGrowP
    rw [hPU 16 (by omega), hDelay15] at h
    exact h
  refine ⟨hW17, ?_, ?_⟩
  · intro hU15
    have hP15 : P 15 = 9 := by omega
    have hHigh16 : carry P (W - 16) = 0 := by omega
    have hLow16 : carry P 16 = 1 := by
      change (P 15 + carry P 15) / 10 = 1
      rw [hP15, hPLow15]
    rw [hP15, hHigh16, hLow16] at hEmit16
    omega
  · intro hU15
    have hP15 : P 15 ≤ 8 := by omega
    have hDigit15 : (P 15 + 1) % 10 = P 15 + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hU15eq : U 15 = P 15 + 10 := by
      rw [hDigit15] at hEmit15
      omega
    have hDigit16 : (P 16 + carry P 16) % 10 ≤ 9 :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hDelayBound : (P 15 + carry P (W - 16)) % 10 ≤ P 15 + 1 := by
      exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left hBit16 (P 15))
    calc
      U 16 = (P 16 + carry P 16) % 10 +
          (P 15 + carry P (W - 16)) % 10 := hEmit16
      _ ≤ 9 + (P 15 + 1) := Nat.add_le_add hDigit16 hDelayBound
      _ = U 15 := by omega

private theorem fifteenth_scalar_ranges
    (x y z a b c p q v : Nat)
    (hx0 : 9 ≤ x) (hx1 : x ≤ 18)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (_hp : p ≤ 1) (hq : q ≤ 1)
    (hU : 1 = (x + a) / 10)
    (hT : y = x % 10 + (x + a) % 10)
    (hP : p = (y + b) / 10)
    (hR : z = y % 10 + (y + b) % 10)
    (hQ : q = (z + c) / 10)
    (hValue : v = 15 + 2 * p + q)
    (hSupport : v = 15 ∨ v = 16 ∨ v = 18) :
    x ≠ 15 ∧ x ≠ 16 ∧
    (v = 15 → 10 ≤ x ∧ x ≤ 12) ∧
    (v = 16 → x = 9 ∨ (12 ≤ x ∧ x ≤ 14)) ∧
    (v = 18 → x = 9 ∨ x = 14 ∨ x = 17 ∨ x = 18) := by
  have hy : y ≤ 18 := by
    have h0 : x % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h1 : (x + a) % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega
  have hxQuot : x / 10 = 0 ∨ x / 10 = 1 := by omega
  have hyQuot : y / 10 = 0 ∨ y / 10 = 1 := by omega
  have h15 : v = 15 → 10 ≤ x ∧ x ≤ 12 := by
    intro hv
    constructor
    all_goals rcases hxQuot with hxQuot | hxQuot
    all_goals rcases hyQuot with hyQuot | hyQuot
    all_goals omega
  have h16 : v = 16 → x = 9 ∨ (12 ≤ x ∧ x ≤ 14) := by
    intro hv
    by_cases hx9 : x = 9
    · exact Or.inl hx9
    · apply Or.inr
      constructor
      all_goals rcases hxQuot with hxQuot | hxQuot
      all_goals rcases hyQuot with hyQuot | hyQuot
      all_goals omega
  have h18 : v = 18 → x = 9 ∨ x = 14 ∨ x = 17 ∨ x = 18 := by
    intro hv
    by_cases hx9 : x = 9
    · exact Or.inl hx9
    · apply Or.inr
      by_cases hx14 : x = 14
      · exact Or.inl hx14
      · apply Or.inr
        by_cases hx17 : x = 17
        · exact Or.inl hx17
        · apply Or.inr
          rcases hxQuot with hxQuot | hxQuot
          all_goals rcases hyQuot with hyQuot | hyQuot
          all_goals omega
  have hn15 : x ≠ 15 := by
    intro hx15
    rcases hSupport with hv | hv | hv
    · have h := h15 hv
      omega
    · rcases h16 hv with h | h <;> omega
    · rcases h18 hv with h | h | h | h <;> omega
  have hn16 : x ≠ 16 := by
    intro hx16
    rcases hSupport with hv | hv | hv
    · have h := h15 hv
      omega
    · rcases h16 hv with h | h <;> omega
    · rcases h18 hv with h | h | h | h <;> omega
  exact ⟨hn15, hn16, h15, h16, h18⟩

private theorem fifteenth_nine_scalar
    (y z w a b c p q v : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hU : 1 = (9 + a) / 10)
    (hT : y = 9 % 10 + (9 + a) % 10)
    (hP : p = (y + b) / 10)
    (hR : z = y % 10 + (y + b) % 10)
    (hQ : q = (z + c) / 10)
    (hEmitQ : w = (z + 1) % 10 + (z + c) % 10)
    (hValue : v = 15 + 2 * p + q)
    (hSupport : v = 15 ∨ v = 16 ∨ v = 18) :
    y = 9 ∧
    ((v = 16 ∧ z = 18 ∧ b = 0 ∧ (w = 17 ∨ w = 18)) ∨
     (v = 18 ∧ z = 9 ∧ b = 1 ∧ c = 1 ∧ w = 0)) := by
  have ha1 : a = 1 := by omega
  have hy9 : y = 9 := by rw [ha1] at hT; exact hT
  refine ⟨hy9, ?_⟩
  have hbCases : b = 0 ∨ b = 1 := by omega
  rcases hbCases with hb0 | hb1
  · have hp0 : p = 0 := by rw [hy9, hb0] at hP; exact hP
    have hz18 : z = 18 := by rw [hy9, hb0] at hR; exact hR
    have hq1 : q = 1 := by rw [hz18] at hQ; omega
    have hv16 : v = 16 := by omega
    have hw : w = 17 ∨ w = 18 := by
      rw [hz18] at hEmitQ
      omega
    exact Or.inl ⟨hv16, hz18, hb0, hw⟩
  · have hp1 : p = 1 := by rw [hy9, hb1] at hP; exact hP
    have hz9 : z = 9 := by rw [hy9, hb1] at hR; exact hR
    have hc1 : c = 1 := by
      rw [hz9] at hQ
      rcases hSupport with hv | hv | hv <;> omega
    have hv18 : v = 18 := by rw [hz9, hc1] at hQ; omega
    have hw0 : w = 0 := by rw [hz9, hc1] at hEmitQ; exact hEmitQ
    exact Or.inr ⟨hv18, hz9, hb1, hc1, hw0⟩

private theorem physical_three_fifteenth
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hL : 17 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hU14 : U 14 = 3) (hT14 : T U L 14 = 8)
    (hR14 : R U L 14 = 17 + carry (T U L) (L - 15))
    (hValue : Q U L 14 = 15 + 2 * carry (T U L) (L - 15) +
      carry (R U L) (L - 15))
    (hCut : carry U (L - 15) = 1) (hLower : 9 ≤ U 15)
    (hSupport : Q U L 14 = 15 ∨ Q U L 14 = 16 ∨ Q U L 14 = 18) :
    carry U 15 = 0 ∧ carry (T U L) 15 = 0 ∧ carry (R U L) 15 = 1 ∧
    U 15 ≠ 15 ∧ U 15 ≠ 16 ∧
    (Q U L 14 = 15 → 10 ≤ U 15 ∧ U 15 ≤ 12) ∧
    (Q U L 14 = 16 → U 15 = 9 ∨ (12 ≤ U 15 ∧ U 15 ≤ 14)) ∧
    (Q U L 14 = 18 → U 15 = 9 ∨ U 15 = 14 ∨ U 15 = 17 ∨ U 15 = 18) ∧
    (U 15 = 9 → T U L 15 = 9 ∧
      ((Q U L 14 = 16 ∧ R U L 15 = 18 ∧ carry (T U L) (L - 16) = 0 ∧
        (Q U L 15 = 17 ∨ Q U L 15 = 18)) ∨
       (Q U L 14 = 18 ∧ R U L 15 = 9 ∧ carry (T U L) (L - 16) = 1 ∧
        carry (R U L) (L - 16) = 1 ∧ Q U L 15 = 0))) := by
  have hi14 : 14 < L := by omega
  have hi15 : 15 < L := by omega
  have hULow14 : carry U 14 ≤ 1 :=
    carry_bounded U L hU.2.2.1 14 (Nat.le_of_lt hi14)
  have hTLow14 : carry (T U L) 14 ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 14 (Nat.le_of_lt hi14)
  have hRLow14 : carry (R U L) 14 ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 14 (Nat.le_of_lt hi14)
  have hTBit15 : carry (T U L) (L - 15) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 15) (Nat.sub_le L 15)
  have hRBit15 : carry (R U L) (L - 15) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 15) (Nat.sub_le L 15)
  have hUBit16 : carry U (L - 16) ≤ 1 :=
    carry_bounded U L hU.2.2.1 (L - 16) (Nat.sub_le L 16)
  have hTBit16 : carry (T U L) (L - 16) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 16) (Nat.sub_le L 16)
  have hRBit16 : carry (R U L) (L - 16) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 16) (Nat.sub_le L 16)
  have hULow15 : carry U 15 = 0 := by
    change (U 14 + carry U 14) / 10 = 0
    rw [hU14]
    omega
  have hTLow15 : carry (T U L) 15 = 0 := by
    change (T U L 14 + carry (T U L) 14) / 10 = 0
    rw [hT14]
    omega
  have hRLow15 : carry (R U L) 15 = 1 := by
    change (R U L 14 + carry (R U L) 14) / 10 = 1
    rw [hR14]
    omega
  have hURec : 1 = (U 15 + carry U (L - 16)) / 10 := by
    simpa only [Nat.sub_sub, hCut] using
      (folded_carry_transition U L 15 hi15 hU.2.2.2.1).2
  have hTEmit : T U L 15 = (U 15) % 10 +
      (U 15 + carry U (L - 16)) % 10 := by
    simpa only [T, Nat.sub_sub, hULow15, Nat.add_zero] using
      folded_emission_no_overflow U L 15 hi15 hU.2.2.2.1 hcU
  have hTRec : carry (T U L) (L - 15) =
      (T U L 15 + carry (T U L) (L - 16)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (T U L) L 15 hi15 hT.2.2.2.1).2
  have hREmit : R U L 15 = (T U L 15) % 10 +
      (T U L 15 + carry (T U L) (L - 16)) % 10 := by
    simpa only [R, Nat.sub_sub, hTLow15, Nat.add_zero] using
      folded_emission_no_overflow (T U L) L 15 hi15 hT.2.2.2.1 hcT
  have hRRec : carry (R U L) (L - 15) =
      (R U L 15 + carry (R U L) (L - 16)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (R U L) L 15 hi15 hR.2.2.2.1).2
  have hQEmit : Q U L 15 = (R U L 15 + 1) % 10 +
      (R U L 15 + carry (R U L) (L - 16)) % 10 := by
    simpa only [Q, Nat.sub_sub, hRLow15] using
      folded_emission_no_overflow (R U L) L 15 hi15 hR.2.2.2.1 hcR
  have hRanges := fifteenth_scalar_ranges
    (U 15) (T U L 15) (R U L 15)
    (carry U (L - 16)) (carry (T U L) (L - 16)) (carry (R U L) (L - 16))
    (carry (T U L) (L - 15)) (carry (R U L) (L - 15)) (Q U L 14)
    hLower (hU.2.2.1 15 hi15) hUBit16 hTBit16 hRBit16 hTBit15 hRBit15
    hURec hTEmit hTRec hREmit hRRec hValue hSupport
  obtain ⟨hn15, hn16, h15, h16, h18⟩ := hRanges
  refine ⟨hULow15, hTLow15, hRLow15, hn15, hn16, h15, h16, h18, ?_⟩
  intro hU15
  have hURec9 : 1 = (9 + carry U (L - 16)) / 10 := by
    simpa only [hU15] using hURec
  have hTEmit9 : T U L 15 = 9 % 10 + (9 + carry U (L - 16)) % 10 := by
    simpa only [hU15] using hTEmit
  exact fifteenth_nine_scalar
    (T U L 15) (R U L 15) (Q U L 15)
    (carry U (L - 16)) (carry (T U L) (L - 16)) (carry (R U L) (L - 16))
    (carry (T U L) (L - 15)) (carry (R U L) (L - 15)) (Q U L 14)
    hUBit16 hTBit16 hRBit16 hURec9 hTEmit9 hTRec hREmit hRRec hQEmit hValue hSupport

theorem actual196_0001000_ten_eight_seventeen_fourteen_three_fifteenth_support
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
      (10 ≤ columnSum d L 15 → columnSum d L 16 ≤ columnSum d L 15)) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenFourteenThreeZeroCut.actual196_0001000_ten_eight_seventeen_fourteen_three_zero_cut
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hOld, ?_⟩
  intro hUten hU14
  have hFifth := hOld.1
  have hTwo := hFifth.1.1.1.1.2 hUten
  have hThird := hFifth.1.1.1.2 hUten
  have hFourth := hFifth.1.1.2 hUten
  obtain ⟨hCut, _hNot14, hSupport⟩ := hOld.2 hUten hU14
  obtain ⟨p, W, hp, hW16, hLW, hGrowP, hPU, hP0,
      _hP13, hP14, hPLow15, hPHigh15, hLower⟩ :=
    actual_incoming_three_seed
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine hTwo hThird hUten hU14
  have hPad : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  obtain ⟨hW17, hIncomingNine, hIncomingHigh⟩ :=
    incoming_sixteenth_bounds (columnSum p W) (columnSum d L) W
      hPad hW16 hGrowP hPU hP0 hP14 hPLow15 hPHigh15
  have hL18 : 18 ≤ L := by
    calc
      18 = 17 + 1 := rfl
      _ ≤ W + 1 := Nat.add_le_add_right hW17 1
      _ = L := hLW.symm
  have hUad : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hTad : Admissible L (T (columnSum d L) L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hUad
  have hRad : Admissible L (R (columnSum d L) L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hTad
  rcases hFourth with hRegular | hThree
  · rcases hRegular.1 with hFour | hNine
    · exact False.elim ((by decide : (3 : Nat) ≠ 4) (hU14.symm.trans hFour))
    · exact False.elim ((by decide : (3 : Nat) ≠ 9) (hU14.symm.trans hNine))
  · obtain ⟨_hSame14, _hQnine, hT14, hR14, hQ14⟩ := hThree
    have hT14' : T (columnSum d L) L 14 = 8 := by
      simpa only [hCut] using hT14
    have hR14' : R (columnSum d L) L 14 =
        17 + carry (T (columnSum d L) L) (L - 15) := by
      simpa only [hCut] using hR14
    have hQ14' : Q (columnSum d L) L 14 =
        15 + 2 * carry (T (columnSum d L) L) (L - 15) +
          carry (R (columnSum d L) L) (L - 15) := by
      simpa only [hCut] using hQ14
    obtain ⟨hLowU, hLowT, hLowR, hn15, hn16, h15, h16, h18, hNine⟩ :=
      physical_three_fifteenth (columnSum d L) L hUad hTad hRad
        (Nat.le_trans (by decide : 17 ≤ 18) hL18)
        hcU hcT hcR hU14 hT14' hR14' hQ14' hCut hLower hSupport
    exact ⟨hL18, hLowU, hLowT, hLowR, hn15, hn16, h15, h16, h18,
      hNine, hIncomingNine, hIncomingHigh⟩

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_three_fifteenth_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport
