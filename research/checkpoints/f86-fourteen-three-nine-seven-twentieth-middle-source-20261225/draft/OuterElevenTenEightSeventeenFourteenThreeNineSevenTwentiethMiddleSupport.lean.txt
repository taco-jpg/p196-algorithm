import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion

/-!
SOURCE_ONLY_UNCOMPILED. The entire prior U20-fourteen exclusion conclusion and original 17/14/five telescope are retained.
This selected middle continuation derives nine correlated rows and the stated next-column restrictions on the SAME A/P/U and B/C/D histories.
The P20=3, P21=0 edge is retained. No realizability or complete branch-exclusion claim is made.
Private accepted transfer text is reused exactly as previously output-qualified; no generic induction is rederived.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport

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

def TwentiethMiddleRows (u20 q19 q20 cu ct cr : Nat) : Prop :=
  (u20 = 11 ∧ q19 = 16 ∧ q20 = 11 ∧ cu = 0 ∧ ct = 1 ∧ cr = 0) ∨
  (u20 = 11 ∧ q19 = 16 ∧ q20 = 12 ∧ cu = 0 ∧ ct = 1 ∧ cr = 1) ∨
  (u20 = 11 ∧ q19 = 16 ∧ q20 = 13 ∧ cu = 1 ∧ ct = 0 ∧ cr = 0) ∨
  (u20 = 12 ∧ q19 = 16 ∧ q20 = 9 ∧ cu = 0 ∧ ct = 1 ∧ cr = 0) ∨
  (u20 = 12 ∧ q19 = 16 ∧ q20 = 18 ∧ cu = 0 ∧ ct = 0 ∧ cr = 1) ∨
  (u20 = 12 ∧ q19 = 17 ∧ q20 = 1 ∧ cu = 1 ∧ ct = 0 ∧ cr = 0) ∨
  (u20 = 12 ∧ q19 = 17 ∧ q20 = 2 ∧ cu = 1 ∧ ct = 0 ∧ cr = 1) ∨
  (u20 = 13 ∧ q19 = 17 ∧ q20 = 6 ∧ cu = 0 ∧ ct = 0 ∧ cr = 1) ∨
  (u20 = 13 ∧ q19 = 17 ∧ q20 = 10 ∧ cu = 1 ∧ ct = 0 ∧ cr = 1)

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

private theorem incoming_grand_twelve
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 14 ≤ V) (hW : 16 ≤ W)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA8 : A 8 = 6 ∨ A 8 = 15) (hALow8 : carry A 8 = 1)
    (hP8 : P 8 = 8) (hPLow8 : carry P 8 = 0)
    (hP9 : P 9 = 9) (hPHigh10 : carry P (W - 10) = 0)
    (hU10 : U 10 = 14) (hU11 : U 11 = 9) (hU12 : U 12 = 9) :
    (A 11 = 2 ∨ A 11 = 11) ∧ carry A 12 = A 11 / 10 ∧ P 12 = 5 := by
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
  have hLow12 : carry A 12 = A 11 / 10 := by
    have hbit := carry_bounded A V hA.2.2.1 11 (Nat.le_of_lt (hAi 11 (by decide)))
    rw [hALow12]
    rcases hA11 with h | h <;> rw [h] <;> omega
  exact ⟨hA11, hLow12, hP12⟩

private theorem actual_grand_three_frame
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
    ∃ (a p : Nat → Nat) (V W : Nat),
      Canonical (orbit 196 (t - 2)) a V ∧
      Canonical (orbit 196 (t - 1)) p W ∧
      15 ≤ V ∧ W = V + 1 ∧ L = W + 1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum p W) W = 1 ∧
      (∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i) ∧
      (∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i) ∧
      columnSum a V 1 = 16 ∧
      (columnSum a V 11 = 2 ∨ columnSum a V 11 = 11) ∧
      carry (columnSum a V) 12 = columnSum a V 11 / 10 ∧
      columnSum p W 12 = 5 ∧ columnSum p W 0 = 10 ∧ columnSum p W 1 = 6 ∧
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
      obtain ⟨hA11, hALow12, hP12⟩ :=
        incoming_grand_twelve
          (columnSum a V) (columnSum p W) (columnSum d L) V W
          hAad hPad hV14 hW16 hGrowA hGrowP hAP hPU
          hA8 hALow8 hP8 hPLow8 hP9 hPHigh10 hu14 hPlateau.1 hPlateau.2.1
      exact ⟨a, p, V, W, ha, hp, hV15, hWV, hLW, hGrowA, hGrowP,
        hAP, hPU, hA1, hA11, hALow12, hP12, hP0, hP1, hSeed⟩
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

private theorem middle_predecessor_scalar
    (a z delta back low y : Nat)
    (hDelta : delta ≤ 1) (hLow : low ≤ 1)
    (hBackEq : back = (a + delta) / 10)
    (hBalance : a + back + 2 = 1 + 10 * low)
    (hy : y = (z + low) % 10 + (a + delta) % 10) :
    a = 9 ∧ low = 1 ∧ delta = 0 ∧ 9 ≤ y := by
  have ha : a = 9 := by omega
  have hb : back = 0 := by omega
  have hl : low = 1 := by omega
  have hd : delta = 0 := by omega
  refine ⟨ha, hl, hd, ?_⟩
  rw [ha, hl, hd] at hy
  omega



private theorem grand_twentieth_one_lower
    (A P : Nat → Nat) (V : Nat)
    (hA : Admissible V A) (hV : 22 ≤ V)
    (hGrowA : carry A V = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hA11 : A 11 = 2 ∨ A 11 = 11)
    (hAl12 : carry A 12 = A 11 / 10)
    (hP12 : P 12 = 5) (hP13 : P 13 = 13)
    (hP14 : P 14 = 9) (hP15 : P 15 = 9)
    (hP16 : P 16 = 8) (hP17 : P 17 = 11)
    (hP18 : P 18 = 9) (hP19 : P 19 = 9)
    (hP20 : P 20 = 1) :
    A 20 = 9 ∧ carry A 21 = 1 ∧
      carry A (V - 21) = 0 ∧ 9 ≤ P 21 := by
  have hhigh : ∀ i, carry A (V - i) ≤ 1 := by
    intro i
    exact row_bit A V (V - i) hA (Nat.sub_le V i)
  have hAh11 : carry A (V - 11) = A 11 / 10 := by
    have hr : carry A (V - 11) = (A 11 + carry A (V - 12)) / 10 :=
      row_high A V 11 hA (by omega)
    have hb := hhigh 12
    rcases hA11 with h | h <;> rw [h] at hr ⊢ <;> omega
  have hPrevious11 : A 11 = 2 + 9 * carry A (V - 11) := by
    rw [hAh11]
    rcases hA11 with h | h <;> rw [h]
  have hLow12 : carry A 12 = carry A (V - 11) := by
    rw [hAl12, hAh11]
  have hNext12 : nextColumns A V 12 = 2 + 3 := by
    rw [hAP 12 (by omega), hP12]
  have hStep12 : A 12 = 3 + 9 * carry A (V - 12) ∧
      carry A 13 = carry A (V - 12) :=
    matched_e_step A V 12 2 3 hA (by decide) (by omega) hGrowA
      (by decide) (by decide) hPrevious11 hLow12 hNext12
  have hGrowth13 : nextColumns A V 13 + 10 * carry A (V - 12) =
      DecimalDigits.output A 13 + A 12 + carry A (V - 13) :=
    growth_identity A V 13 hA hGrowA (by decide) (by omega)
  rw [hAP 13 (by omega), hP13, hStep12.1] at hGrowth13
  have hColumn13 : DecimalDigits.output A 13 + 10 * carry A 14 =
      A 13 + carry A 13 := column_equation A 13
  rw [hStep12.2] at hColumn13
  have hBalance13 : A 13 + carry A (V - 13) = 10 + 10 * carry A 14 :=
    matched_frame_balance (A 13) 13 3 10 (carry A (V - 12))
      (carry A (V - 13)) (DecimalDigits.output A 13) (carry A 14)
      rfl hGrowth13 hColumn13
  have hA13bound := hA.2.2.1 13 (by omega)
  have hAh13bound := hhigh 13
  have hAl13bound := row_bit A V 13 hA (by omega)
  have hLow13 : carry A 14 = (A 13 + carry A 13) / 10 := row_low A 13
  have hA13 : A 13 = 9 := by omega
  have hAl14 : carry A 14 = 0 := by omega
  have hAh13 : carry A (V - 13) = 1 := by omega
  have hAh14 : carry A (V - 14) = 1 := by
    have hr : carry A (V - 13) = (A 13 + carry A (V - 14)) / 10 :=
      row_high A V 13 hA (by omega)
    have hb := hhigh 14
    rw [hAh13, hA13] at hr
    omega
  have e14 : (9 : Nat) = A 14 % 10 := by
    have he : P 14 = (A 14 + carry A 14) % 10 +
        (A 13 + carry A (V - 14)) % 10 := by
      have h := row_grow A V 13 hA (by omega) hGrowA
      rw [hAP 14 (by omega)] at h
      exact h
    simpa only [hP14, hAl14, hA13, hAh14, Nat.add_zero] using he
  have hA14bound := hA.2.2.1 14 (by omega)
  have hA14 : A 14 = 9 := by omega
  have hAl15 : carry A 15 = 0 := by
    rw [row_low A 14, hA14, hAl14]
  have hAh15 : carry A (V - 15) = 1 := by
    have hr : carry A (V - 14) = (A 14 + carry A (V - 15)) / 10 :=
      row_high A V 14 hA (by omega)
    have hb := hhigh 15
    rw [hAh14, hA14] at hr
    omega
  have e15 : (9 : Nat) = A 15 % 10 := by
    have he : P 15 = (A 15 + carry A 15) % 10 +
        (A 14 + carry A (V - 15)) % 10 := by
      have h := row_grow A V 14 hA (by omega) hGrowA
      rw [hAP 15 (by omega)] at h
      exact h
    simpa only [hP15, hAl15, hA14, hAh15, Nat.add_zero] using he
  have hA15bound := hA.2.2.1 15 (by omega)
  have hA15 : A 15 = 9 := by omega
  have hAl16 : carry A 16 = 0 := by
    rw [row_low A 15, hA15, hAl15]
  have hAh16 : carry A (V - 16) = 1 := by
    have hr : carry A (V - 15) = (A 15 + carry A (V - 16)) / 10 :=
      row_high A V 15 hA (by omega)
    have hb := hhigh 16
    rw [hAh15, hA15] at hr
    omega
  have e16 : (8 : Nat) = A 16 % 10 := by
    have he : P 16 = (A 16 + carry A 16) % 10 +
        (A 15 + carry A (V - 16)) % 10 := by
      have h := row_grow A V 15 hA (by omega) hGrowA
      rw [hAP 16 (by omega)] at h
      exact h
    simpa only [hP16, hAl16, hA15, hAh16, Nat.add_zero] using he
  have hA16bound := hA.2.2.1 16 (by omega)
  have hA16 : A 16 = 18 := by
    have hr : carry A (V - 16) = (A 16 + carry A (V - 17)) / 10 :=
      row_high A V 16 hA (by omega)
    have hb := hhigh 17
    rw [hAh16] at hr
    omega
  have hAl17 : carry A 17 = 1 := by
    rw [row_low A 16, hA16, hAl16]
  have hPrevious16 : A 16 = 9 + 9 * carry A (V - 16) := by
    rw [hA16, hAh16]
  have hMatched17 : carry A 17 = carry A (V - 16) := by
    rw [hAl17, hAh16]
  have hNext17 : nextColumns A V 17 = 9 + 2 := by
    rw [hAP 17 (by omega), hP17]
  have hStep17 : A 17 = 2 + 9 * carry A (V - 17) ∧
      carry A 18 = carry A (V - 17) :=
    matched_e_step A V 17 9 2 hA (by decide) (by omega) hGrowA
      (by decide) (by decide) hPrevious16 hMatched17 hNext17
  have hNext18 : nextColumns A V 18 = 2 + 7 := by
    rw [hAP 18 (by omega), hP18]
  have hStep18 : A 18 = 7 + 9 * carry A (V - 18) ∧
      carry A 19 = carry A (V - 18) :=
    matched_e_step A V 18 2 7 hA (by decide) (by omega) hGrowA
      (by decide) (by decide) hStep17.1 hStep17.2 hNext18
  have hNext19 : nextColumns A V 19 = 7 + 2 := by
    rw [hAP 19 (by omega), hP19]
  have hStep19 : A 19 = 2 + 9 * carry A (V - 19) ∧
      carry A 20 = carry A (V - 19) :=
    matched_e_step A V 19 7 2 hA (by decide) (by omega) hGrowA
      (by decide) (by decide) hStep18.1 hStep18.2 hNext19
  have hGrowth20 : nextColumns A V 20 + 10 * carry A (V - 19) =
      DecimalDigits.output A 20 + A 19 + carry A (V - 20) :=
    growth_identity A V 20 hA hGrowA (by decide) (by omega)
  rw [hAP 20 (by omega), hP20, hStep19.1] at hGrowth20
  have hColumn20 : DecimalDigits.output A 20 + 10 * carry A 21 =
      A 20 + carry A 20 := column_equation A 20
  rw [hStep19.2] at hColumn20
  have hBalance20 : A 20 + carry A (V - 20) + 2 =
      1 + 10 * carry A 21 := by omega
  have hHigh20 : carry A (V - 20) =
      (A 20 + carry A (V - 21)) / 10 :=
    row_high A V 20 hA (by omega)
  have e21 : P 21 = (A 21 + carry A 21) % 10 +
      (A 20 + carry A (V - 21)) % 10 := by
    have h : nextColumns A V 21 = (A 21 + carry A 21) % 10 +
        (A 20 + carry A (V - 21)) % 10 :=
      row_grow A V 20 hA (by omega) hGrowA
    rw [hAP 21 (by omega)] at h
    exact h
  exact middle_predecessor_scalar (A 20) (A 21)
    (carry A (V - 21)) (carry A (V - 20)) (carry A 21) (P 21)
    (hhigh 21) (row_bit A V 21 hA (by omega)) hHigh20 hBalance20 e21



private theorem middle_bad_C_scalar
    (v c : Nat) (hc : c ≤ 1)
    (hv : (5 ≤ v ∧ v ≤ 8) ∨ (15 ≤ v ∧ v ≤ 18))
    (hd : (v + 1) % 10 + (v + c) % 10 ≤ 9) : False := by
  rcases hv with hv | hv
  · have hm1 : (v + 1) % 10 = v + 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (v + c) % 10 = v + c := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at hd
    omega
  · have hm1 : (v + 1) % 10 = v + 1 - 10 := by omega
    have hm2 : (v + c) % 10 = v + c - 10 := by omega
    rw [hm1, hm2] at hd
    omega

private theorem middle_bad_B_scalar
    (x b v c : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (hx : x = 7 ∨ x = 8 ∨ x = 12 ∨ x = 13)
    (hv : v = (x + 1) % 10 + (x + b) % 10)
    (hd : (v + 1) % 10 + (v + c) % 10 ≤ 9) : False := by
  have hvc : (5 ≤ v ∧ v ≤ 8) ∨ (15 ≤ v ∧ v ≤ 18) := by
    rcases hx with hx | hx | hx | hx <;> rw [hx] at hv <;> omega
  exact middle_bad_C_scalar v c hc hvc hd



private theorem middle_future_scalar
    (q19 q20 qh20 qh21 b20 bh20 bh21 c19 c20 ch20 ch21 : Nat)
    (hqh21 : qh21 ≤ 1) (hbh21 : bh21 ≤ 1)
    (hch20 : ch20 ≤ 1) (hch21 : ch21 ≤ 1)
    (hqback : qh20 = (q20 + qh21) / 10)
    (hbback : bh20 = (b20 + bh21) / 10)
    (hcback : ch20 = (c20 + ch21) / 10)
    (hbe : b20 = (q20 + 1) % 10 + (q19 + qh20) % 10)
    (hce19 : c19 = 2 * q19 - 21 + bh20)
    (hce20 : c20 = (b20 + 1) % 10 + (b20 + bh21) % 10)
    (hd19 : (c19 + 1) % 10 + (c19 + ch20) % 10 ≤ 9)
    (hd20 : (c20 + 1) % 10 + (c20 + ch21) % 10 ≤ 9) :
    (q19 = 16 → q20 ≠ 10 ∧ q20 ≠ 14 ∧ q20 ≠ 15) ∧
    (q19 = 17 → q20 ≠ 0 ∧ q20 ≠ 4 ∧ q20 ≠ 5 ∧
      q20 ≠ 7 ∧ q20 ≠ 8 ∧ q20 ≠ 9) := by
  have hbad : (b20 = 7 ∨ b20 = 8 ∨ b20 = 12 ∨ b20 = 13) → False := by
    intro h
    exact middle_bad_B_scalar b20 bh21 c20 ch21 hbh21 hch21 h hce20 hd20
  have hhighBad : q19 = 17 → (b20 = 15 ∨ b20 = 16) → False := by
    intro h19 hb
    have hbh20 : bh20 = 1 := by
      rcases hb with hb | hb <;> rw [hb] at hbback <;> omega
    have hc19 : c19 = 14 := by
      rw [h19, hbh20] at hce19
      omega
    have hch : ch20 = 0 := by
      rw [hc19] at hd19
      omega
    have hcHi : c20 ≤ 9 := by
      rw [hch] at hcback
      omega
    have hcLo : 11 ≤ c20 := by
      rcases hb with hb | hb <;> rw [hb] at hce20 <;> omega
    omega
  refine ⟨?_, ?_⟩
  · intro h19
    refine ⟨?_, ?_, ?_⟩
    · intro h20
      have hh : qh20 = 1 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 8 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inl hb))
    · intro h20
      have hh : qh20 = 1 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 12 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inr (Or.inl hb)))
    · intro h20
      have hh : qh20 = 1 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 13 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inr (Or.inr hb)))
  · intro h19
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h20
      have hh : qh20 = 0 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 8 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inl hb))
    · intro h20
      have hh : qh20 = 0 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 12 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inr (Or.inl hb)))
    · intro h20
      have hh : qh20 = 0 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 13 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hbad (Or.inr (Or.inr (Or.inr hb)))
    · intro h20
      have hh : qh20 = 0 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 15 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hhighBad h19 (Or.inl hb)
    · intro h20
      have hh : qh20 = 0 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 16 := by
        rw [h19, h20, hh] at hbe
        omega
      exact hhighBad h19 (Or.inr hb)
    · intro h20
      have hh : qh20 = 0 ∨ qh20 = 1 := by
        rw [h20] at hqback
        omega
      have hb : b20 = 7 ∨ b20 = 8 := by
        rcases hh with hh | hh <;> rw [h19, h20, hh] at hbe <;> omega
      rcases hb with hb | hb
      · exact hbad (Or.inl hb)
      · exact hbad (Or.inr (Or.inl hb))



private theorem future_middle_data
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 22 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h17 : q 17 = 7) (h18 : q 18 = 17) (h19 : q 19 = 16 ∨ q 19 = 17) :
    let B := nextColumns q L
    let C := nextColumns B (L + 1)
    Admissible (L + 1) C ∧ carry q 20 = 1 ∧
    B 18 = 15 ∧ B 19 = q 19 - 1 ∧
    carry B 19 = 1 ∧ carry B 20 = 1 ∧
    carry C 19 = 1 ∧ carry C 20 = 1 ∧
    C 19 = 2 * q 19 - 21 + carry B ((L + 1) - 20) ∧
    (q 19 = 16 → q 20 ≠ 10 ∧ q 20 ≠ 14 ∧ q 20 ≠ 15) ∧
    (q 19 = 17 → q 20 ≠ 0 ∧ q 20 ≠ 4 ∧ q 20 ≠ 5 ∧
      q 20 ≠ 7 ∧ q 20 ≠ 8 ∧ q 20 ≠ 9) := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  change Admissible (L + 1) B at hB
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have hC : Admissible (L + 1) C := by
    simpa only [nextWidth, hB0, if_true] using
      NormalizationBridge.admissible_next B (L + 1) hB
  have qbit : ∀ i, carry q (L - i) ≤ 1 := by
    intro i
    exact row_bit q L (L - i) hq (Nat.sub_le L i)
  have bbit : ∀ i, carry B ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit B (L + 1) ((L + 1) - i) hB (Nat.sub_le (L + 1) i)
  have cbit : ∀ i, carry C ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit C (L + 1) ((L + 1) - i) hC (Nat.sub_le (L + 1) i)
  have ql17bound := row_bit q L 17 hq (by omega)
  have ql18 : carry q 18 = 0 := by
    rw [row_low q 17, h17]
    omega
  have ql19 : carry q 19 = 1 := by
    rw [row_low q 18, h18, ql18]
  have ql20 : carry q 20 = 1 := by
    rw [row_low q 19, ql19]
    rcases h19 with h | h <;> rw [h]
  have qh18 : carry q (L - 18) = 1 := by
    have hr : carry q (L - 18) = (q 18 + carry q (L - 19)) / 10 :=
      row_high q L 18 hq (by omega)
    have hb := qbit 19
    rw [h18] at hr
    omega
  have qh19 : carry q (L - 19) = 1 := by
    have hr : carry q (L - 19) = (q 19 + carry q (L - 20)) / 10 :=
      row_high q L 19 hq (by omega)
    have hb := qbit 20
    rcases h19 with h | h <;> rw [h] at hr <;> omega
  have b18 : B 18 = 15 := by
    simpa only [h18, ql18, h17, qh18] using
      row_grow q L 17 hq (by omega) hg
  have b19 : B 19 = q 19 - 1 := by
    have he : B 19 = (q 19 + 1) % 10 + 8 := by
      simpa only [ql19, h18, qh19] using row_grow q L 18 hq (by omega) hg
    rcases h19 with h | h <;> rw [h] at he ⊢ <;> omega
  have eb20 : B 20 = (q 20 + 1) % 10 + (q 19 + carry q (L - 20)) % 10 := by
    simpa only [ql20] using row_grow q L 19 hq (by omega) hg

  have bl18bound := row_bit B (L + 1) 18 hB (by omega)
  have bl19 : carry B 19 = 1 := by
    rw [row_low B 18, b18]
    omega
  have bl20 : carry B 20 = 1 := by
    rw [row_low B 19, b19, bl19]
    rcases h19 with h | h <;> rw [h]
  have bh19 : carry B ((L + 1) - 19) = 1 := by
    have hr : carry B ((L + 1) - 19) =
        (B 19 + carry B ((L + 1) - 20)) / 10 :=
      row_high B (L + 1) 19 hB (by omega)
    have hb := bbit 20
    rw [b19] at hr
    rcases h19 with h | h <;> rw [h] at hr <;> omega
  have ec18 : C 18 = (15 + carry B 18) % 10 + 6 := by
    simpa only [b18, bh19] using
      row_ng B (L + 1) 18 hB (by omega) hB0
  have c18lo : 11 ≤ C 18 := by omega
  have c18hi : C 18 ≤ 12 := by omega
  have cl18bound := row_bit C (L + 1) 18 hC (by omega)
  have cl19 : carry C 19 = 1 := by
    rw [row_low C 18]
    omega
  have ec19 : C 19 = 2 * q 19 - 21 + carry B ((L + 1) - 20) := by
    have he : C 19 = (B 19 + 1) % 10 +
        (B 19 + carry B ((L + 1) - 20)) % 10 := by
      simpa only [bl19] using row_ng B (L + 1) 19 hB (by omega) hB0
    have hb := bbit 20
    rw [b19] at he
    rcases h19 with h | h <;> rw [h] at he ⊢ <;> omega
  have cl20 : carry C 20 = 1 := by
    have hb := bbit 20
    rw [row_low C 19, ec19, cl19]
    rcases h19 with h | h <;> rw [h] <;> omega
  have ec20 : C 20 = (B 20 + 1) % 10 +
      (B 20 + carry B ((L + 1) - 21)) % 10 := by
    simpa only [bl20] using row_ng B (L + 1) 20 hB (by omega) hB0
  have eq20 : carry q (L - 20) = (q 20 + carry q (L - 21)) / 10 :=
    row_high q L 20 hq (by omega)
  have eB20 : carry B ((L + 1) - 20) =
      (B 20 + carry B ((L + 1) - 21)) / 10 :=
    row_high B (L + 1) 20 hB (by omega)
  have eC20 : carry C ((L + 1) - 20) =
      (C 20 + carry C ((L + 1) - 21)) / 10 :=
    row_high C (L + 1) 20 hC (by omega)
  have d19 : (C 19 + 1) % 10 +
      (C 19 + carry C ((L + 1) - 20)) % 10 ≤ 9 := by
    have he : nextColumns C (L + 1) 19 = (C 19 + 1) % 10 +
        (C 19 + carry C ((L + 1) - 20)) % 10 := by
      simpa only [cl19] using row_ng C (L + 1) 19 hC (by omega) hC0
    rw [← he]
    exact hsmall 19 (by omega)
  have d20 : (C 20 + 1) % 10 +
      (C 20 + carry C ((L + 1) - 21)) % 10 ≤ 9 := by
    have he : nextColumns C (L + 1) 20 = (C 20 + 1) % 10 +
        (C 20 + carry C ((L + 1) - 21)) % 10 := by
      simpa only [cl20] using row_ng C (L + 1) 20 hC (by omega) hC0
    rw [← he]
    exact hsmall 20 (by omega)
  have hf := middle_future_scalar
    (q 19) (q 20) (carry q (L - 20)) (carry q (L - 21))
    (B 20) (carry B ((L + 1) - 20)) (carry B ((L + 1) - 21))
    (C 19) (C 20) (carry C ((L + 1) - 20)) (carry C ((L + 1) - 21))
    (qbit 21) (bbit 21) (cbit 20) (cbit 21)
    eq20 eB20 eC20 eb20 ec19 ec20 d19 d20
  exact ⟨hC, ql20, b18, b19, bl19, bl20, cl19, cl20, ec19, hf⟩


private theorem future_six_next
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L + 1) (nextColumns q L))
    (hL : 22 ≤ L) (hg : carry q L = 1)
    (hB0 : carry (nextColumns q L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) j ≤ 9)
    (h17 : q 17 = 7) (h18 : q 18 = 17)
    (h19 : q 19 = 17) (h20 : q 20 = 6) :
    q 21 = 3 ∨ q 21 = 12 := by
  let B := nextColumns q L
  let C := nextColumns B (L + 1)
  rcases future_middle_data q L hq hB hL hg hB0 hC0 hsmall
      h17 h18 (Or.inr h19) with
    ⟨hC, ql20, b18, b19, bl19, bl20, cl19, cl20, ec19, hf⟩
  change Admissible (L + 1) B at hB
  change Admissible (L + 1) C at hC
  change carry B (L + 1) = 0 at hB0
  change carry C (L + 1) = 0 at hC0
  change carry B 20 = 1 at bl20
  change carry C 19 = 1 at cl19
  change C 19 = 2 * q 19 - 21 + carry B ((L + 1) - 20) at ec19
  change ∀ j, j < L + 1 → nextColumns C (L + 1) j ≤ 9 at hsmall
  have qbit : ∀ i, carry q (L - i) ≤ 1 := by
    intro i
    exact row_bit q L (L - i) hq (Nat.sub_le L i)
  have bbit : ∀ i, carry B ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit B (L + 1) ((L + 1) - i) hB (Nat.sub_le (L + 1) i)
  have cbit : ∀ i, carry C ((L + 1) - i) ≤ 1 := by
    intro i
    exact row_bit C (L + 1) ((L + 1) - i) hC (Nat.sub_le (L + 1) i)
  have qh20 : carry q (L - 20) = 0 := by
    have he : carry q (L - 20) = (q 20 + carry q (L - 21)) / 10 :=
      row_high q L 20 hq (by omega)
    have hb := qbit 21
    rw [h20] at he
    omega
  have b20 : B 20 = 14 := by
    simpa only [h20, ql20, h19, qh20] using row_grow q L 19 hq (by omega) hg
  have bh20 : carry B ((L + 1) - 20) = 1 := by
    have he : carry B ((L + 1) - 20) =
        (B 20 + carry B ((L + 1) - 21)) / 10 :=
      row_high B (L + 1) 20 hB (by omega)
    have hb := bbit 21
    rw [b20] at he
    omega
  have c19 : C 19 = 14 := by
    rw [h19, bh20] at ec19
    omega
  have ch20 : carry C ((L + 1) - 20) = 0 := by
    have he : nextColumns C (L + 1) 19 =
        5 + (14 + carry C ((L + 1) - 20)) % 10 := by
      simpa only [c19, cl19] using row_ng C (L + 1) 19 hC (by omega) hC0
    have hb := cbit 20
    have hd := hsmall 19 (by omega)
    rw [he] at hd
    omega
  have ec20 : C 20 = 9 + carry B ((L + 1) - 21) := by
    have he : C 20 = (14 + 1) % 10 +
        (14 + carry B ((L + 1) - 21)) % 10 := by
      simpa only [b20, bl20] using row_ng B (L + 1) 20 hB (by omega) hB0
    have hb := bbit 21
    omega
  have rc20 : 0 = (C 20 + carry C ((L + 1) - 21)) / 10 := by
    simpa only [ch20] using row_high C (L + 1) 20 hC (by omega)
  have bh21 : carry B ((L + 1) - 21) = 0 := by omega
  have c20 : C 20 = 9 := by omega
  have ch21 : carry C ((L + 1) - 21) = 0 := by
    rw [c20] at rc20
    omega
  have ql21 : carry q 21 = 0 := by
    rw [row_low q 20, h20, ql20]
  have bl21 : carry B 21 = 1 := by
    rw [row_low B 20, b20, bl20]
  have eb21 : B 21 = q 21 % 10 + 6 + carry q (L - 21) := by
    have he : B 21 = (q 21 + 0) % 10 +
        (6 + carry q (L - 21)) % 10 := by
      simpa only [ql21, h20] using row_grow q L 20 hq (by omega) hg
    have hb := qbit 21
    have hm : (6 + carry q (L - 21)) % 10 = 6 + carry q (L - 21) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at he
    simpa only [Nat.add_zero, Nat.add_assoc] using he
  have b21lo : 6 ≤ B 21 := by omega
  have rb21 : 0 = (B 21 + carry B ((L + 1) - 22)) / 10 := by
    simpa only [bh21] using row_high B (L + 1) 21 hB (by omega)
  have b21hi : B 21 ≤ 9 := by omega
  have rc21 : 0 = (C 21 + carry C ((L + 1) - 22)) / 10 := by
    simpa only [ch21] using row_high C (L + 1) 21 hC (by omega)
  have c21hi : C 21 ≤ 9 := by omega
  have ec21 : C 21 = (B 21 + 1) % 10 +
      (B 21 + carry B ((L + 1) - 22)) % 10 := by
    simpa only [bl21] using row_ng B (L + 1) 21 hB (by omega) hB0
  have b21 : B 21 = 9 := by
    by_cases hn : B 21 = 9
    · exact hn
    · have hlt : B 21 ≤ 8 := by omega
      have hb := bbit 22
      have hm1 : (B 21 + 1) % 10 = B 21 + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (B 21 + carry B ((L + 1) - 22)) % 10 =
          B 21 + carry B ((L + 1) - 22) := Nat.mod_eq_of_lt (by omega)
      rw [hm1, hm2] at ec21
      omega
  have q21bound := hq.2.2.1 21 (by omega)
  have qh21bound := qbit 21
  have qh22bound := qbit 22
  have rq21 : carry q (L - 21) = (q 21 + carry q (L - 22)) / 10 :=
    row_high q L 21 hq (by omega)
  by_cases hzero : carry q (L - 21) = 0
  · rw [b21, hzero] at eb21
    rw [hzero] at rq21
    exact Or.inl (by omega)
  · have hone : carry q (L - 21) = 1 := by omega
    rw [b21, hone] at eb21
    rw [hone] at rq21
    exact Or.inr (by omega)


private theorem two_high_one_low_small_impossible
    (x v a b : Nat)
    (hx : x ≤ 13) (ha : a ≤ 1) (hb : b ≤ 1)
    (hu : 1 = (x + a) / 10)
    (ht : 1 = (v + b) / 10)
    (hv : v = (x + 1) % 10 + (x + a) % 10) : False := by
  have hxlo : 9 ≤ x := by omega
  by_cases hn : x = 9
  · have ha1 : a = 1 := by omega
    rw [hn, ha1] at hv
    omega
  · have hx10 : 10 ≤ x := by omega
    have hm1 : (x + 1) % 10 = x + 1 - 10 := by omega
    have hm2 : (x + a) % 10 = x + a - 10 := by omega
    rw [hm1, hm2] at hv
    omega

private theorem three_zero_one_low_impossible
    (x v w a b c : Nat)
    (hx : 2 ≤ x)
    (hu : 0 = (x + a) / 10)
    (ht : 0 = (v + b) / 10)
    (hr : 0 = (w + c) / 10)
    (hv : v = (x + 1) % 10 + (x + a) % 10)
    (hw : w = v % 10 + (v + b) % 10) : False := by
  have hxhi : x ≤ 9 := by omega
  by_cases hn : x = 9
  · have ha0 : a = 0 := by omega
    rw [hn, ha0] at hv
    have hv9 : v = 9 := hv
    have hb0 : b = 0 := by omega
    rw [hv9, hb0] at hw
    omega
  · have hx8 : x ≤ 8 := by omega
    have hm1 : (x + 1) % 10 = x + 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (x + a) % 10 = x + a := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at hv
    have hmv : v % 10 = v := Nat.mod_eq_of_lt (by omega)
    have hmvb : (v + b) % 10 = v + b := Nat.mod_eq_of_lt (by omega)
    rw [hmv, hmvb] at hw
    omega

private theorem incoming_middle_bounds
    (P U : Nat → Nat) (W : Nat)
    (hP : Admissible W P) (hW : 23 ≤ W)
    (hGrowP : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP20hi : P 20 ≤ 3)
    (hPl21 : carry P 21 = 0) :
    P 20 ≤ U 21 ∧ U 21 ≤ P 20 + 10 ∧
      (P 20 = 1 → 9 ≤ P 21 → 2 ≤ U 21) := by
  have ph21bound := row_bit P W (W - 21) hP (Nat.sub_le W 21)
  have ep21 : U 21 = P 21 % 10 + P 20 + carry P (W - 21) := by
    have he : nextColumns P W 21 = (P 21 + carry P 21) % 10 +
        (P 20 + carry P (W - 21)) % 10 :=
      row_grow P W 20 hP (by omega) hGrowP
    rw [hPU 21 (by omega), hPl21, Nat.add_zero] at he
    have hm : (P 20 + carry P (W - 21)) % 10 =
        P 20 + carry P (W - 21) := Nat.mod_eq_of_lt (by omega)
    rw [hm] at he
    simpa only [Nat.add_assoc] using he
  have hmod : P 21 % 10 ≤ 9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  refine ⟨by omega, by omega, ?_⟩
  intro hOne hNine
  have rp21 : carry P (W - 21) =
      (P 21 + carry P (W - 22)) / 10 := row_high P W 21 hP (by omega)
  by_cases hZero : carry P (W - 21) = 0
  · have hp9 : P 21 = 9 := by omega
    rw [hOne, hp9, hZero] at ep21
    omega
  · have hOneCut : carry P (W - 21) = 1 := by omega
    rw [hOne, hOneCut] at ep21
    omega


private theorem middle_row_support
    (x q19 v w q a b c : Nat)
    (hxlo : 11 ≤ x) (hxhi : x ≤ 13)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hv : v = x % 10 + (x + a) % 10)
    (hw : w = v % 10 + (v + b) % 10)
    (hq : q = (w + 1) % 10 + (w + c) % 10)
    (h19 : q19 = 16 + (w + c) / 10)
    (hF16 : q19 = 16 → q ≠ 10 ∧ q ≠ 14 ∧ q ≠ 15)
    (hF17 : q19 = 17 → q ≠ 0 ∧ q ≠ 4 ∧ q ≠ 5 ∧
      q ≠ 7 ∧ q ≠ 8 ∧ q ≠ 9)
    (hNotAB : ¬ (a = 1 ∧ b = 1))
    (hNotZero : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    TwentiethMiddleRows x q19 q a b c := by
  have hx : x = 11 ∨ x = 12 ∨ x = 13 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  unfold TwentiethMiddleRows
  rcases hx with hx | hx | hx <;>
    rcases hA with hA | hA <;>
    rcases hB with hB | hB <;>
    rcases hC with hC | hC <;>
    subst x a b c <;> omega


private theorem thirteen_six_scalar
    (x v w q a b c : Nat)
    (hx : 3 ≤ x) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : 0 = (x + a) / 10)
    (ht : 0 = (v + b) / 10)
    (hv : v = (x + 1) % 10 + (x + a) % 10)
    (hw : w = v % 10 + (v + b) % 10)
    (hq : q = (w + 1) % 10 + (w + c) % 10)
    (hCases : q = 3 ∨ q = 12) :
    x = 3 ∧ v = 7 ∧ w = 15 ∧ q = 12 ∧ a = 0 ∧ b = 1 ∧ c = 1 := by
  have hxhi : x ≤ 9 := by omega
  have hvhi : v ≤ 9 := by omega
  have hm1 : v % 10 = v := Nat.mod_eq_of_lt (by omega)
  have hm2 : (v + b) % 10 = v + b := Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2] at hw
  have hx8 : x ≤ 8 := by
    by_cases hn : x = 9
    · have ha0 : a = 0 := by omega
      rw [hn, ha0] at hv
      have hv9 : v = 9 := hv
      have hb0 : b = 0 := by omega
      have hw18 : w = 18 := by omega
      rw [hw18] at hq
      rcases hCases with h | h <;> omega
    · omega
  have hx1 : (x + 1) % 10 = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hxa : (x + a) % 10 = x + a := Nat.mod_eq_of_lt (by omega)
  rw [hx1, hxa] at hv
  have hwlo : 14 ≤ w := by omega
  have hwhi : w ≤ 18 := by omega
  have hq1 : (w + 1) % 10 = w + 1 - 10 := by omega
  have hq2 : (w + c) % 10 = w + c - 10 := by omega
  rw [hq1, hq2] at hq
  have hQ12 : q = 12 := by rcases hCases with h | h <;> omega
  exact ⟨by omega, by omega, by omega, hQ12, by omega, by omega, by omega⟩

private theorem thirteen_ten_lower
    (x v w a b c : Nat)
    (hx : x ≤ 13) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : 1 = (x + a) / 10)
    (hr : 1 = (w + c) / 10)
    (hv : v = (x + 1) % 10 + (x + a) % 10)
    (hw : w = v % 10 + (v + b) % 10) :
    11 ≤ x ∧ x ≤ 13 := by
  have hxlo : 9 ≤ x := by omega
  have hNot9 : x ≠ 9 := by
    intro h9
    have ha1 : a = 1 := by omega
    rw [h9, ha1] at hv
    have hv0 : v = 0 := hv
    rw [hv0] at hw
    omega
  have hNot10 : x ≠ 10 := by
    intro h10
    rw [h10] at hv
    have hvlo : 1 ≤ v := by omega
    have hvhi : v ≤ 2 := by omega
    have hm1 : v % 10 = v := Nat.mod_eq_of_lt (by omega)
    have hm2 : (v + b) % 10 = v + b := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at hw
    omega
  exact ⟨by omega, hx⟩


theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support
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
        11 ≤ columnSum d L 21 ∧ columnSum d L 21 ≤ 13)) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_fourteen_exclusion
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hOld, ?_⟩
  intro hUten hU14 hU15 hQ17seven hQ18seventeen
  have hBounds := hOld.2 hUten hU14 hU15 hQ17seven hQ18seventeen
  have hU20lo := hBounds.2.1
  have hU20hi := hBounds.2.2
  have hTwentieth := hOld.1.1
  have hL23 : 23 ≤ L :=
    (hTwentieth.2 hUten hU14 hU15 hQ17seven hQ18seventeen).1
  clear hOld hBounds
  have hCase := hTwentieth.1
  clear hTwentieth
  obtain ⟨_hL22, _hNot16, hRows⟩ :=
    (hCase.2 hUten hU14 hU15).1 hQ17seven
  have hSelected :
      columnSum d L 19 = 9 ∧ T (columnSum d L) L 19 = 9 ∧
      R (columnSum d L) L 19 = 18 ∧
      ((Q (columnSum d L) L 19 = 16 ∧
        carry (R (columnSum d L) L) (L - 20) = 0) ∨
       (Q (columnSum d L) L 19 = 17 ∧
        carry (R (columnSum d L) L) (L - 20) = 1)) ∧
      carry (columnSum d L) (L - 20) = 1 ∧
      carry (T (columnSum d L) L) (L - 20) = 0 := by
    rcases hRows with hRows | hRows
    · obtain ⟨_h18, hx, hv, hw, hqc, ha, hb⟩ := hRows
      exact ⟨hx, hv, hw, hqc, ha, hb⟩
    · exact False.elim ((by decide : (17 : Nat) ≠ 18)
        (hQ18seventeen.symm.trans hRows.1))
  obtain ⟨hU19, hT19, hR19, hQ19cases, _hUh20, hTh20⟩ := hSelected
  clear hRows
  have hEighteen := hCase.1
  clear hCase
  have hSev := hEighteen.1
  have hBase := hSev.1
  have hFifth := hBase.1.1
  have hTwo := hFifth.1.1.1.1.2 hUten
  have hThird := hFifth.1.1.1.2 hUten
  clear hBase hFifth
  obtain ⟨_hL20, _hQ14, _hQ15, hU16, _hT16, _hR16, _hQ16,
      _hUh17, _hTh17, _hRh17, _hQh17, hU17, _hT17, _hR17,
      _hQ17, _hUh18, _hTh18, _hQ17eq⟩ := hSev.2 hUten hU14 hU15
  clear hSev
  obtain ⟨_hL21, hU18, hT18, _hR18cases, _hQ18cases, _hUh19, _hLower19⟩ :=
    (hEighteen.2 hUten hU14 hU15).1 hQ17seven
  clear hEighteen
  obtain ⟨a, p, V, W, ha, hp, _hV15, hWV, hLW, hGrowA, hGrowP,
      hAP, hPU, _hA1, hA11, hAl12, hP12, hP0, hP1,
      hP13, hP14, hPl15, hPh15, _hLower15⟩ :=
    actual_grand_three_frame t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine hTwo hThird hUten hU14
  clear hTwo hThird
  have hPad : Admissible W (columnSum p W) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t - 1)) p W hp
  have hW22 : 22 ≤ W := by omega
  obtain ⟨hW19, hP15, hP16, _hOldNineBound⟩ :=
    incoming_nine_bound (columnSum p W) (columnSum d L) W
      hPad (by omega) hGrowP hPU hP0 hP1 hP14 hPl15 hPh15 hU15 hU16
  obtain ⟨_hP17cases, _hLower18, hIncomingOne⟩ :=
    incoming_eighteenth_lower (columnSum p W) (columnSum d L) W
      hPad hW19 hGrowP hPU hP1 hP15 hP16 hPl15 hU17
  obtain ⟨_hW20, hP17, hP18, hPh19, _hLower19'⟩ := hIncomingOne hU18
  have hPl16 : carry (columnSum p W) 16 = 1 := by
    rw [row_low (columnSum p W) 15, hP15, hPl15]
  have hPl17 : carry (columnSum p W) 17 = 0 := by
    rw [row_low (columnSum p W) 16, hP16, hPl16]
  have hPl18 : carry (columnSum p W) 18 = 1 := by
    rw [row_low (columnSum p W) 17, hP17, hPl17]
  have hPl19 : carry (columnSum p W) 19 = 1 := by
    rw [row_low (columnSum p W) 18, hP18, hPl18]
  have rp19 : 0 = (columnSum p W 19 + carry (columnSum p W) (W - 20)) / 10 := by
    simpa only [hPh19] using row_high (columnSum p W) W 19 hPad (by omega)
  have ep19 : columnSum d L 19 = (columnSum p W 19 + 1) % 10 + 9 := by
    have h : nextColumns (columnSum p W) W 19 =
        (columnSum p W 19 + carry (columnSum p W) 19) % 10 +
        (columnSum p W 18 + carry (columnSum p W) (W - 19)) % 10 :=
      row_grow (columnSum p W) W 18 hPad (by omega) hGrowP
    rw [hPU 19 (by omega), hPl19, hP18, hPh19] at h
    exact h
  have hP19 : columnSum p W 19 = 9 := by
    rw [hU19] at ep19
    omega
  have hPh20 : carry (columnSum p W) (W - 20) = 0 := by
    rw [hP19] at rp19
    omega
  have hPl20 : carry (columnSum p W) 20 = 1 := by
    rw [row_low (columnSum p W) 19, hP19, hPl19]
  have rp20 : 0 = (columnSum p W 20 + carry (columnSum p W) (W - 21)) / 10 := by
    simpa only [hPh20] using row_high (columnSum p W) W 20 hPad (by omega)
  have ep20 : columnSum d L 20 = (columnSum p W 20 + 1) % 10 + 9 := by
    have h : nextColumns (columnSum p W) W 20 =
        (columnSum p W 20 + carry (columnSum p W) 20) % 10 +
        (columnSum p W 19 + carry (columnSum p W) (W - 20)) % 10 :=
      row_grow (columnSum p W) W 19 hPad (by omega) hGrowP
    rw [hPU 20 (by omega), hPl20, hP19, hPh20] at h
    exact h
  have hP20bound : columnSum p W 20 ≤ 8 := by omega
  have hmP20 : (columnSum p W 20 + 1) % 10 = columnSum p W 20 + 1 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmP20] at ep20
  have hP20eq : columnSum d L 20 = columnSum p W 20 + 10 := by omega
  have hP20lo : 1 ≤ columnSum p W 20 := by omega
  have hP20hi : columnSum p W 20 ≤ 3 := by omega
  have hPl21 : carry (columnSum p W) 21 = 0 := by
    rw [row_low (columnSum p W) 20, hPl20]
    omega
  have hW23 : 23 ≤ W := by
    by_cases hw : 23 ≤ W
    · exact hw
    · have hw22 : W = 22 := by omega
      have hs : columnSum p W 1 = columnSum p W 20 := by
        simpa only [hw22] using hPad.2.2.2.1 1 (by omega)
      omega
  have hV22 : 22 ≤ V := by omega
  have hIncoming :=
    incoming_middle_bounds (columnSum p W) (columnSum d L) W
      hPad hW23 hGrowP hPU hP20hi hPl21
  have hU21lower : 2 ≤ columnSum d L 21 := by
    by_cases hOne : columnSum p W 20 = 1
    · have hAad : Admissible V (columnSum a V) :=
        NormalizationBridge.canonical_admissible (orbit 196 (t - 2)) a V ha
      obtain ⟨_hA20, _hAl21, _hAh21, hP21lo⟩ :=
        grand_twentieth_one_lower (columnSum a V) (columnSum p W) V
          hAad hV22 hGrowA hAP hA11 hAl12
          hP12 hP13 hP14 hP15 hP16 hP17 hP18 hP19 hOne
      exact hIncoming.2.2 hOne hP21lo
    · have hp2 : 2 ≤ columnSum p W 20 := by omega
      exact Nat.le_trans hp2 hIncoming.1
  have hU21upper : columnSum d L 21 ≤ 13 := by
    have hu := hIncoming.2.1
    omega
  have hU21upper11 : columnSum d L 20 = 11 → columnSum d L 21 ≤ 11 := by
    intro h11
    have hu := hIncoming.2.1
    omega
  have hU21upper12 : columnSum d L 20 = 12 → columnSum d L 21 ≤ 12 := by
    intro h12
    have hu := hIncoming.2.1
    omega
  have hU21lower13 : columnSum d L 20 = 13 → 3 ≤ columnSum d L 21 := by
    intro h13
    have hu := hIncoming.1
    omega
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
  have ul18bound := row_bit (columnSum d L) L 18 hUad (by omega)
  have hUl19 : carry (columnSum d L) 19 = 0 := by
    rw [row_low (columnSum d L) 18, hU18]
    omega
  have hUl20 : carry (columnSum d L) 20 = 0 := by
    rw [row_low (columnSum d L) 19, hU19, hUl19]
  have tl18bound := row_bit (T (columnSum d L) L) L 18 hTad (by omega)
  have hTl19 : carry (T (columnSum d L) L) 19 = 0 := by
    rw [row_low (T (columnSum d L) L) 18, hT18]
    omega
  have hTl20 : carry (T (columnSum d L) L) 20 = 0 := by
    rw [row_low (T (columnSum d L) L) 19, hT19, hTl19]
  have rl19bound := row_bit (R (columnSum d L) L) L 19 hRad (by omega)
  have hRl20 : carry (R (columnSum d L) L) 20 = 1 := by
    rw [row_low (R (columnSum d L) L) 19, hR19]
    omega
  have ub : ∀ i, carry (columnSum d L) (L - i) ≤ 1 := by
    intro i
    exact row_bit (columnSum d L) L (L - i) hUad (Nat.sub_le L i)
  have tb : ∀ i, carry (T (columnSum d L) L) (L - i) ≤ 1 := by
    intro i
    exact row_bit (T (columnSum d L) L) L (L - i) hTad (Nat.sub_le L i)
  have rb : ∀ i, carry (R (columnSum d L) L) (L - i) ≤ 1 := by
    intro i
    exact row_bit (R (columnSum d L) L) L (L - i) hRad (Nat.sub_le L i)
  have et20 : T (columnSum d L) L 20 =
      columnSum d L 20 % 10 +
      (columnSum d L 20 + carry (columnSum d L) (L - 21)) % 10 := by
    simpa only [T, hUl20, Nat.add_zero] using
      row_ng (columnSum d L) L 20 hUad (by omega) hcU
  have er20 : R (columnSum d L) L 20 =
      T (columnSum d L) L 20 % 10 +
      (T (columnSum d L) L 20 + carry (T (columnSum d L) L) (L - 21)) % 10 := by
    simpa only [R, hTl20, Nat.add_zero] using
      row_ng (T (columnSum d L) L) L 20 hTad (by omega) hcT
  have eq20 : Q (columnSum d L) L 20 =
      (R (columnSum d L) L 20 + 1) % 10 +
      (R (columnSum d L) L 20 + carry (R (columnSum d L) L) (L - 21)) % 10 := by
    simpa only [Q, hRl20] using
      row_ng (R (columnSum d L) L) L 20 hRad (by omega) hcR
  have rr20 : carry (R (columnSum d L) L) (L - 20) =
      (R (columnSum d L) L 20 + carry (R (columnSum d L) L) (L - 21)) / 10 :=
    row_high (R (columnSum d L) L) L 20 hRad (by omega)
  have hQ19formula : Q (columnSum d L) L 19 =
      16 + (R (columnSum d L) L 20 + carry (R (columnSum d L) L) (L - 21)) / 10 := by
    rcases hQ19cases with h16 | h17 <;> omega
  have hQ19plain : Q (columnSum d L) L 19 = 16 ∨ Q (columnSum d L) L 19 = 17 := by
    rcases hQ19cases with h16 | h17
    · exact Or.inl h16.1
    · exact Or.inr h17.1
  obtain ⟨hB, hsmall⟩ :=
    actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  obtain ⟨_hC, _hQl20, _hB18, _hB19, _hBl19, _hBl20,
      _hCl19, _hCl20, _hC19, hF16, hF17⟩ :=
    future_middle_data (Q (columnSum d L) L) L
      hQad hB (by omega) hg h0 h1 hsmall
      hQ17seven hQ18seventeen hQ19plain
  have hUl21 : carry (columnSum d L) 21 = 1 := by
    rw [row_low (columnSum d L) 20, hUl20]
    omega
  have hT20hi : T (columnSum d L) L 20 ≤ 7 := by
    have ha := ub 21
    omega
  have hTl21 : carry (T (columnSum d L) L) 21 = 0 := by
    rw [row_low (T (columnSum d L) L) 20, hTl20]
    omega
  have ru21 : carry (columnSum d L) (L - 21) =
      (columnSum d L 21 + carry (columnSum d L) (L - 22)) / 10 :=
    row_high (columnSum d L) L 21 hUad (by omega)
  have rt21 : carry (T (columnSum d L) L) (L - 21) =
      (T (columnSum d L) L 21 + carry (T (columnSum d L) L) (L - 22)) / 10 :=
    row_high (T (columnSum d L) L) L 21 hTad (by omega)
  have rr21 : carry (R (columnSum d L) L) (L - 21) =
      (R (columnSum d L) L 21 + carry (R (columnSum d L) L) (L - 22)) / 10 :=
    row_high (R (columnSum d L) L) L 21 hRad (by omega)
  have et21 : T (columnSum d L) L 21 =
      (columnSum d L 21 + 1) % 10 +
      (columnSum d L 21 + carry (columnSum d L) (L - 22)) % 10 := by
    simpa only [T, hUl21] using
      row_ng (columnSum d L) L 21 hUad (by omega) hcU
  have er21 : R (columnSum d L) L 21 =
      T (columnSum d L) L 21 % 10 +
      (T (columnSum d L) L 21 + carry (T (columnSum d L) L) (L - 22)) % 10 := by
    simpa only [R, hTl21, Nat.add_zero] using
      row_ng (T (columnSum d L) L) L 21 hTad (by omega) hcT
  have hNotAB : ¬ (carry (columnSum d L) (L - 21) = 1 ∧
      carry (T (columnSum d L) L) (L - 21) = 1) := by
    intro hBoth
    have hu : 1 = (columnSum d L 21 + carry (columnSum d L) (L - 22)) / 10 := by
      simpa only [hBoth.1] using ru21
    have ht : 1 = (T (columnSum d L) L 21 +
        carry (T (columnSum d L) L) (L - 22)) / 10 := by
      simpa only [hBoth.2] using rt21
    exact two_high_one_low_small_impossible
      (columnSum d L 21) (T (columnSum d L) L 21)
      (carry (columnSum d L) (L - 22)) (carry (T (columnSum d L) L) (L - 22))
      hU21upper (ub 22) (tb 22) hu ht et21
  have hNotZero : ¬ (carry (columnSum d L) (L - 21) = 0 ∧
        carry (T (columnSum d L) L) (L - 21) = 0 ∧
        carry (R (columnSum d L) L) (L - 21) = 0) := by
    intro hZero
    have hu : 0 = (columnSum d L 21 + carry (columnSum d L) (L - 22)) / 10 := by
      simpa only [hZero.1] using ru21
    have ht : 0 = (T (columnSum d L) L 21 +
        carry (T (columnSum d L) L) (L - 22)) / 10 := by
      simpa only [hZero.2.1] using rt21
    have hr : 0 = (R (columnSum d L) L 21 +
        carry (R (columnSum d L) L) (L - 22)) / 10 := by
      simpa only [hZero.2.2] using rr21
    exact three_zero_one_low_impossible
      (columnSum d L 21) (T (columnSum d L) L 21) (R (columnSum d L) L 21)
      (carry (columnSum d L) (L - 22)) (carry (T (columnSum d L) L) (L - 22))
      (carry (R (columnSum d L) L) (L - 22))
      hU21lower hu ht hr et21 er21
  have hMiddle : TwentiethMiddleRows
      (columnSum d L 20) (Q (columnSum d L) L 19) (Q (columnSum d L) L 20)
      (carry (columnSum d L) (L - 21))
      (carry (T (columnSum d L) L) (L - 21))
      (carry (R (columnSum d L) L) (L - 21)) :=
    middle_row_support
      (columnSum d L 20) (Q (columnSum d L) L 19)
      (T (columnSum d L) L 20) (R (columnSum d L) L 20) (Q (columnSum d L) L 20)
      (carry (columnSum d L) (L - 21))
      (carry (T (columnSum d L) L) (L - 21))
      (carry (R (columnSum d L) L) (L - 21))
      hU20lo hU20hi (ub 21) (tb 21) (rb 21)
      et20 er20 eq20 hQ19formula hF16 hF17 hNotAB hNotZero
  refine ⟨hMiddle, ?_, ?_, ?_, ?_⟩
  · intro h11
    exact ⟨hU21lower, hU21upper11 h11⟩
  · intro h12
    exact ⟨hU21lower, hU21upper12 h12⟩
  · intro h13 hSix
    have hCuts : Q (columnSum d L) L 19 = 17 ∧
        carry (columnSum d L) (L - 21) = 0 ∧
        carry (T (columnSum d L) L) (L - 21) = 0 ∧
        carry (R (columnSum d L) L) (L - 21) = 1 := by
      unfold TwentiethMiddleRows at hMiddle
      omega
    obtain ⟨hQ19, hUh21, hTh21, _hRh21⟩ := hCuts
    have hT20 : T (columnSum d L) L 20 = 6 := by
      rw [h13, hUh21] at et20
      omega
    have hR20 : R (columnSum d L) L 20 = 12 := by
      rw [hT20, hTh21] at er20
      omega
    have hRl21 : carry (R (columnSum d L) L) 21 = 1 := by
      rw [row_low (R (columnSum d L) L) 20, hR20, hRl20]
    have eq21 : Q (columnSum d L) L 21 =
        (R (columnSum d L) L 21 + 1) % 10 +
        (R (columnSum d L) L 21 + carry (R (columnSum d L) L) (L - 22)) % 10 := by
      simpa only [Q, hRl21] using
        row_ng (R (columnSum d L) L) L 21 hRad (by omega) hcR
    have hNext := future_six_next (Q (columnSum d L) L) L
      hQad hB (by omega) hg h0 h1 hsmall
      hQ17seven hQ18seventeen hQ19 hSix
    have hu : 0 = (columnSum d L 21 + carry (columnSum d L) (L - 22)) / 10 := by
      simpa only [hUh21] using ru21
    have ht : 0 = (T (columnSum d L) L 21 +
        carry (T (columnSum d L) L) (L - 22)) / 10 := by
      simpa only [hTh21] using rt21
    exact thirteen_six_scalar
      (columnSum d L 21) (T (columnSum d L) L 21)
      (R (columnSum d L) L 21) (Q (columnSum d L) L 21)
      (carry (columnSum d L) (L - 22))
      (carry (T (columnSum d L) L) (L - 22))
      (carry (R (columnSum d L) L) (L - 22))
      (hU21lower13 h13) (tb 22) (rb 22) hu ht et21 er21 eq21 hNext
  · intro h13 hTen
    have hCuts : carry (columnSum d L) (L - 21) = 1 ∧
        carry (R (columnSum d L) L) (L - 21) = 1 := by
      unfold TwentiethMiddleRows at hMiddle
      omega
    have hu : 1 = (columnSum d L 21 + carry (columnSum d L) (L - 22)) / 10 := by
      simpa only [hCuts.1] using ru21
    have hr : 1 = (R (columnSum d L) L 21 +
        carry (R (columnSum d L) L) (L - 22)) / 10 := by
      simpa only [hCuts.2] using rr21
    exact thirteen_ten_lower
      (columnSum d L 21) (T (columnSum d L) L 21) (R (columnSum d L) L 21)
      (carry (columnSum d L) (L - 22))
      (carry (T (columnSum d L) L) (L - 22))
      (carry (R (columnSum d L) L) (L - 22))
      hU21upper (ub 22) (tb 22) (rb 22) hu hr et21 er21

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support
end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport
