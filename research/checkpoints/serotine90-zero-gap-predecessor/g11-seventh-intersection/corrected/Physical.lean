import P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatScalar
import P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors

/-! SOURCE_ONLY_UNCOMPILED.
Intersect the SAME U/V/R column6 balances with the retained ancestor
ranges and terminal output alternatives. Existing ordinary carry
helpers are reused by their exact private declaration names. -/
namespace P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatPhysical

open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000ElevenElevenSixthPorts
open P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatScalar

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

local macro "PriorSeventhLowU" : term =>
  pure (Lean.mkIdent (Lean.Name.mkNum (`_private ++
    `P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors) 0 ++
    `P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors.low_five_six_zero))
local macro "PriorSeventhLowV" : term =>
  pure (Lean.mkIdent (Lean.Name.mkNum (`_private ++
    `P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors) 0 ++
    `P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhAncestors.low_eleven_thirteen_one))

def ElevenElevenSeventhFlatResult (u : Nat → Nat) (L g5 g6 : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  ElevenElevenSixthCases u L g5 ∧
  carry u 6 = 0 ∧ carry v 6 = 1 ∧ carry r 6 = 0 ∧
  ((g5 = 7 ∧ SevenSeventhFlatRows (u 6) (v 6) (r 6) g6
      (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))) ∨
   (g5 = 16 ∧ SixteenSeventhFlatRows (u 6) (v 6) (r 6) g6
      (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7)) ∧ g6 ≠ 18))

private theorem low_three_seven_zero (a x : Nat)
    (ha : a = 3 ∨ a = 7) (hx : x ≤ 1) : (a + x) / 10 = 0 := by
  rcases ha with rfl | rfl <;> omega

private theorem seven_input_bounds (a : Nat)
    (ha : a = 5 ∨ a = 6 ∨ a = 7) : 5 ≤ a ∧ a ≤ 9 := by
  rcases ha with rfl | rfl | rfl <;> decide

private theorem sixteen_input_bounds (a : Nat)
    (ha : a = 7 ∨ a = 8 ∨ a = 9) : 5 ≤ a ∧ a ≤ 9 := by
  rcases ha with rfl | rfl | rfl <;> decide

private theorem first_linear (a b x : Nat)
    (ha : a ≤ 9) (hBack : 0 = (a + x) / 10)
    (hEmit : b = a % 10 + (a + x) % 10) :
    b = 2 * a + x := by omega

private theorem first_lower (a b x : Nat)
    (ha : 5 ≤ a) (h : b = 2 * a + x) : 10 ≤ b := by omega

private theorem middle_linear (b c y : Nat)
    (hbLo : 10 ≤ b) (hbHi : b ≤ 18) (hy : y ≤ 1)
    (hEmit : c = (b + 1) % 10 + (b + y) % 10) :
    c + 20 = 2 * b + 1 + y := by omega

private theorem last_zero_linear (c d z : Nat)
    (hBack : 0 = (c + z) / 10)
    (hEmit : d = c % 10 + (c + z) % 10) :
    d = 2 * c + z := by omega

private theorem sixteen_allowed_not_nine (d : Nat)
    (hd : d = 2 ∨ d = 7 ∨ d = 8 ∨ d = 11 ∨
      d = 16 ∨ d = 17 ∨ d = 18) : d ≠ 9 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem last_one_linear (c d z : Nat)
    (hz : z ≤ 1) (hBack : 1 = (c + z) / 10)
    (hEmit : d = c % 10 + (c + z) % 10) (hNotNine : d ≠ 9) :
    d + 20 = 2 * c + z := by
  by_cases hNine : c = 9
  · have hZ : z = 1 := by omega
    have hD : d = 9 := by
      simpa only [hNine, hZ, Nat.reduceAdd, Nat.reduceMod] using hEmit
    exact (hNotNine hD).elim
  · have hC : 10 ≤ c := by omega
    omega

theorem physical_eleven_eleven_seventh_flat_intersection
    (u : Nat → Nat) (L g5 g6 : Nat)
    (hu : Admissible L u) (hL : 7 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hSixth : ElevenElevenSixthCases u L g5)
    (hU6 : (g5 = 7 → u 6 = 5 ∨ u 6 = 6 ∨ u 6 = 7) ∧
      (g5 = 16 → u 6 = 7 ∨ u 6 = 8 ∨ u 6 = 9))
    (hG6 : (g5 = 7 → g6 = 2 ∨ g6 = 7 ∨ g6 = 8 ∨ g6 = 9 ∨
        g6 = 11 ∨ g6 = 16 ∨ g6 = 17 ∨ g6 = 18) ∧
      (g5 = 16 → g6 = 2 ∨ g6 = 7 ∨ g6 = 8 ∨ g6 = 11 ∨
        g6 = 16 ∨ g6 = 17 ∨ g6 = 18))
    (hMapG6 : nextColumns (nextColumns (nextColumns u L) L) L 6 = g6)
    (hNotTwo : g5 = 7 → g6 ≠ 2) :
    ElevenElevenSeventhFlatResult u L g5 g6 := by
  have hSaved := hSixth
  let v := nextColumns u L
  let r := nextColumns v L
  have hcV0 : carry v L = 0 := hcV
  have hcR0 : carry r L = 0 := hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV0, if_true] using admissible_next v L hv
  have h5L : 5 ≤ L := Nat.le_trans (by decide : 5 ≤ 7) hL
  have h6L : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 7) hL
  have hU5 : u 5 = 5 ∨ u 5 = 6 := by
    rcases hSixth with h | h
    · exact Or.inl h.2.1
    · exact Or.inr h.2.1
  have hV5 : v 5 = 11 ∨ v 5 = 13 := by
    rcases hSixth with h | h
    · exact Or.inl h.2.2.1
    · exact Or.inr h.2.2.1
  have hR5 : r 5 = 3 ∨ r 5 = 7 := by
    rcases hSixth with h | h
    · exact Or.inl h.2.2.2.1
    · exact Or.inr h.2.2.2.1
  have hULow6 : carry u 6 = 0 := by
    change (u 5 + carry u 5) / 10 = 0
    exact PriorSeventhLowU _ _ hU5 (carry_bounded u L hu.2.2.1 5 h5L)
  have hVLow6 : carry v 6 = 1 := by
    change (v 5 + carry v 5) / 10 = 1
    exact PriorSeventhLowV _ _ hV5 (carry_bounded v L hv.2.2.1 5 h5L)
  have hRLow6 : carry r 6 = 0 := by
    change (r 5 + carry r 5) / 10 = 0
    exact low_three_seven_zero _ _ hR5 (carry_bounded r L hr.2.2.1 5 h5L)
  have hUBack6 : carry u (L - 6) = (u 6 + carry u (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition u L 6 h6L hu.2.2.2.1).2
  have hRBack6 : carry r (L - 6) = (r 6 + carry r (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd] using
      (folded_carry_transition r L 6 h6L hr.2.2.2.1).2
  have hUV6 : v 6 = u 6 % 10 + (u 6 + carry u (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hULow6, Nat.add_zero] using
      folded_emission_no_overflow u L 6 h6L hu.2.2.2.1 hcU
  have hVR6 : r 6 = (v 6 + 1) % 10 + (v 6 + carry v (L - 7)) % 10 := by
    simpa only [Nat.sub_sub, Nat.reduceAdd, hVLow6] using
      folded_emission_no_overflow v L 6 h6L hv.2.2.2.1 hcV0
  have hRawMap : nextColumns r L 6 = g6 := hMapG6
  have hRG6 : g6 = r 6 % 10 + (r 6 + carry r (L - 7)) % 10 := by
    have h := folded_emission_no_overflow r L 6 h6L hr.2.2.2.1 hcR0
    simpa only [Nat.sub_sub, Nat.reduceAdd, hRLow6, Nat.add_zero] using
      hRawMap.symm.trans h
  have hX := carry_bounded u L hu.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hY := carry_bounded v L hv.2.2.1 (L - 7) (Nat.sub_le L 7)
  have hZ := carry_bounded r L hr.2.2.1 (L - 7) (Nat.sub_le L 7)
  rcases hSixth with hSeven | hSixteen
  · obtain ⟨hSeven, _hU5, _hV5, _hR5, hUB6, _hVB6, hRB6Raw⟩ := hSeven
    have hRB6 : carry r (L - 6) = 0 := hRB6Raw
    have hA := hU6.1 hSeven
    have hABounds := seven_input_bounds (u 6) hA
    have hA0 : 0 = (u 6 + carry u (L - 7)) / 10 := by
      simpa only [hUB6] using hUBack6
    have hC0 : 0 = (r 6 + carry r (L - 7)) / 10 := by
      simpa only [hRB6] using hRBack6
    have hAB : v 6 = 2 * u 6 + carry u (L - 7) :=
      first_linear _ _ _ hABounds.2 hA0 hUV6
    have hBC : r 6 + 20 = 2 * v 6 + 1 + carry v (L - 7) :=
      middle_linear _ _ _
        (first_lower _ _ _ hABounds.1 hAB) (hv.2.2.1 6 h6L) hY hVR6
    have hCD : g6 = 2 * r 6 + carry r (L - 7) :=
      last_zero_linear _ _ _ hC0 hRG6
    have hMatch := seven_seventh_flat_intersection
      (u 6) (v 6) (r 6) g6
      (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))
      hX hY hZ hA (hG6.1 hSeven) hAB hBC hCD (hNotTwo hSeven)
    exact ⟨hSaved, hULow6, hVLow6, hRLow6, Or.inl ⟨hSeven, hMatch⟩⟩
  · obtain ⟨hSixteen, _hU5, _hV5, _hR5, hUB6, _hVB6, hRB6Raw⟩ := hSixteen
    have hRB6 : carry r (L - 6) = 1 := hRB6Raw
    have hA := hU6.2 hSixteen
    have hD := hG6.2 hSixteen
    have hABounds := sixteen_input_bounds (u 6) hA
    have hA0 : 0 = (u 6 + carry u (L - 7)) / 10 := by
      simpa only [hUB6] using hUBack6
    have hC1 : 1 = (r 6 + carry r (L - 7)) / 10 := by
      simpa only [hRB6] using hRBack6
    have hAB : v 6 = 2 * u 6 + carry u (L - 7) :=
      first_linear _ _ _ hABounds.2 hA0 hUV6
    have hBC : r 6 + 20 = 2 * v 6 + 1 + carry v (L - 7) :=
      middle_linear _ _ _
        (first_lower _ _ _ hABounds.1 hAB) (hv.2.2.1 6 h6L) hY hVR6
    have hCD : g6 + 20 = 2 * r 6 + carry r (L - 7) :=
      last_one_linear _ _ _ hZ hC1 hRG6 (sixteen_allowed_not_nine g6 hD)
    have hMatch := sixteen_seventh_flat_intersection
      (u 6) (v 6) (r 6) g6
      (carry u (L - 7)) (carry v (L - 7)) (carry r (L - 7))
      hX hY hZ (hv.2.2.1 6 h6L) hA hD hAB hBC hCD
    exact ⟨hSaved, hULow6, hVLow6, hRLow6, Or.inr ⟨hSixteen, hMatch⟩⟩

#print axioms physical_eleven_eleven_seventh_flat_intersection
end P196.Direct196Nongrowth.Earlier000ElevenElevenSeventhFlatPhysical
