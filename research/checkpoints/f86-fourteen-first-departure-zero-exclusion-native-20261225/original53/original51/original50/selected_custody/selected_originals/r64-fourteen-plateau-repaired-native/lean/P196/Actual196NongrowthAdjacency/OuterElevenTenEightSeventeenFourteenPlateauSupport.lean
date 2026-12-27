import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport

/-!
SOURCE_ONLY_UNCOMPILED.
A SAME-history two-column strengthening conditional on U10 = 14.
The entire Twelve conclusion is retained. No tuple deletion is asserted.
The two actual growing predecessors and the actual U/T/R/Q rows are shared
throughout. No finite model or native proof is evaluated by this source packet.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- Both columns and all cuts refer to the same actual U/T/R/Q history. -/
def FourteenTwoColumnPlateau (U : Nat → Nat) (L : Nat) : Prop :=
  U 11 = 9 ∧ U 12 = 9 ∧
  T U L 11 = 9 ∧ T U L 12 = 9 ∧
  R U L 11 = 9 ∧ R U L 12 = 9 ∧
  carry U (L - 12) = 0 ∧ carry U (L - 13) = 0 ∧
  carry (T U L) (L - 12) = 0 ∧ carry (T U L) (L - 13) = 0 ∧
  ((Q U L 9 = 1 ∧ Q U L 11 = 9 ∧ Q U L 12 = 9 ∧
      carry (R U L) (L - 12) = 0 ∧ carry (R U L) (L - 13) = 0) ∨
   (Q U L 9 = 2 ∧ Q U L 11 = 0 ∧ Q U L 12 = 0 ∧
      carry (R U L) (L - 12) = 1 ∧ carry (R U L) (L - 13) = 1))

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

private theorem small_carry (x b : Nat) (hx : x ≤ 8) (hb : b ≤ 1) :
    (x + b) / 10 = 0 := by
  omega

private theorem large_carry (x b : Nat) (hx : 10 ≤ x) (hX : x ≤ 18)
    (hb : b ≤ 1) : (x + b) / 10 = 1 := by
  omega

private theorem first_six_bounds (a y : Nat) (ha : a ≤ 1)
    (hy : y = (3 + a) % 10 + (3 + 0) % 10) :
    6 ≤ y ∧ y ≤ 7 := by
  omega

private theorem second_six_bounds (x a y : Nat)
    (hx : 6 ≤ x) (hX : x ≤ 7) (ha : a ≤ 1)
    (hy : y = (x + a) % 10 + (x + 1) % 10) :
    13 ≤ y ∧ y ≤ 16 := by
  omega

private theorem nine_emission (b r : Nat) (hb : b ≤ 1)
    (hr : r = (15 + 0) % 10 + (15 + b) % 10) :
    r = 10 + b := by
  omega

private theorem nine_join_one_two (b c r q : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (hr : r = 10 + b)
    (hq : q = (r + 1) % 10 + (r + c) % 10) (hq12 : q = 1 ∨ q = 2) :
    r = 10 := by
  have hform : q = 1 + 2 * b + c := by
    rw [hr] at hq
    omega
  rcases hq12 with hq1 | hq2 <;> omega

private theorem prefix_links
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hL : 12 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (h6 : U 6 = 3) (h7 : U 7 = 4) (h8 : U 8 = 9) (h9 : U 9 = 17)
    (hcut : carry U (L - 10) = 1) (hq12 : Q U L 9 = 1 ∨ Q U L 9 = 2) :
    T U L 9 = 15 ∧ R U L 9 = 10 ∧
    carry U 10 = 1 ∧ carry (T U L) 10 = 1 ∧ carry (R U L) 10 = 1 := by
  have hi6 : 6 < L := Nat.lt_of_lt_of_le (by decide : 6 < 12) hL
  have hi7 : 7 < L := Nat.lt_of_lt_of_le (by decide : 7 < 12) hL
  have hi8 : 8 < L := Nat.lt_of_lt_of_le (by decide : 8 < 12) hL
  have hi9 : 9 < L := Nat.lt_of_lt_of_le (by decide : 9 < 12) hL
  have hu6 : carry U 6 ≤ 1 :=
    carry_bounded U L hU.2.2.1 6 (Nat.le_of_lt hi6)
  have ht6 : carry (T U L) 6 ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 6 (Nat.le_of_lt hi6)
  have hr6 : carry (R U L) 6 ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 6 (Nat.le_of_lt hi6)
  have hb : carry (T U L) (L - 10) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hc : carry (R U L) (L - 10) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hUHigh9 : carry U (L - 9) = 1 := by
    have h := (folded_carry_transition U L 9 hi9 hU.2.2.2.1).2
    rw [h9] at h
    simpa only [Nat.sub_sub, hcut] using h
  have hUHigh8 : carry U (L - 8) = 1 := by
    have h := (folded_carry_transition U L 8 hi8 hU.2.2.2.1).2
    rw [h8] at h
    simpa only [Nat.sub_sub, hUHigh9] using h
  have hUHigh7 : carry U (L - 7) = 0 := by
    have h := (folded_carry_transition U L 7 hi7 hU.2.2.2.1).2
    rw [h7] at h
    simpa only [Nat.sub_sub, hUHigh8] using h
  have hULow7 : carry U 7 = 0 := by
    change (U 6 + carry U 6) / 10 = 0
    rw [h6]
    exact small_carry 3 _ (by decide) hu6
  have hULow8 : carry U 8 = 0 := by
    change (U 7 + carry U 7) / 10 = 0
    rw [h7, hULow7]
  have hULow9 : carry U 9 = 0 := by
    change (U 8 + carry U 8) / 10 = 0
    rw [h8, hULow8]
  have hULow10 : carry U 10 = 1 := by
    change (U 9 + carry U 9) / 10 = 1
    rw [h9, hULow9]
  have hT6 : 6 ≤ T U L 6 ∧ T U L 6 ≤ 7 := by
    have he : T U L 6 = (U 6 + carry U 6) % 10 +
        (U 6 + carry U (L - 7)) % 10 := by
      simpa only [T, Nat.sub_sub] using
        folded_emission_no_overflow U L 6 hi6 hU.2.2.2.1 hcU
    rw [h6, hUHigh7] at he
    exact first_six_bounds _ _ hu6 he
  have hT7 : T U L 7 = 9 := by
    have he : T U L 7 = (U 7 + carry U 7) % 10 +
        (U 7 + carry U (L - 8)) % 10 := by
      simpa only [T, Nat.sub_sub] using
        folded_emission_no_overflow U L 7 hi7 hU.2.2.2.1 hcU
    rw [h7, hULow7, hUHigh8] at he
    exact he
  have hT8 : T U L 8 = 9 := by
    have he : T U L 8 = (U 8 + carry U 8) % 10 +
        (U 8 + carry U (L - 9)) % 10 := by
      simpa only [T, Nat.sub_sub] using
        folded_emission_no_overflow U L 8 hi8 hU.2.2.2.1 hcU
    rw [h8, hULow8, hUHigh9] at he
    exact he
  have hT9 : T U L 9 = 15 := by
    have he : T U L 9 = (U 9 + carry U 9) % 10 +
        (U 9 + carry U (L - 10)) % 10 := by
      simpa only [T, Nat.sub_sub] using
        folded_emission_no_overflow U L 9 hi9 hU.2.2.2.1 hcU
    rw [h9, hULow9, hcut] at he
    exact he
  have hTLow7 : carry (T U L) 7 = 0 := by
    change (T U L 6 + carry (T U L) 6) / 10 = 0
    exact small_carry _ _ (Nat.le_trans hT6.2 (by decide)) ht6
  have hTLow8 : carry (T U L) 8 = 0 := by
    change (T U L 7 + carry (T U L) 7) / 10 = 0
    rw [hT7, hTLow7]
  have hTLow9 : carry (T U L) 9 = 0 := by
    change (T U L 8 + carry (T U L) 8) / 10 = 0
    rw [hT8, hTLow8]
  have hTLow10 : carry (T U L) 10 = 1 := by
    change (T U L 9 + carry (T U L) 9) / 10 = 1
    rw [hT9, hTLow9]
  have hTHigh9 : carry (T U L) (L - 9) = 1 := by
    have he : carry (T U L) (L - 9) =
        (T U L 9 + carry (T U L) (L - 10)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition (T U L) L 9 hi9 hT.2.2.2.1).2
    rw [hT9] at he
    exact he.trans (large_carry 15 _ (by decide) (by decide) hb)
  have hTHigh8 : carry (T U L) (L - 8) = 1 := by
    have he := (folded_carry_transition (T U L) L 8 hi8 hT.2.2.2.1).2
    rw [hT8] at he
    simpa only [Nat.sub_sub, hTHigh9] using he
  have hTHigh7 : carry (T U L) (L - 7) = 1 := by
    have he := (folded_carry_transition (T U L) L 7 hi7 hT.2.2.2.1).2
    rw [hT7] at he
    simpa only [Nat.sub_sub, hTHigh8] using he
  have hR6 : 13 ≤ R U L 6 ∧ R U L 6 ≤ 16 := by
    have he : R U L 6 = (T U L 6 + carry (T U L) 6) % 10 +
        (T U L 6 + carry (T U L) (L - 7)) % 10 := by
      simpa only [R, Nat.sub_sub] using
        folded_emission_no_overflow (T U L) L 6 hi6 hT.2.2.2.1 hcT
    rw [hTHigh7] at he
    exact second_six_bounds _ _ _ hT6.1 hT6.2 ht6 he
  have hR7 : R U L 7 = 9 := by
    have he : R U L 7 = (T U L 7 + carry (T U L) 7) % 10 +
        (T U L 7 + carry (T U L) (L - 8)) % 10 := by
      simpa only [R, Nat.sub_sub] using
        folded_emission_no_overflow (T U L) L 7 hi7 hT.2.2.2.1 hcT
    rw [hT7, hTLow7, hTHigh8] at he
    exact he
  have hR8 : R U L 8 = 9 := by
    have he : R U L 8 = (T U L 8 + carry (T U L) 8) % 10 +
        (T U L 8 + carry (T U L) (L - 9)) % 10 := by
      simpa only [R, Nat.sub_sub] using
        folded_emission_no_overflow (T U L) L 8 hi8 hT.2.2.2.1 hcT
    rw [hT8, hTLow8, hTHigh9] at he
    exact he
  have hR9form : R U L 9 = 10 + carry (T U L) (L - 10) := by
    have he : R U L 9 = (T U L 9 + carry (T U L) 9) % 10 +
        (T U L 9 + carry (T U L) (L - 10)) % 10 := by
      simpa only [R, Nat.sub_sub] using
        folded_emission_no_overflow (T U L) L 9 hi9 hT.2.2.2.1 hcT
    rw [hT9, hTLow9] at he
    exact nine_emission _ _ hb he
  have hRLow7 : carry (R U L) 7 = 1 := by
    change (R U L 6 + carry (R U L) 6) / 10 = 1
    exact large_carry _ _ (Nat.le_trans (by decide) hR6.1)
      (Nat.le_trans hR6.2 (by decide)) hr6
  have hRLow8 : carry (R U L) 8 = 1 := by
    change (R U L 7 + carry (R U L) 7) / 10 = 1
    rw [hR7, hRLow7]
  have hRLow9 : carry (R U L) 9 = 1 := by
    change (R U L 8 + carry (R U L) 8) / 10 = 1
    rw [hR8, hRLow8]
  have hQ9 : Q U L 9 = (R U L 9 + 1) % 10 +
      (R U L 9 + carry (R U L) (L - 10)) % 10 := by
    simpa only [Q, Nat.sub_sub, hRLow9] using
      folded_emission_no_overflow (R U L) L 9 hi9 hR.2.2.2.1 hcR
  have hR9 := nine_join_one_two _ _ _ _ hb hc hR9form hQ9 hq12
  have hRLow10 : carry (R U L) 10 = 1 := by
    change (R U L 9 + carry (R U L) 9) / 10 = 1
    rw [hR9, hRLow9]
  exact ⟨hT9, hR9, hULow10, hTLow10, hRLow10⟩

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

private theorem predecessor_positive (a11 a12 l b p : Nat)
    (ha11 : a11 = 2 ∨ a11 = 11) (ha12 : a12 ≤ 18)
    (_hl : l ≤ 1) (hb : b ≤ 1)
    (he : p = (a12 + (a11 + l) / 10) % 10 +
      (a11 + (a12 + b) / 10) % 10) :
    1 ≤ p := by
  have hhi : (a12 + b) / 10 = 0 ∨ (a12 + b) / 10 = 1 := by omega
  rcases ha11 with rfl | rfl
  all_goals rcases hhi with hhi | hhi
  all_goals rw [hhi] at he
  all_goals omega

private theorem next_lower_five (p b z : Nat)
    (hp0 : 1 ≤ p) (hp1 : p ≤ 18) (hb : b ≤ 1)
    (he : z = p % 10 + (4 + (p + b) / 10) % 10) :
    5 ≤ z := by
  have hh : (p + b) / 10 = 0 ∨ (p + b) / 10 = 1 := by omega
  rcases hh with hh | hh
  all_goals rw [hh] at he
  all_goals omega

private theorem fourteen_shape (q9 q10 k : Nat)
    (h : TwelveSupport 14 q9 q10 k) :
    (q9 = 1 ∧ q10 = 9) ∨ (q9 = 2 ∧ q10 = 0) := by
  simp only [TwelveSupport, twelveRows, List.mem_cons, List.not_mem_nil,
    Prod.mk.injEq, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals omega

private theorem fourteen_tenth_cuts (a b c v w q9 q10 : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hT : v = (14 + 1) % 10 + (14 + a) % 10)
    (hR : w = (v + 1) % 10 + (v + b) % 10)
    (hQ : q10 = (w + 1) % 10 + (w + c) % 10)
    (hq : (q9 = 1 ∧ q10 = 9) ∨ (q9 = 2 ∧ q10 = 0)) :
    a = 0 ∧ b = 0 ∧ v = 9 ∧ w = 9 ∧ c + 1 = q9 := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases haCases with rfl | rfl
  all_goals rcases hbCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals subst v
  all_goals subst w
  all_goals rcases hq with ⟨hq9, hq10⟩ | ⟨hq9, hq10⟩
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem two_zero_cuts_force_nine (z a b v w : Nat)
    (hz : 5 ≤ z)
    (hU : (z + a) / 10 = 0)
    (hT : v = (z + 1) % 10 + (z + a) % 10)
    (hV : (v + b) / 10 = 0)
    (hR : w = (v + 1) % 10 + (v + b) % 10) :
    z = 9 ∧ v = 9 ∧ w = 9 ∧ a = 0 ∧ b = 0 := by
  have hza : z + a ≤ 9 := by omega
  have hvb : v + b ≤ 9 := by omega
  by_cases hz8 : z ≤ 8
  · have hm1 : (z + 1) % 10 = z + 1 := Nat.mod_eq_of_lt (by omega)
    have hma : (z + a) % 10 = z + a := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hma] at hT
    omega
  · have hz9 : z = 9 := by omega
    have ha0 : a = 0 := by omega
    have hv9 : v = 9 := by
      rw [hz9, ha0] at hT
      exact hT
    have hb0 : b = 0 := by omega
    have hw9 : w = 9 := by
      rw [hv9, hb0] at hR
      exact hR
    exact ⟨hz9, hv9, hw9, ha0, hb0⟩

private theorem nine_reflected_bit (a b : Nat)
    (hb : b ≤ 1) (he : a = (9 + b) / 10) : b = a := by
  have hCases : b = 0 ∨ b = 1 := by omega
  rcases hCases with rfl | rfl <;> omega

private theorem lower_five_from_fourteen (z : Nat) (h : 14 ≤ z + 9) :
    5 ≤ z := by omega

private theorem predecessor_five (p b : Nat)
    (hcut : 0 = (p + b) / 10) (he : 14 = p % 10 + 9) : p = 5 := by
  have hs : p ≤ 9 := by omega
  have hm : p % 10 = p := Nat.mod_eq_of_lt (by omega)
  rw [hm] at he
  omega

/-- The same two growing predecessors supply the twelfth-column lower bound. -/
private theorem incoming_twelfth_lower
    (A P U : Nat → Nat) (V W : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hV : 13 ≤ V) (hW : 13 ≤ W)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA8 : A 8 = 6 ∨ A 8 = 15) (hALow8 : carry A 8 = 1)
    (hP8 : P 8 = 8) (hPLow8 : carry P 8 = 0)
    (hP9 : P 9 = 9) (hPHigh10 : carry P (W - 10) = 0)
    (hU10 : U 10 = 14) (hU11 : U 11 = 9) :
    5 ≤ U 12 := by
  have hAi : ∀ i, i ≤ 12 → i < V := by
    intro i hi
    exact Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le (by decide : 12 < 13) hV)
  have hPi : ∀ i, i ≤ 12 → i < W := by
    intro i hi
    exact Nat.lt_of_le_of_lt hi (Nat.lt_of_lt_of_le (by decide : 12 < 13) hW)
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
  have hP12Positive : 1 ≤ P 12 :=
    predecessor_positive (A 11) (A 12) (carry A 11) (carry A (V - 13)) (P 12)
      hA11 (hA.2.2.1 12 (hAi 12 (by decide)))
      (carry_bounded A V hA.2.2.1 11 (Nat.le_of_lt (hAi 11 (by decide))))
      (carry_bounded A V hA.2.2.1 (V - 13) (Nat.sub_le V 13)) hPEmit12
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
    hPLow12, Nat.add_zero, hPDelay11, hP11, hPRec12] at hUEmit12
  exact next_lower_five (P 12) (carry P (W - 13)) (U 12)
    hP12Positive (hP.2.2.1 12 (hPi 12 (by decide)))
    (carry_bounded P W hP.2.2.1 (W - 13) (Nat.sub_le W 13)) hUEmit12

private theorem bit_cases (n : Nat) (hn : n ≤ 1) : n = 0 ∨ n = 1 := by omega

/-- The second-column premise is a function of the very same first-column equality. -/
private theorem physical_fourteen_plateau
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hL : 13 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (h6 : U 6 = 3) (h7 : U 7 = 4) (h8 : U 8 = 9) (h9 : U 9 = 17)
    (hu14 : U 10 = 14) (hcut : carry U (L - 10) = 1)
    (hSupport : TwelveSupport 14 (Q U L 9) (Q U L 10) (carry (Q U L) (L - 10)))
    (hLower : 5 ≤ U 11)
    (hIncomingNext : U 11 = 9 → 5 ≤ U 12) :
    FourteenTwoColumnPlateau U L := by
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 13) hL
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 13) hL
  have hi12 : 12 < L := Nat.lt_of_lt_of_le (by decide : 12 < 13) hL
  have hShape := fourteen_shape (Q U L 9) (Q U L 10)
    (carry (Q U L) (L - 10)) hSupport
  have hq12 : Q U L 9 = 1 ∨ Q U L 9 = 2 := by
    rcases hShape with ⟨hq, _⟩ | ⟨hq, _⟩
    · exact Or.inl hq
    · exact Or.inr hq
  obtain ⟨_hT9, _hR9, hULow10, hTLow10, hRLow10⟩ :=
    prefix_links U L hU hT hR (Nat.le_trans (by decide : 12 ≤ 13) hL)
      hcU hcT hcR h6 h7 h8 h9 hcut hq12
  have ha10 : carry U (L - 11) ≤ 1 :=
    carry_bounded U L hU.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hb10 : carry (T U L) (L - 11) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hc10 : carry (R U L) (L - 11) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hT10form : T U L 10 = (14 + 1) % 10 +
      (14 + carry U (L - 11)) % 10 := by
    simpa only [T, Nat.sub_sub, hu14, hULow10] using
      folded_emission_no_overflow U L 10 hi10 hU.2.2.2.1 hcU
  have hR10form : R U L 10 = (T U L 10 + 1) % 10 +
      (T U L 10 + carry (T U L) (L - 11)) % 10 := by
    simpa only [R, Nat.sub_sub, hTLow10] using
      folded_emission_no_overflow (T U L) L 10 hi10 hT.2.2.2.1 hcT
  have hQ10form : Q U L 10 = (R U L 10 + 1) % 10 +
      (R U L 10 + carry (R U L) (L - 11)) % 10 := by
    simpa only [Q, Nat.sub_sub, hRLow10] using
      folded_emission_no_overflow (R U L) L 10 hi10 hR.2.2.2.1 hcR
  obtain ⟨ha0, hb0, hT10, hR10, hJoin⟩ :=
    fourteen_tenth_cuts (carry U (L - 11)) (carry (T U L) (L - 11))
      (carry (R U L) (L - 11)) (T U L 10) (R U L 10) (Q U L 9) (Q U L 10)
      ha10 hb10 hc10 hT10form hR10form hQ10form hShape
  have hULow11 : carry U 11 = 1 := by
    change (U 10 + carry U 10) / 10 = 1
    rw [hu14, hULow10]
  have hTLow11 : carry (T U L) 11 = 1 := by
    change (T U L 10 + carry (T U L) 10) / 10 = 1
    rw [hT10, hTLow10]
  have hRLow11 : carry (R U L) 11 = 1 := by
    change (R U L 10 + carry (R U L) 10) / 10 = 1
    rw [hR10, hRLow10]
  have hURec11 : 0 = (U 11 + carry U (L - 12)) / 10 := by
    have h := (folded_carry_transition U L 11 hi11 hU.2.2.2.1).2
    simpa only [Nat.sub_sub, ha0] using h
  have hTRec11 : 0 = (T U L 11 + carry (T U L) (L - 12)) / 10 := by
    have h := (folded_carry_transition (T U L) L 11 hi11 hT.2.2.2.1).2
    simpa only [Nat.sub_sub, hb0] using h
  have hT11form : T U L 11 = (U 11 + 1) % 10 +
      (U 11 + carry U (L - 12)) % 10 := by
    simpa only [T, Nat.sub_sub, hULow11] using
      folded_emission_no_overflow U L 11 hi11 hU.2.2.2.1 hcU
  have hR11form : R U L 11 = (T U L 11 + 1) % 10 +
      (T U L 11 + carry (T U L) (L - 12)) % 10 := by
    simpa only [R, Nat.sub_sub, hTLow11] using
      folded_emission_no_overflow (T U L) L 11 hi11 hT.2.2.2.1 hcT
  obtain ⟨hU11, hT11, hR11, ha11, hb11⟩ :=
    two_zero_cuts_force_nine (U 11) (carry U (L - 12))
      (carry (T U L) (L - 12)) (T U L 11) (R U L 11)
      hLower hURec11.symm hT11form hTRec11.symm hR11form
  have hLower12 := hIncomingNext hU11
  have hULow12 : carry U 12 = 1 := by
    change (U 11 + carry U 11) / 10 = 1
    rw [hU11, hULow11]
  have hTLow12 : carry (T U L) 12 = 1 := by
    change (T U L 11 + carry (T U L) 11) / 10 = 1
    rw [hT11, hTLow11]
  have hRLow12 : carry (R U L) 12 = 1 := by
    change (R U L 11 + carry (R U L) 11) / 10 = 1
    rw [hR11, hRLow11]
  have hURec12 : 0 = (U 12 + carry U (L - 13)) / 10 := by
    have h := (folded_carry_transition U L 12 hi12 hU.2.2.2.1).2
    simpa only [Nat.sub_sub, ha11] using h
  have hTRec12 : 0 = (T U L 12 + carry (T U L) (L - 13)) / 10 := by
    have h := (folded_carry_transition (T U L) L 12 hi12 hT.2.2.2.1).2
    simpa only [Nat.sub_sub, hb11] using h
  have hT12form : T U L 12 = (U 12 + 1) % 10 +
      (U 12 + carry U (L - 13)) % 10 := by
    simpa only [T, Nat.sub_sub, hULow12] using
      folded_emission_no_overflow U L 12 hi12 hU.2.2.2.1 hcU
  have hR12form : R U L 12 = (T U L 12 + 1) % 10 +
      (T U L 12 + carry (T U L) (L - 13)) % 10 := by
    simpa only [R, Nat.sub_sub, hTLow12] using
      folded_emission_no_overflow (T U L) L 12 hi12 hT.2.2.2.1 hcT
  obtain ⟨hU12, hT12, hR12, ha12, hb12⟩ :=
    two_zero_cuts_force_nine (U 12) (carry U (L - 13))
      (carry (T U L) (L - 13)) (T U L 12) (R U L 12)
      hLower12 hURec12.symm hT12form hTRec12.symm hR12form
  have hRRec11 : carry (R U L) (L - 11) =
      (9 + carry (R U L) (L - 12)) / 10 := by
    have h := (folded_carry_transition (R U L) L 11 hi11 hR.2.2.2.1).2
    simpa only [Nat.sub_sub, hR11] using h
  have hRRec12 : carry (R U L) (L - 12) =
      (9 + carry (R U L) (L - 13)) / 10 := by
    have h := (folded_carry_transition (R U L) L 12 hi12 hR.2.2.2.1).2
    simpa only [Nat.sub_sub, hR12] using h
  have hc11 : carry (R U L) (L - 12) = carry (R U L) (L - 11) :=
    nine_reflected_bit _ _
      (carry_bounded (R U L) L hR.2.2.1 (L - 12) (Nat.sub_le L 12)) hRRec11
  have hc12 : carry (R U L) (L - 13) = carry (R U L) (L - 11) :=
    (nine_reflected_bit _ _
      (carry_bounded (R U L) L hR.2.2.1 (L - 13) (Nat.sub_le L 13)) hRRec12).trans hc11
  have hQ11form : Q U L 11 =
      (9 + 1) % 10 + (9 + carry (R U L) (L - 11)) % 10 := by
    simpa only [Q, Nat.sub_sub, hRLow11, hR11, hc11] using
      folded_emission_no_overflow (R U L) L 11 hi11 hR.2.2.2.1 hcR
  have hQ12form : Q U L 12 =
      (9 + 1) % 10 + (9 + carry (R U L) (L - 11)) % 10 := by
    simpa only [Q, Nat.sub_sub, hRLow12, hR12, hc12] using
      folded_emission_no_overflow (R U L) L 12 hi12 hR.2.2.2.1 hcR
  refine ⟨hU11, hU12, hT11, hT12, hR11, hR12, ha11, ha12, hb11, hb12, ?_⟩
  have hcCases : carry (R U L) (L - 11) = 0 ∨
      carry (R U L) (L - 11) = 1 :=
    bit_cases (carry (R U L) (L - 11)) hc10
  rcases hcCases with hc0 | hc1
  · left
    have hq9 : Q U L 9 = 1 := by simpa only [hc0] using hJoin.symm
    have hq11 : Q U L 11 = 9 := by
      rw [hc0] at hQ11form
      exact hQ11form
    have hq12' : Q U L 12 = 9 := by
      rw [hc0] at hQ12form
      exact hQ12form
    exact ⟨hq9, hq11, hq12', hc11.trans hc0, hc12.trans hc0⟩
  · right
    have hq9 : Q U L 9 = 2 := by simpa only [hc1] using hJoin.symm
    have hq11 : Q U L 11 = 0 := by
      rw [hc1] at hQ11form
      exact hQ11form
    have hq12' : Q U L 12 = 0 := by
      rw [hc1] at hQ12form
      exact hQ12form
    exact ⟨hq9, hq11, hq12', hc11.trans hc1, hc12.trans hc1⟩

private theorem actual_fourteen_plateau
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
    TwelveSupport (columnSum d L 10) (Q (columnSum d L) L 9)
      (Q (columnSum d L) L 10) (carry (Q (columnSum d L) L) (L - 10)) →
    columnSum d L 10 ≤ columnSum d L 11 + 9 →
    columnSum d L 10 = 14 →
    FourteenTwoColumnPlateau (columnSum d L) L := by
  intro hUfour hUfive hUseven hUeight hUnine hTwelve hBound hu14
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive, hUsix, _hAzero, _hBzero, _hCone, _hDone,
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
      have hV13 : 13 ≤ V := Nat.le_trans (by decide : 13 ≤ 15) hV15
      have hW13 : 13 ≤ W := by
        calc
          13 ≤ V := hV13
          _ ≤ V + 1 := Nat.le_succ V
          _ = W := hWV.symm
      have hL13 : 13 ≤ L := by
        calc
          13 ≤ W := hW13
          _ ≤ W + 1 := Nat.le_succ W
          _ = L := hLW.symm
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
      have hIncomingNext : columnSum d L 11 = 9 → 5 ≤ columnSum d L 12 := by
        intro hU11
        exact incoming_twelfth_lower (columnSum a V) (columnSum p W) (columnSum d L) V W
          hAad hPad hV13 hW13 hGrowA hGrowP hAP hPU hA8 hALow8 hP8 hPLow8
          hP9 hPHigh10 hu14 hU11
      have hUad : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
      have hTad : Admissible L (T (columnSum d L) L) := by
        simpa only [T, nextWidth, hcU, if_true] using
          NormalizationBridge.admissible_next (columnSum d L) L hUad
      have hRad : Admissible L (R (columnSum d L) L) := by
        simpa only [R, nextWidth, hcT, if_true] using
          NormalizationBridge.admissible_next (T (columnSum d L) L) L hTad
      have hSeventeen :=
        OuterElevenTenEightFourNineSeventeen.actual196_0001000_ten_eight_four_nine_seventeen
          t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
          hUfour hUfive hUseven hUeight hUnine
      obtain ⟨_hU10, hcut, _hQ6, _hQ9lo, _hQ9hi⟩ := hSeventeen
      have hFourteenSupport : TwelveSupport 14 (Q (columnSum d L) L 9)
          (Q (columnSum d L) L 10) (carry (Q (columnSum d L) L) (L - 10)) := by
        simpa only [hu14] using hTwelve
      have hLower : 5 ≤ columnSum d L 11 :=
        lower_five_from_fourteen _ (by simpa only [hu14] using hBound)
      exact physical_fourteen_plateau (columnSum d L) L hUad hTad hRad hL13
        hcU hcT hcR hUsix hUseven hUeight hUnine hu14 hcut hFourteenSupport
        hLower hIncomingNext
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

theorem actual196_0001000_ten_eight_seventeen_fourteen_plateau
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
    (columnSum d L 10 = 14 → FourteenTwoColumnPlateau (columnSum d L) L) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenTwelveSupport.actual196_0001000_ten_eight_seventeen_twelve_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  refine ⟨hOld, ?_⟩
  intro hu14
  exact actual_fourteen_plateau t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
    hUfour hUfive hUseven hUeight hUnine hOld.2.1 hOld.2.2.1 hu14

#print axioms actual196_0001000_ten_eight_seventeen_fourteen_plateau

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport
