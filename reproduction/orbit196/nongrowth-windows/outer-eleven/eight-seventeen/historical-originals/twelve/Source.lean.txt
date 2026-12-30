import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport

/-!
SOURCE_ONLY_UNCOMPILED.
A SAME-history symbolic refinement of the seventeen QOneTwo alternatives.
Exactly five recorded tuples are excluded. No history model is evaluated.
The original seventeen binders, fourteen premises and five implications remain.
Both current QFour and QOneTwo source dependencies remain explicitly pending
until a separate actual native admission. The forty-six old inputs are accepted.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- Original coordinates: U10, Q9, Q10 and the SAME reflected Q cut at L-10. -/
def twelveRows : List (Nat × Nat × Nat × Nat) :=
  [
    (11, 1, 9, 0),
    (11, 1, 9, 1),
    (11, 1, 17, 1),
    (11, 1, 18, 1),
    (11, 2, 0, 0),
    (12, 2, 4, 0),
    (12, 2, 5, 0),
    (13, 2, 12, 1),
    (13, 2, 13, 1),
    (13, 2, 14, 1),
    (14, 1, 9, 1),
    (14, 2, 0, 0)
  ]

def TwelveSupport (u q9 q10 k : Nat) : Prop :=
  (u, q9, q10, k) ∈ twelveRows

private def excludedRows : List (Nat × Nat × Nat × Nat) :=
  [
    (11, 1, 15, 1),
    (11, 2, 2, 0),
    (12, 2, 3, 0),
    (13, 2, 11, 1),
    (14, 1, 9, 0)
  ]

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

/-- The zero reflected quotient belongs to the same P row used in both growth emissions. -/
private theorem zero_reflected_growth_bounds
    (P U : Nat → Nat) (W : Nat)
    (hP : Admissible W P) (hW : 12 ≤ W)
    (hg : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP9 : P 9 = 9) (hLow9 : carry P 9 = 0)
    (hHigh10 : carry P (W - 10) = 0) :
    U 10 ≤ U 11 + 9 ∧ U 11 ≤ U 10 + 1 := by
  have hi9 : 9 < W := Nat.lt_of_lt_of_le (by decide : 9 < 12) hW
  have hi10 : 10 < W := Nat.lt_of_lt_of_le (by decide : 10 < 12) hW
  have hi11 : 11 < W := Nat.lt_of_lt_of_le (by decide : 11 < 12) hW
  have hLow10 : carry P 10 = 0 := by
    change (P 9 + carry P 9) / 10 = 0
    rw [hP9, hLow9]
  have hRec10 : carry P (W - 10) =
      (P 10 + carry P (W - 11)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition P W 10 hi10 hP.2.2.2.1).2
  have hSum : P 10 + carry P (W - 11) ≤ 9 := by
    rw [hHigh10] at hRec10
    omega
  have hP10mod : P 10 % 10 = P 10 :=
    Nat.mod_eq_of_lt (by omega)
  have hSumMod : (P 10 + carry P (W - 11)) % 10 =
      P 10 + carry P (W - 11) :=
    Nat.mod_eq_of_lt (by omega)
  have hLow11 : carry P 11 = 0 := by
    change (P 10 + carry P 10) / 10 = 0
    rw [hLow10, Nat.add_zero]
    omega
  have hDelay9 : extended P W (W - 10) =
      (P 9 + carry P (W - 10)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update P W 9 hi9 hP.2.2.2.1
  have hDelay10 : extended P W (W - 11) =
      (P 10 + carry P (W - 11)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update P W 10 hi10 hP.2.2.2.1
  have hU10 : U 10 = P 10 + 9 := by
    have he := folded_emission_overflow P W 10 hi10 hg
    rw [hPU 10 (Nat.lt_trans hi10 (Nat.lt_succ_self W)),
      hLow10, Nat.add_zero, hDelay9, hP9, hHigh10, hP10mod] at he
    exact he
  have hU11 : U 11 = P 11 % 10 + (P 10 + carry P (W - 11)) := by
    have he := folded_emission_overflow P W 11 hi11 hg
    rw [hPU 11 (Nat.lt_trans hi11 (Nat.lt_succ_self W)),
      hLow11, Nat.add_zero, hDelay10, hSumMod] at he
    exact he
  have hRemainder : P 11 % 10 ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hReflected : carry P (W - 11) ≤ 1 :=
    carry_bounded P W hP.2.2.1 (W - 11) (Nat.sub_le W 11)
  constructor <;> omega

/-- No independent predecessor or reflected carry is introduced. -/
private theorem same_incoming_seventeen_bounds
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
    (hU8 : U 8 = 9) (hU9 : U 9 = 17) :
    U 10 ≤ U 11 + 9 ∧ U 11 ≤ U 10 + 1 := by
  have hIncoming := incoming_four_nine A P U V W hA hP hV hWV hGrowA hGrowP
    hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7 hAP hPU hU8
  obtain ⟨_hA8,hP8,_hP9lo,_hP9hi,_h9,_h14,_h16,h17,_h18⟩ := hIncoming
  obtain ⟨hP9,hPcut10⟩ := h17 hU9
  have hPLow8 : carry P 8 = 0 := by
    simp only [carry,hP0,hP1,hP2,hP3,hP4,hP5,hP6,hP7]
  have hPLow9 : carry P 9 = 0 := by
    change (P 8 + carry P 8) / 10 = 0
    rw [hP8,hPLow8]
  exact zero_reflected_growth_bounds P U W hP (by omega)
    hGrowP hPU hP9 hPLow9 hPcut10

private theorem actual_incoming_bounds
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
    17 ≤ L ∧ columnSum d L 6 = 3 ∧
    columnSum d L 10 ≤ columnSum d L 11 + 9 ∧
    columnSum d L 11 ≤ columnSum d L 10 + 1 := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive, hUsix, _hAzero, _hBzero, _hCone, _hDone,
        _hQthree, _hQfour, _hQfive, _hQlarge, hLten, _hNextCases,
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
      have hIncoming := same_incoming_seventeen_bounds
        (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hVfifteen hWV hGrowA hGrowP
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7
        hAP hPU hUeight hUnine
      exact ⟨by omega, hUsix, hIncoming⟩
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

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

/-- Prefix joins are derived from the supplied complete rows, without a prefix model. -/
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

/-- Three selected old coordinates force the actual preceding reflected cuts to zero. -/
private theorem tenth_zero_cuts (u a b c v w q : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hT : v = (u + 1) % 10 + (u + a) % 10)
    (hR : w = (v + 1) % 10 + (v + b) % 10)
    (hQ : q = (w + 1) % 10 + (w + c) % 10)
    (hcase : (u = 11 ∧ q = 15) ∨ (u = 12 ∧ q = 3) ∨
      (u = 13 ∧ q = 11)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ v ≤ 7 := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals rcases haCases with rfl | rfl
  all_goals rcases hbCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals subst v
  all_goals subst w
  all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem tenth_one_cuts (a b c v w : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hT : v = (11 + 1) % 10 + (11 + a) % 10)
    (hR : w = (v + 1) % 10 + (v + b) % 10)
    (hQ : 2 = (w + 1) % 10 + (w + c) % 10) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ v = 4 ∧ w = 10 := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases haCases with rfl | rfl
  all_goals rcases hbCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals subst v
  all_goals subst w
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem tenth_fourteen_cuts (a b c v w : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hT : v = (14 + 1) % 10 + (14 + a) % 10)
    (hR : w = (v + 1) % 10 + (v + b) % 10)
    (hQ : 9 = (w + 1) % 10 + (w + c) % 10) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ v = 9 ∧ w = 9 := by
  have haCases : a = 0 ∨ a = 1 := by omega
  have hbCases : b = 0 ∨ b = 1 := by omega
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases haCases with rfl | rfl
  all_goals rcases hbCases with rfl | rfl
  all_goals rcases hcCases with rfl | rfl
  all_goals subst v
  all_goals subst w
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Zero reflected quotients on the SAME adjacent column contradict z >= 2. -/
private theorem zero_chain_impossible (z a b c v w : Nat)
    (hz : 2 ≤ z)
    (hU : (z + a) / 10 = 0)
    (hT : v = (z + 1) % 10 + (z + a) % 10)
    (hV : (v + b) / 10 = 0)
    (hR : w = v % 10 + (v + b) % 10)
    (hW : (w + c) / 10 = 0) : False := by
  have hza : z + a ≤ 9 := by omega
  have hvb : v + b ≤ 9 := by omega
  have hwc : w + c ≤ 9 := by omega
  have hvm : v % 10 = v := Nat.mod_eq_of_lt (by omega)
  have hvbm : (v + b) % 10 = v + b := Nat.mod_eq_of_lt (by omega)
  rw [hvm, hvbm] at hR
  have hv4 : v ≤ 4 := by omega
  by_cases hz8 : z ≤ 8
  · have hm1 : (z + 1) % 10 = z + 1 := Nat.mod_eq_of_lt (by omega)
    have hma : (z + a) % 10 = z + a := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hma] at hT
    omega
  · have hz9 : z = 9 := by omega
    have ha0 : a = 0 := by omega
    rw [hz9, ha0] at hT
    omega

/-- The new SAME incoming upper bound rules out the reflected 1/1 prefix. -/
private theorem one_chain_impossible (z a b v : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hz : z ≤ 12)
    (hU : (z + a) / 10 = 1)
    (hT : v = (z + 1) % 10 + (z + a) % 10)
    (hV : (v + b) / 10 = 1) : False := by
  have hz9 : 9 ≤ z := by omega
  by_cases heq : z = 9
  · have ha1 : a = 1 := by omega
    rw [heq, ha1] at hT
    have hv0 : v = 0 := hT
    rw [hv0] at hV
    omega
  · have hz10 : 10 ≤ z := by omega
    have hm1 : (z + 1) % 10 + 10 = z + 1 := by omega
    have hma : (z + a) % 10 + 10 = z + a := by omega
    have hv6 : v ≤ 6 := by omega
    omega

/-- At the last excluded old row, all three low carries are one. -/
private theorem fourteen_zero_chain (z a b c v w q : Nat)
    (hz : 5 ≤ z)
    (hU : (z + a) / 10 = 0)
    (hT : v = (z + 1) % 10 + (z + a) % 10)
    (hV : (v + b) / 10 = 0)
    (hR : w = (v + 1) % 10 + (v + b) % 10)
    (hW : (w + c) / 10 = 0)
    (hQ : q = (w + 1) % 10 + (w + c) % 10) :
    z = 9 ∧ v = 9 ∧ w = 9 ∧ q = 9 := by
  have hza : z + a ≤ 9 := by omega
  have hvb : v + b ≤ 9 := by omega
  have hwc : w + c ≤ 9 := by omega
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
    have hc0 : c = 0 := by omega
    have hq9 : q = 9 := by
      rw [hw9, hc0] at hQ
      exact hQ
    exact ⟨hz9, hv9, hw9, hq9⟩

private theorem ten_emission_small (a y : Nat) (ha : a ≤ 1)
    (hy : y = (10 + a) % 10 + (10 + 1) % 10) : y ≤ 2 := by
  omega

private theorem eighteen_emission_large (a y : Nat) (ha : a ≤ 1)
    (hy : y = (18 + 1) % 10 + (18 + a) % 10) :
    17 ≤ y ∧ y ≤ 18 := by
  constructor <;> omega

private theorem second_large_emission (x a y : Nat)
    (hx : 17 ≤ x) (hX : x ≤ 18) (ha : a ≤ 1)
    (hy : y = x % 10 + (x + a) % 10) : 14 ≤ y := by
  omega

/-- The two old B coordinates are on the identical actual nongrowing future. -/
private theorem ten_eighteen_future_impossible (B : Nat → Nat) (W : Nat)
    (hB : Admissible W B) (hW : 12 ≤ W)
    (h0 : carry B W = 0) (h1 : carry (nextColumns B W) W = 0)
    (hB10 : B 10 = 10) (hB11 : B 11 = 18)
    (hsmall : nextColumns (nextColumns B W) W 11 ≤ 9) : False := by
  have hi10 : 10 < W := Nat.lt_of_lt_of_le (by decide : 10 < 12) hW
  have hi11 : 11 < W := Nat.lt_of_lt_of_le (by decide : 11 < 12) hW
  have hC : Admissible W (nextColumns B W) := by
    simpa only [nextWidth, h0, if_true] using
      NormalizationBridge.admissible_next B W hB
  have hBLow10 : carry B 10 ≤ 1 :=
    carry_bounded B W hB.2.2.1 10 (Nat.le_of_lt hi10)
  have hCLow10 : carry (nextColumns B W) 10 ≤ 1 :=
    carry_bounded (nextColumns B W) W hC.2.2.1 10 (Nat.le_of_lt hi10)
  have hb : carry B (W - 12) ≤ 1 :=
    carry_bounded B W hB.2.2.1 (W - 12) (Nat.sub_le W 12)
  have hc : carry (nextColumns B W) (W - 12) ≤ 1 :=
    carry_bounded (nextColumns B W) W hC.2.2.1 (W - 12) (Nat.sub_le W 12)
  have hBHigh11 : carry B (W - 11) = 1 := by
    have hr : carry B (W - 11) = (B 11 + carry B (W - 12)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition B W 11 hi11 hB.2.2.2.1).2
    rw [hB11] at hr
    exact hr.trans (large_carry 18 _ (by decide) (by decide) hb)
  have hC10 : nextColumns B W 10 ≤ 2 := by
    have he := folded_emission_no_overflow B W 10 hi10 hB.2.2.2.1 h0
    have he' : nextColumns B W 10 =
        (10 + carry B 10) % 10 + (10 + 1) % 10 := by
      simpa only [Nat.sub_sub, hB10, hBHigh11] using he
    exact ten_emission_small _ _ hBLow10 he'
  have hBLow11 : carry B 11 = 1 := by
    change (B 10 + carry B 10) / 10 = 1
    rw [hB10]
    exact large_carry 10 _ (by decide) (by decide) hBLow10
  have hCLow11 : carry (nextColumns B W) 11 = 0 := by
    change (nextColumns B W 10 + carry (nextColumns B W) 10) / 10 = 0
    exact small_carry _ _ (Nat.le_trans hC10 (by decide)) hCLow10
  have hC11 : 17 ≤ nextColumns B W 11 ∧ nextColumns B W 11 ≤ 18 := by
    have he : nextColumns B W 11 =
        (18 + 1) % 10 + (18 + carry B (W - 12)) % 10 := by
      simpa only [Nat.sub_sub, hB11, hBLow11] using
        folded_emission_no_overflow B W 11 hi11 hB.2.2.2.1 h0
    exact eighteen_emission_large _ _ hb he
  have hD11 : 14 ≤ nextColumns (nextColumns B W) W 11 := by
    have he : nextColumns (nextColumns B W) W 11 =
        (nextColumns B W 11) % 10 +
        (nextColumns B W 11 + carry (nextColumns B W) (W - 12)) % 10 := by
      simpa only [Nat.sub_sub, hCLow11, Nat.add_zero] using
        folded_emission_no_overflow (nextColumns B W) W 11 hi11 hC.2.2.2.1 h1
    exact second_large_emission _ _ _ hC11.1 hC11.2 hc he
  omega

/-- The offending B coordinates are emitted by the SAME actual Q row. -/
private theorem growing_nine_nine_impossible (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 12 ≤ L) (hg : carry q L = 1)
    (hB : Admissible (L + 1) (nextColumns q L))
    (h0 : carry (nextColumns q L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns q L) (L + 1)) (L + 1) = 0)
    (hq9 : q 9 = 1) (hq10 : q 10 = 9) (hq11 : q 11 = 9)
    (hk : carry q (L - 10) = 0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L + 1)) (L + 1) 11 ≤ 9) :
    False := by
  have hi9 : 9 < L := Nat.lt_of_lt_of_le (by decide : 9 < 12) hL
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 12) hL
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 12) hL
  have hLow9 : carry q 9 ≤ 1 :=
    carry_bounded q L hq.2.2.1 9 (Nat.le_of_lt hi9)
  have hLow10 : carry q 10 = 0 := by
    change (q 9 + carry q 9) / 10 = 0
    rw [hq9]
    exact small_carry 1 _ (by decide) hLow9
  have hLow11 : carry q 11 = 0 := by
    change (q 10 + carry q 10) / 10 = 0
    rw [hq10, hLow10]
  have hHigh11 : carry q (L - 11) = 0 := by
    have hr : carry q (L - 10) = (q 10 + carry q (L - 11)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition q L 10 hi10 hq.2.2.2.1).2
    rw [hk, hq10] at hr
    omega
  have hDelay9 : extended q L (L - 10) = 1 := by
    have he := folded_delay_update q L 9 hi9 hq.2.2.2.1
    simpa only [Nat.sub_sub, hq9, hk] using he
  have hDelay10 : extended q L (L - 11) = 9 := by
    have he := folded_delay_update q L 10 hi10 hq.2.2.2.1
    simpa only [Nat.sub_sub, hq10, hHigh11] using he
  have hB10 : nextColumns q L 10 = 10 := by
    have he := folded_emission_overflow q L 10 hi10 hg
    rw [hq10, hLow10, hDelay9] at he
    exact he
  have hB11 : nextColumns q L 11 = 18 := by
    have he := folded_emission_overflow q L 11 hi11 hg
    rw [hq11, hLow11, hDelay10] at he
    exact he
  exact ten_eighteen_future_impossible (nextColumns q L) (L + 1)
    hB (by omega) h0 h1 hB10 hB11 hsmall

private theorem lower_two (u z : Nat) (hu : 11 ≤ u) (h : u ≤ z + 9) :
    2 ≤ z := by
  omega

private theorem lower_five (u z : Nat) (hu : u = 14) (h : u ≤ z + 9) :
    5 ≤ z := by
  omega

private theorem upper_twelve (u z : Nat) (hu : u = 11) (h : z ≤ u + 1) :
    z ≤ 12 := by
  omega

private theorem excluded_shape (u q9 q10 k : Nat)
    (h : (u, q9, q10, k) ∈ excludedRows) :
    ((u = 11 ∧ q10 = 15) ∨ (u = 12 ∧ q10 = 3) ∨
      (u = 13 ∧ q10 = 11)) ∨
    (u = 11 ∧ q10 = 2) ∨
    (u = 14 ∧ q9 = 1 ∧ q10 = 9 ∧ k = 0) := by
  simp only [excludedRows, List.mem_cons, List.mem_singleton,
    List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨hu, _hq9, hq10, _hk⟩ | ⟨hu, _hq9, hq10, _hk⟩ |
    ⟨hu, _hq9, hq10, _hk⟩ | ⟨hu, _hq9, hq10, _hk⟩ |
    ⟨hu, hq9, hq10, hk⟩
  · exact Or.inl (Or.inl ⟨hu, hq10⟩)
  · exact Or.inr (Or.inl ⟨hu, hq10⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨hu, hq10⟩))
  · exact Or.inl (Or.inr (Or.inr ⟨hu, hq10⟩))
  · exact Or.inr (Or.inr ⟨hu, hq9, hq10, hk⟩)

/-- Every next-column quantity is the actual value or carry of the supplied U,T,R,Q. -/
private theorem physical_not_excluded
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L)) (hL : 12 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (h0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (h1 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (h6 : U 6 = 3) (h7 : U 7 = 4) (h8 : U 8 = 9) (h9 : U 9 = 17)
    (hcut : carry U (L - 10) = 1)
    (hq12 : Q U L 9 = 1 ∨ Q U L 9 = 2)
    (hLower : U 10 ≤ U 11 + 9) (hUpper : U 11 ≤ U 10 + 1)
    (hsmall : nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) 11 ≤ 9) :
    (U 10, Q U L 9, Q U L 10, carry (Q U L) (L - 10)) ∉ excludedRows := by
  intro hExcluded
  have hshape := excluded_shape (U 10) (Q U L 9) (Q U L 10)
    (carry (Q U L) (L - 10)) hExcluded
  have hRange : 11 ≤ U 10 ∧ U 10 ≤ 14 := by
    rcases hshape with (⟨hu, _hq⟩ | ⟨hu, _hq⟩ | ⟨hu, _hq⟩) |
      ⟨hu, _hq⟩ | ⟨hu, _hq9, _hq10, _hk⟩
    all_goals constructor <;> omega
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 12) hL
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 12) hL
  obtain ⟨_hT9, _hR9, hULow10, hTLow10, hRLow10⟩ :=
    prefix_links U L hU hT hR hL hcU hcT hcR h6 h7 h8 h9 hcut hq12
  have hULow11 : carry U 11 = 1 := by
    change (U 10 + carry U 10) / 10 = 1
    rw [hULow10]
    exact large_carry _ 1 (Nat.le_trans (by decide) hRange.1)
      (Nat.le_trans hRange.2 (by decide)) (by decide)
  have ha10 : carry U (L - 11) ≤ 1 :=
    carry_bounded U L hU.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hb10 : carry (T U L) (L - 11) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hc10 : carry (R U L) (L - 11) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hT10 : T U L 10 = (U 10 + 1) % 10 +
      (U 10 + carry U (L - 11)) % 10 := by
    simpa only [T, Nat.sub_sub, hULow10] using
      folded_emission_no_overflow U L 10 hi10 hU.2.2.2.1 hcU
  have hR10 : R U L 10 = (T U L 10 + 1) % 10 +
      (T U L 10 + carry (T U L) (L - 11)) % 10 := by
    simpa only [R, Nat.sub_sub, hTLow10] using
      folded_emission_no_overflow (T U L) L 10 hi10 hT.2.2.2.1 hcT
  have hQ10 : Q U L 10 = (R U L 10 + 1) % 10 +
      (R U L 10 + carry (R U L) (L - 11)) % 10 := by
    simpa only [Q, Nat.sub_sub, hRLow10] using
      folded_emission_no_overflow (R U L) L 10 hi10 hR.2.2.2.1 hcR
  have ha : carry U (L - 12) ≤ 1 :=
    carry_bounded U L hU.2.2.1 (L - 12) (Nat.sub_le L 12)
  have hb : carry (T U L) (L - 12) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 12) (Nat.sub_le L 12)
  have hUrec : carry U (L - 11) = (U 11 + carry U (L - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition U L 11 hi11 hU.2.2.2.1).2
  have hTrec : carry (T U L) (L - 11) =
      (T U L 11 + carry (T U L) (L - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (T U L) L 11 hi11 hT.2.2.2.1).2
  have hRrec : carry (R U L) (L - 11) =
      (R U L 11 + carry (R U L) (L - 12)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition (R U L) L 11 hi11 hR.2.2.2.1).2
  have hT11 : T U L 11 = (U 11 + 1) % 10 +
      (U 11 + carry U (L - 12)) % 10 := by
    simpa only [T, Nat.sub_sub, hULow11] using
      folded_emission_no_overflow U L 11 hi11 hU.2.2.2.1 hcU
  have hR11 : R U L 11 = (T U L 11 + carry (T U L) 11) % 10 +
      (T U L 11 + carry (T U L) (L - 12)) % 10 := by
    simpa only [R, Nat.sub_sub] using
      folded_emission_no_overflow (T U L) L 11 hi11 hT.2.2.2.1 hcT
  have hQ11 : Q U L 11 = (R U L 11 + carry (R U L) 11) % 10 +
      (R U L 11 + carry (R U L) (L - 12)) % 10 := by
    simpa only [Q, Nat.sub_sub] using
      folded_emission_no_overflow (R U L) L 11 hi11 hR.2.2.2.1 hcR
  rcases hshape with hZero | ⟨hu, hq⟩ | ⟨hu, hq9, hq10, hk⟩
  · obtain ⟨ha0, hb0, hc0, hTBound⟩ :=
      tenth_zero_cuts (U 10) (carry U (L - 11))
        (carry (T U L) (L - 11)) (carry (R U L) (L - 11))
        (T U L 10) (R U L 10) (Q U L 10)
        ha10 hb10 hc10 hT10 hR10 hQ10 hZero
    have hTLow11 : carry (T U L) 11 = 0 := by
      change (T U L 10 + carry (T U L) 10) / 10 = 0
      rw [hTLow10]
      exact small_carry _ 1 (Nat.le_trans hTBound (by decide)) (by decide)
    have hR11' : R U L 11 = (T U L 11) % 10 +
        (T U L 11 + carry (T U L) (L - 12)) % 10 := by
      simpa only [hTLow11, Nat.add_zero] using hR11
    rw [ha0] at hUrec
    rw [hb0] at hTrec
    rw [hc0] at hRrec
    exact zero_chain_impossible (U 11) (carry U (L - 12))
      (carry (T U L) (L - 12)) (carry (R U L) (L - 12))
      (T U L 11) (R U L 11) (lower_two _ _ hRange.1 hLower)
      hUrec.symm hT11 hTrec.symm hR11' hRrec.symm
  · have hT10' : T U L 10 = (11 + 1) % 10 +
        (11 + carry U (L - 11)) % 10 := by
      simpa only [hu] using hT10
    have hQ10' : 2 = (R U L 10 + 1) % 10 +
        (R U L 10 + carry (R U L) (L - 11)) % 10 := by
      simpa only [hq] using hQ10
    obtain ⟨ha1, hb1, _hc1, _hT4, _hR10⟩ :=
      tenth_one_cuts (carry U (L - 11))
        (carry (T U L) (L - 11)) (carry (R U L) (L - 11))
        (T U L 10) (R U L 10) ha10 hb10 hc10 hT10' hR10 hQ10'
    rw [ha1] at hUrec
    rw [hb1] at hTrec
    exact one_chain_impossible (U 11) (carry U (L - 12))
      (carry (T U L) (L - 12)) (T U L 11)
      ha hb (upper_twelve _ _ hu hUpper) hUrec.symm hT11 hTrec.symm
  · have hT10' : T U L 10 = (14 + 1) % 10 +
        (14 + carry U (L - 11)) % 10 := by
      simpa only [hu] using hT10
    have hQ10' : 9 = (R U L 10 + 1) % 10 +
        (R U L 10 + carry (R U L) (L - 11)) % 10 := by
      simpa only [hq10] using hQ10
    obtain ⟨ha0, hb0, hc0, hT9, hR9⟩ :=
      tenth_fourteen_cuts (carry U (L - 11))
        (carry (T U L) (L - 11)) (carry (R U L) (L - 11))
        (T U L 10) (R U L 10) ha10 hb10 hc10 hT10' hR10 hQ10'
    have hTLow11 : carry (T U L) 11 = 1 := by
      change (T U L 10 + carry (T U L) 10) / 10 = 1
      rw [hT9, hTLow10]
    have hRLow11 : carry (R U L) 11 = 1 := by
      change (R U L 10 + carry (R U L) 10) / 10 = 1
      rw [hR9, hRLow10]
    have hR11' : R U L 11 = (T U L 11 + 1) % 10 +
        (T U L 11 + carry (T U L) (L - 12)) % 10 := by
      simpa only [hTLow11] using hR11
    have hQ11' : Q U L 11 = (R U L 11 + 1) % 10 +
        (R U L 11 + carry (R U L) (L - 12)) % 10 := by
      simpa only [hRLow11] using hQ11
    rw [ha0] at hUrec
    rw [hb0] at hTrec
    rw [hc0] at hRrec
    obtain ⟨_hU11, _hT11, _hR11, hQnine⟩ :=
      fourteen_zero_chain (U 11) (carry U (L - 12))
        (carry (T U L) (L - 12)) (carry (R U L) (L - 12))
        (T U L 11) (R U L 11) (Q U L 11)
        (lower_five _ _ hu hLower) hUrec.symm hT11 hTrec.symm
        hR11' hRrec.symm hQ11'
    exact growing_nine_nine_impossible (Q U L) L hQ hL hg hB h0 h1
      hq9 hq10 hQnine hk hsmall

private theorem filtered_rows :
    seventeenRows.filter (fun p => decide (p ∉ excludedRows)) = twelveRows := by
  rfl

private theorem prune_support (u q9 q10 k : Nat)
    (h : SeventeenSupport u q9 q10 k)
    (hn : (u, q9, q10, k) ∉ excludedRows) : TwelveSupport u q9 q10 k := by
  have hm : (u, q9, q10, k) ∈
      seventeenRows.filter (fun p => decide (p ∉ excludedRows)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true_eq.mpr hn⟩
  rw [filtered_rows] at hm
  exact hm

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

theorem actual196_0001000_ten_eight_seventeen_twelve_support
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
      columnSum d L 11 ≤ columnSum d L 10 + 1) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenQOneTwoSupport.actual196_0001000_ten_eight_seventeen_q_one_two_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  have hIncoming := actual_incoming_bounds
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
    hUfour hUfive hUseven hUeight hUnine
  have hL12 : 12 ≤ L := Nat.le_trans (by decide : 12 ≤ 17) hIncoming.1
  have hi11 : 11 < L := Nat.lt_of_lt_of_le (by decide : 11 < 17) hIncoming.1
  have hU : Admissible L (columnSum d L) :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
  have hT : Admissible L (T (columnSum d L) L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next (columnSum d L) L hU
  have hR : Admissible L (R (columnSum d L) L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T (columnSum d L) L) L hT
  have hQA : Admissible L (Q (columnSum d L) L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R (columnSum d L) L) L hR
  have hSeventeen :=
    OuterElevenTenEightFourNineSeventeen.actual196_0001000_ten_eight_four_nine_seventeen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨_hU10, hcut, _hQ6, _hQ9lo, _hQ9hi⟩ := hSeventeen
  have hFuture := actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
  have hsmall11 := hFuture.2 11 (Nat.lt_trans hi11 (Nat.lt_succ_self L))
  have hNot := physical_not_excluded (columnSum d L) L hU hT hR hQA hL12
    hcU hcT hcR hg hFuture.1 h0 h1 hIncoming.2.1 hUseven hUeight hUnine
    hcut hOld.2.2.1 hIncoming.2.2.1 hIncoming.2.2.2 hsmall11
  have hTwelve := prune_support (columnSum d L 10) (Q (columnSum d L) L 9)
    (Q (columnSum d L) L 10) (carry (Q (columnSum d L) L) (L - 10))
    hOld.2.1 hNot
  exact ⟨hOld, hTwelve, hIncoming.2.2⟩

#print axioms actual196_0001000_ten_eight_seventeen_twelve_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport
