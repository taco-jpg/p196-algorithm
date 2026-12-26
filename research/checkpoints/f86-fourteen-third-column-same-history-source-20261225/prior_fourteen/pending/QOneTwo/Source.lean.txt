import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport

/-!
SOURCE_ONLY_UNCOMPILED.
A SAME-predecessor growth bound excludes Q9 = 4 from the Eight17 branch.
The original seventeen binders, fourteen premises and five conclusion
implications are unchanged. Every original Nineteen and QFour conclusion
is retained. The seventeen surviving rows are a structural filter of the
existing nineteen rows; no history model is run.
Twenty, Nineteen and QFour remain explicit pending source dependencies.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation
open P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- The original U10,Q9,Q10,carry Q(L-10) coordinate order. -/
def seventeenRows : List (Nat × Nat × Nat × Nat) :=
  [
    (11, 1, 9, 0),
    (11, 1, 9, 1),
    (11, 1, 15, 1),
    (11, 1, 17, 1),
    (11, 1, 18, 1),
    (11, 2, 0, 0),
    (11, 2, 2, 0),
    (12, 2, 3, 0),
    (12, 2, 4, 0),
    (12, 2, 5, 0),
    (13, 2, 11, 1),
    (13, 2, 12, 1),
    (13, 2, 13, 1),
    (13, 2, 14, 1),
    (14, 1, 9, 0),
    (14, 1, 9, 1),
    (14, 2, 0, 0)
  ]

def SeventeenSupport (u q9 q10 k : Nat) : Prop :=
  (u, q9, q10, k) ∈ seventeenRows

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
private theorem zero_reflected_growth_bound
    (P U : Nat → Nat) (W : Nat)
    (hP : Admissible W P) (hW : 12 ≤ W)
    (hg : carry P W = 1)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hP9 : P 9 = 9) (hLow9 : carry P 9 = 0)
    (hHigh10 : carry P (W - 10) = 0) :
    U 10 ≤ U 11 + 9 := by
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
  omega

/-- No independent predecessor or reflected carry is introduced. -/
private theorem same_incoming_seventeen_step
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
    U 10 ≤ U 11 + 9 := by
  have hIncoming := incoming_four_nine A P U V W hA hP hV hWV hGrowA hGrowP
    hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7 hAP hPU hU8
  obtain ⟨_hA8,hP8,_hP9lo,_hP9hi,_h9,_h14,_h16,h17,_h18⟩ := hIncoming
  obtain ⟨hP9,hPcut10⟩ := h17 hU9
  have hPLow8 : carry P 8 = 0 := by
    simp only [carry,hP0,hP1,hP2,hP3,hP4,hP5,hP6,hP7]
  have hPLow9 : carry P 9 = 0 := by
    change (P 8 + carry P 8) / 10 = 0
    rw [hP8,hPLow8]
  exact zero_reflected_growth_bound P U W hP (by omega)
    hGrowP hPU hP9 hPLow9 hPcut10

private theorem actual_incoming_bound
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
    columnSum d L 10 ≤ columnSum d L 11 + 9 := by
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
      have hIncoming := same_incoming_seventeen_step
        (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hVfifteen hWV hGrowA hGrowP
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7
        hAP hPU hUeight hUnine
      exact hIncoming
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

/-- Every already-proved QFour row contradicts the SAME incoming growth bound. -/
private theorem q_four_bound_contradiction (u x q a b c : Nat)
    (h : QFourTwelfthSupport u x q a b c) (hbound : u ≤ x + 9) : False := by
  simp only [QFourTwelfthSupport, qFourTwelfthRows, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨hu,hx,_hq,_ha,_hb,_hc⟩
  all_goals omega

/-- Structural pruning of the existing literal nineteen-row support. -/
private theorem filtered_rows :
    OuterElevenTenEightSeventeenNineteenSupport.nineteenRows.filter
      (fun p => decide (p.2.1 ≠ 4)) = seventeenRows := by
  rfl

private theorem prune_support (u q9 q10 k : Nat)
    (h : OuterElevenTenEightSeventeenNineteenSupport.NineteenSupport u q9 q10 k)
    (hnot : q9 ≠ 4) : SeventeenSupport u q9 q10 k := by
  have hm : (u,q9,q10,k) ∈
      OuterElevenTenEightSeventeenNineteenSupport.nineteenRows.filter
        (fun p => decide (p.2.1 ≠ 4)) :=
    List.mem_filter.mpr ⟨h.1, decide_eq_true_eq.mpr hnot⟩
  rw [filtered_rows] at hm
  exact hm

private theorem support_one_two (u q9 q10 k : Nat)
    (h : SeventeenSupport u q9 q10 k) : q9 = 1 ∨ q9 = 2 := by
  simp only [SeventeenSupport, seventeenRows, List.mem_cons,
    List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨_hu,hq,_hq10,_hk⟩
  all_goals omega

theorem actual196_0001000_ten_eight_seventeen_q_one_two_support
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
    (OuterElevenTenEightSeventeenNineteenSupport.NineteenSupport (columnSum d L 10)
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
    columnSum d L 10 ≤ columnSum d L 11 + 9 := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenQFourTwelfthSupport.actual196_0001000_ten_eight_seventeen_q_four_twelfth_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  have hBound := actual_incoming_bound
    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
    hUfour hUfive hUseven hUeight hUnine
  have hNotFour : Q (columnSum d L) L 9 ≠ 4 := by
    intro hFour
    have hPorts := (hOld.2 hFour).2
    exact q_four_bound_contradiction (columnSum d L 10) (columnSum d L 11)
      (Q (columnSum d L) L 11)
      (carry (columnSum d L) (L - 12))
      (carry (T (columnSum d L) L) (L - 12))
      (carry (R (columnSum d L) L) (L - 12)) hPorts hBound
  have hSeventeen := prune_support (columnSum d L 10)
    (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
    (carry (Q (columnSum d L) L) (L - 10)) hOld.1 hNotFour
  have hOneTwo := support_one_two (columnSum d L 10)
    (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
    (carry (Q (columnSum d L) L) (L - 10)) hSeventeen
  exact ⟨hOld,hSeventeen,hOneTwo,hNotFour,hBound⟩

#print axioms actual196_0001000_ten_eight_seventeen_q_one_two_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport
