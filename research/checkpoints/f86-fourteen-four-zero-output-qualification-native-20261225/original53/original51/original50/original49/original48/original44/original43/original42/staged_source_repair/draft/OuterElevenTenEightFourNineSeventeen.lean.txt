import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

/-! SOURCE_ONLY_UNCOMPILED.
New SAME-history exclusion on the Eight branch U7=4,U8=9,U9=17.
The SAME growing A -> P -> U history forces A9 in {3,12}, P10>=2 and U10>=11.
Its actual high cut is carry U (L-10)=1. Three actual nongrowing edges then
force Q6=10 and 1<=Q9<=4, excluding Q6=9 and Q9=0 on this branch.
Only accepted EightContinuation is imported. Copied transport proofs are new
source here; source-reviewed FourNineNext is not an accepted dependency.
No finite prefix is asserted to be a word or reachable actual196 state.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private structure Ten where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat
  c7 : Nat
  c8 : Nat
  c9 : Nat

private theorem ten_ext (p q : Ten)
    (h0 : p.c0 = q.c0)
    (h1 : p.c1 = q.c1)
    (h2 : p.c2 = q.c2)
    (h3 : p.c3 = q.c3)
    (h4 : p.c4 = q.c4)
    (h5 : p.c5 = q.c5)
    (h6 : p.c6 = q.c6)
    (h7 : p.c7 = q.c7)
    (h8 : p.c8 = q.c8)
    (h9 : p.c9 = q.c9) : p = q := by
  cases p
  cases q
  cases h0
  cases h1
  cases h2
  cases h3
  cases h4
  cases h5
  cases h6
  cases h7
  cases h8
  cases h9
  rfl

private def readTen (q : Nat → Nat) : Ten :=
  ⟨q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8, q 9⟩

private def seedTen (x y z : Nat) : Ten := ⟨1, 7, 15, 10, 9, 8, 3, x, y, z⟩

private def lowTen (p : Ten) : Ten :=
  let l0 := 0
  let l1 := (p.c0 + l0) / 10
  let l2 := (p.c1 + l1) / 10
  let l3 := (p.c2 + l2) / 10
  let l4 := (p.c3 + l3) / 10
  let l5 := (p.c4 + l4) / 10
  let l6 := (p.c5 + l5) / 10
  let l7 := (p.c6 + l6) / 10
  let l8 := (p.c7 + l7) / 10
  let l9 := (p.c8 + l8) / 10
  ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9⟩

private def highTen (p : Ten) (a : Nat) : Ten :=
  let h9 := (p.c9 + a) / 10
  let h8 := (p.c8 + h9) / 10
  let h7 := (p.c7 + h8) / 10
  let h6 := (p.c6 + h7) / 10
  let h5 := (p.c5 + h6) / 10
  let h4 := (p.c4 + h5) / 10
  let h3 := (p.c3 + h4) / 10
  let h2 := (p.c2 + h3) / 10
  let h1 := (p.c1 + h2) / 10
  let h0 := (p.c0 + h1) / 10
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private def ngTen (p : Ten) (a : Nat) : Ten :=
  let l := lowTen p
  let h := highTen p a
  ⟨(p.c0 + l.c0) % 10 + (p.c0 + h.c1) % 10,
    (p.c1 + l.c1) % 10 + (p.c1 + h.c2) % 10,
    (p.c2 + l.c2) % 10 + (p.c2 + h.c3) % 10,
    (p.c3 + l.c3) % 10 + (p.c3 + h.c4) % 10,
    (p.c4 + l.c4) % 10 + (p.c4 + h.c5) % 10,
    (p.c5 + l.c5) % 10 + (p.c5 + h.c6) % 10,
    (p.c6 + l.c6) % 10 + (p.c6 + h.c7) % 10,
    (p.c7 + l.c7) % 10 + (p.c7 + h.c8) % 10,
    (p.c8 + l.c8) % 10 + (p.c8 + h.c9) % 10,
    (p.c9 + l.c9) % 10 + (p.c9 + a) % 10⟩

private def qModel (z a b c : Nat) : Ten :=
  ngTen (ngTen (ngTen (seedTen 4 9 z) a) b) c

private theorem lowTen_actual (q : Nat → Nat) :
    lowTen (readTen q) =
      ⟨carry q 0, carry q 1, carry q 2, carry q 3, carry q 4, carry q 5, carry q 6, carry q 7, carry q 8, carry q 9⟩ := by
  rfl

private theorem highTen_actual (q : Nat → Nat) (L : Nat)
    (hL : 10 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    highTen (readTen q) (carry q (L - 10)) =
      ⟨carry q L, carry q (L - 1), carry q (L - 2), carry q (L - 3), carry q (L - 4), carry q (L - 5), carry q (L - 6), carry q (L - 7), carry q (L - 8), carry q (L - 9)⟩ := by
  have h0 : carry q L =
      (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 10) hL) hs).2
  have h1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 10) hL) hs).2
  have h2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 10) hL) hs).2
  have h3 : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 10) hL) hs).2
  have h4 : carry q (L - 4) =
      (q 4 + carry q (L - 5)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 10) hL) hs).2
  have h5 : carry q (L - 5) =
      (q 5 + carry q (L - 6)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 10) hL) hs).2
  have h6 : carry q (L - 6) =
      (q 6 + carry q (L - 7)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 10) hL) hs).2
  have h7 : carry q (L - 7) =
      (q 7 + carry q (L - 8)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 10) hL) hs).2
  have h8 : carry q (L - 8) =
      (q 8 + carry q (L - 9)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 8
        (Nat.lt_of_lt_of_le (by decide : 8 < 10) hL) hs).2
  have h9 : carry q (L - 9) =
      (q 9 + carry q (L - 10)) / 10 := by
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      (folded_carry_transition q L 9
        (Nat.lt_of_lt_of_le (by decide : 9 < 10) hL) hs).2
  apply ten_ext <;> simp only [highTen, readTen, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem ngTen_actual (q : Nat → Nat) (L : Nat)
    (hL : 10 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hc : carry q L = 0) :
    readTen (nextColumns q L) = ngTen (readTen q) (carry q (L - 10)) := by
  have hl := lowTen_actual q
  have hh := highTen_actual q L hL hs
  apply ten_ext
  · change nextColumns q L 0 =
      (q 0 + (lowTen (readTen q)).c0) % 10 +
      (q 0 + (highTen (readTen q) (carry q (L - 10))).c1) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 0
        (Nat.lt_of_lt_of_le (by decide : 0 < 10) hL) hs hc
  · change nextColumns q L 1 =
      (q 1 + (lowTen (readTen q)).c1) % 10 +
      (q 1 + (highTen (readTen q) (carry q (L - 10))).c2) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 1
        (Nat.lt_of_lt_of_le (by decide : 1 < 10) hL) hs hc
  · change nextColumns q L 2 =
      (q 2 + (lowTen (readTen q)).c2) % 10 +
      (q 2 + (highTen (readTen q) (carry q (L - 10))).c3) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 2
        (Nat.lt_of_lt_of_le (by decide : 2 < 10) hL) hs hc
  · change nextColumns q L 3 =
      (q 3 + (lowTen (readTen q)).c3) % 10 +
      (q 3 + (highTen (readTen q) (carry q (L - 10))).c4) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 3
        (Nat.lt_of_lt_of_le (by decide : 3 < 10) hL) hs hc
  · change nextColumns q L 4 =
      (q 4 + (lowTen (readTen q)).c4) % 10 +
      (q 4 + (highTen (readTen q) (carry q (L - 10))).c5) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 4
        (Nat.lt_of_lt_of_le (by decide : 4 < 10) hL) hs hc
  · change nextColumns q L 5 =
      (q 5 + (lowTen (readTen q)).c5) % 10 +
      (q 5 + (highTen (readTen q) (carry q (L - 10))).c6) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 5
        (Nat.lt_of_lt_of_le (by decide : 5 < 10) hL) hs hc
  · change nextColumns q L 6 =
      (q 6 + (lowTen (readTen q)).c6) % 10 +
      (q 6 + (highTen (readTen q) (carry q (L - 10))).c7) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 6
        (Nat.lt_of_lt_of_le (by decide : 6 < 10) hL) hs hc
  · change nextColumns q L 7 =
      (q 7 + (lowTen (readTen q)).c7) % 10 +
      (q 7 + (highTen (readTen q) (carry q (L - 10))).c8) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 7
        (Nat.lt_of_lt_of_le (by decide : 7 < 10) hL) hs hc
  · change nextColumns q L 8 =
      (q 8 + (lowTen (readTen q)).c8) % 10 +
      (q 8 + (highTen (readTen q) (carry q (L - 10))).c9) % 10
    rw [hl, hh]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 8
        (Nat.lt_of_lt_of_le (by decide : 8 < 10) hL) hs hc
  · change nextColumns q L 9 =
      (q 9 + (lowTen (readTen q)).c9) % 10 +
      (q 9 + carry q (L - 10)) % 10
    rw [hl]
    simpa only [Nat.sub_sub, Nat.sub_zero] using
      folded_emission_no_overflow q L 9
        (Nat.lt_of_lt_of_le (by decide : 9 < 10) hL) hs hc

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

private theorem grand_ninth_from_nine (x z b : Nat)
    (hx : x = 6 ∨ x = 15) (hz : z ≤ 18) (hb : b ≤ 1)
    (he : 9 = (z + (x + 1) / 10) % 10 + (x + (z + b) / 10) % 10) :
    z = 3 ∨ z = 12 := by
  have hzc : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨
      z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨
      z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 ∨ z = 16 ∨ z = 17 ∨ z = 18 := by omega
  have hbc : b = 0 ∨ b = 1 := by omega
  rcases hx with rfl | rfl <;>
    rcases hzc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hbc with rfl | rfl <;> simp_all

private theorem delayed_three_twelve_lower (z b : Nat)
    (hz : z = 3 ∨ z = 12) (hb : b ≤ 1) :
    2 ≤ (z + b) % 10 := by
  rcases hz with rfl | rfl <;> omega

private theorem zero_high_cut_lower (p b u : Nat)
    (hp : 2 ≤ p) (hcut : 0 = (p + b) / 10)
    (he : u = p % 10 + 9) : 11 ≤ u := by
  omega

private theorem high_cut_one (z b : Nat)
    (hz0 : 11 ≤ z) (hz1 : z ≤ 18) (hb : b ≤ 1) :
    (z + b) / 10 = 1 := by
  omega

/-- The lower bound uses the SAME A -> P -> U edges, not independent row witnesses. -/
private theorem same_incoming_seventeen_lower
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
    (A 9 = 3 ∨ A 9 = 12) ∧ 2 ≤ P 10 ∧ 11 ≤ U 10 := by
  have hIncoming := incoming_four_nine A P U V W hA hP hV hWV hGrowA hGrowP
    hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7 hAP hPU hU8
  obtain ⟨hA8,hP8,_hP9lo,_hP9hi,_h9,_h14,_h16,h17,_h18⟩ := hIncoming
  obtain ⟨hP9,hPcut10⟩ := h17 hU9
  have hi8A : 8 < V := by omega
  have hi9A : 9 < V := by omega
  have hi10A : 10 < V := by omega
  have hi9P : 9 < W := by omega
  have hi10P : 10 < W := by omega
  have hALow8 : carry A 8 = 1 := by
    simp only [carry,hA0,hA1,hA2,hA3,hA4,hA5,hA6,hA7]
  have hALow9 : carry A 9 = (A 8 + 1) / 10 := by
    change (A 8 + carry A 8) / 10 = (A 8 + 1) / 10
    rw [hALow8]
  have hABit10 : carry A (V - 10) ≤ 1 :=
    carry_bounded A V hA.2.2.1 (V - 10) (Nat.sub_le V 10)
  have hAHigh9 : carry A (V - 9) = (A 9 + carry A (V - 10)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition A V 9 hi9A hA.2.2.2.1).2
  have hADelay8 : extended A V (V - 9) = (A 8 + carry A (V - 9)) % 10 := by
    simpa only [Nat.sub_sub] using folded_delay_update A V 8 hi8A hA.2.2.2.1
  have hPEmit9 := folded_emission_overflow A V 9 hi9A hGrowA
  rw [hAP 9 (by omega),hP9,hALow9,hADelay8,hAHigh9] at hPEmit9
  have hA9 : A 9 = 3 ∨ A 9 = 12 :=
    grand_ninth_from_nine (A 8) (A 9) (carry A (V - 10))
      hA8 (hA.2.2.1 9 hi9A) hABit10 hPEmit9
  have hADelay9 : extended A V (V - 10) = (A 9 + carry A (V - 10)) % 10 := by
    simpa only [Nat.sub_sub] using folded_delay_update A V 9 hi9A hA.2.2.2.1
  have hPEmit10 := folded_emission_overflow A V 10 hi10A hGrowA
  rw [hAP 10 (by omega),hADelay9] at hPEmit10
  have hDelayLower := delayed_three_twelve_lower (A 9) (carry A (V - 10)) hA9 hABit10
  have hP10 : 2 ≤ P 10 := by
    calc
      2 ≤ (A 9 + carry A (V - 10)) % 10 := hDelayLower
      _ ≤ (A 10 + carry A 10) % 10 + (A 9 + carry A (V - 10)) % 10 := Nat.le_add_left _ _
      _ = P 10 := hPEmit10.symm
  have hPLow9 : carry P 9 = 0 := by
    simp only [carry,hP0,hP1,hP2,hP3,hP4,hP5,hP6,hP7,hP8]
  have hPLow10 : carry P 10 = 0 := by
    change (P 9 + carry P 9) / 10 = 0
    rw [hP9,hPLow9]
  have hPHigh10 : carry P (W - 10) = (P 10 + carry P (W - 11)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition P W 10 hi10P hP.2.2.2.1).2
  rw [hPcut10] at hPHigh10
  have hPDelay9 : extended P W (W - 10) = (P 9 + carry P (W - 10)) % 10 := by
    simpa only [Nat.sub_sub] using folded_delay_update P W 9 hi9P hP.2.2.2.1
  have hUEmit10 := folded_emission_overflow P W 10 hi10P hGrowP
  rw [hPU 10 (by omega),hPLow10,Nat.add_zero,hPDelay9,hP9,hPcut10] at hUEmit10
  have hU10 : 11 ≤ U 10 :=
    zero_high_cut_lower (P 10) (carry P (W - 11)) (U 10) hP10 hPHigh10 hUEmit10
  exact ⟨hA9,hP10,hU10⟩

/-- Four fixed arithmetic cases; no large implication-tree decision procedure. -/
private theorem seventeen_one_model (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    (qModel 17 1 b c).c6 = 10 ∧
      1 ≤ (qModel 17 1 b c).c9 ∧ (qModel 17 1 b c).c9 ≤ 4 := by
  have hbc : b = 0 ∨ b = 1 := by omega
  have hcc : c = 0 ∨ c = 1 := by omega
  have hT : ngTen (seedTen 4 9 17) 1 =
      (⟨2, 15, 11, 1, 9, 17, 6, 9, 9, 15⟩ : Ten) := rfl
  have hR0 : ngTen (⟨2, 15, 11, 1, 9, 17, 6, 9, 9, 15⟩ : Ten) 0 =
      (⟨5, 11, 3, 4, 9, 14, 14, 9, 9, 10⟩ : Ten) := rfl
  have hR1 : ngTen (⟨2, 15, 11, 1, 9, 17, 6, 9, 9, 15⟩ : Ten) 1 =
      (⟨5, 11, 3, 4, 9, 14, 14, 9, 9, 11⟩ : Ten) := rfl
  have hQ00 : ngTen (⟨5, 11, 3, 4, 9, 14, 14, 9, 9, 10⟩ : Ten) 0 =
      (⟨11, 2, 7, 9, 9, 9, 10, 0, 0, 1⟩ : Ten) := rfl
  have hQ01 : ngTen (⟨5, 11, 3, 4, 9, 14, 14, 9, 9, 10⟩ : Ten) 1 =
      (⟨11, 2, 7, 9, 9, 9, 10, 0, 0, 2⟩ : Ten) := rfl
  have hQ10 : ngTen (⟨5, 11, 3, 4, 9, 14, 14, 9, 9, 11⟩ : Ten) 0 =
      (⟨11, 2, 7, 9, 9, 9, 10, 0, 0, 3⟩ : Ten) := rfl
  have hQ11 : ngTen (⟨5, 11, 3, 4, 9, 14, 14, 9, 9, 11⟩ : Ten) 1 =
      (⟨11, 2, 7, 9, 9, 9, 10, 0, 0, 4⟩ : Ten) := rfl
  have hCompose (bb cc : Nat) (r q : Ten)
      (hRstep : ngTen (⟨2, 15, 11, 1, 9, 17, 6, 9, 9, 15⟩ : Ten) bb = r)
      (hQstep : ngTen r cc = q) : qModel 17 1 bb cc = q :=
    (congrArg (fun p : Ten => ngTen (ngTen p bb) cc) hT).trans
      ((congrArg (fun p : Ten => ngTen p cc) hRstep).trans hQstep)
  rcases hbc with rfl | rfl
  · rcases hcc with rfl | rfl
    · have hrow := hCompose 0 0 _ _ hR0 hQ00
      rw [hrow]
      decide
    · have hrow := hCompose 0 1 _ _ hR0 hQ01
      rw [hrow]
      decide
  · rcases hcc with rfl | rfl
    · have hrow := hCompose 1 0 _ _ hR1 hQ10
      rw [hrow]
      decide
    · have hrow := hCompose 1 1 _ _ hR1 hQ11
      rw [hrow]
      decide

private theorem physical_seventeen_cut
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 11 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0) (hcR : carry (R U L) L = 0)
    (hU0 : U 0 = 1) (hU1 : U 1 = 7) (hU2 : U 2 = 15)
    (hU3 : U 3 = 10) (hU4 : U 4 = 9) (hU5 : U 5 = 8)
    (hU6 : U 6 = 3) (hU7 : U 7 = 4) (hU8 : U 8 = 9) (hU9 : U 9 = 17)
    (hU10 : 11 ≤ U 10) :
    carry U (L - 10) = 1 ∧ Q U L 6 = 10 ∧ 1 ≤ Q U L 9 ∧ Q U L 9 ≤ 4 := by
  have hi10 : 10 < L := by omega
  have hBit11 : carry U (L - 11) ≤ 1 :=
    carry_bounded U L hU.2.2.1 (L - 11) (Nat.sub_le L 11)
  have hHigh10 : carry U (L - 10) = (U 10 + carry U (L - 11)) / 10 := by
    simpa only [Nat.sub_sub] using (folded_carry_transition U L 10 hi10 hU.2.2.2.1).2
  have hCut : carry U (L - 10) = 1 :=
    hHigh10.trans (high_cut_one (U 10) (carry U (L - 11)) hU10 (hU.2.2.1 10 hi10) hBit11)
  have hT : Admissible L (T U L) := by
    simpa only [T,nextWidth,hcU,if_true] using NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R,nextWidth,hcT,if_true] using NormalizationBridge.admissible_next (T U L) L hT
  have hLten : 10 ≤ L := by omega
  have hSeed : readTen U = seedTen 4 9 17 := by
    apply ten_ext <;> simp only [readTen,seedTen,hU0,hU1,hU2,hU3,hU4,hU5,hU6,hU7,hU8,hU9]
  have hTmodel := ngTen_actual U L hLten hU.2.2.2.1 hcU
  change readTen (T U L) = ngTen (readTen U) (carry U (L - 10)) at hTmodel
  rw [hSeed,hCut] at hTmodel
  have hRmodel := ngTen_actual (T U L) L hLten hT.2.2.2.1 hcT
  change readTen (R U L) = ngTen (readTen (T U L)) (carry (T U L) (L - 10)) at hRmodel
  rw [hTmodel] at hRmodel
  have hQmodel := ngTen_actual (R U L) L hLten hR.2.2.2.1 hcR
  change readTen (Q U L) = ngTen (readTen (R U L)) (carry (R U L) (L - 10)) at hQmodel
  rw [hRmodel] at hQmodel
  have hBbit : carry (T U L) (L - 10) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hCbit : carry (R U L) (L - 10) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hLeaf := seventeen_one_model (carry (T U L) (L - 10)) (carry (R U L) (L - 10)) hBbit hCbit
  have hOut : (readTen (Q U L)).c6 = 10 ∧
      1 ≤ (readTen (Q U L)).c9 ∧ (readTen (Q U L)).c9 ≤ 4 := by
    rw [hQmodel]
    exact hLeaf
  exact ⟨hCut, by simpa only [readTen] using hOut⟩


theorem actual196_0001000_ten_eight_four_nine_seventeen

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
      11 ≤ columnSum d L 10 ∧ carry (columnSum d L) (L - 10) = 1 ∧
      Q (columnSum d L) L 6 = 10 ∧
      1 ≤ Q (columnSum d L) L 9 ∧ Q (columnSum d L) L 9 ≤ 4 := by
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
      have hIncoming := same_incoming_seventeen_lower
        (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hVfifteen hWV hGrowA hGrowP
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7
        hAP hPU hUeight hUnine
      have hU10 : 11 ≤ columnSum d L 10 := hIncoming.2.2
      have hres := OuterElevenActual196Residual.actual196_0001000_residual
        t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal
      have hprefix : 4 ≤ L ∧ columnSum d L 0 = 1 ∧
          columnSum d L 1 = 7 ∧ columnSum d L 2 = 15 := by
        rcases hres with hzero | htwo | hnine
        · exact False.elim ((by decide : (0 : Nat) ≠ 2) (hzero.1.symm.trans hQone))
        · obtain ⟨_, hLfour, hUzero, hUone, hUtwo, _⟩ := htwo
          exact ⟨hLfour, hUzero, hUone, hUtwo⟩
        · exact False.elim ((by decide : (9 : Nat) ≠ 2) (hnine.symm.trans hQone))
      obtain ⟨_hLfour, hUzero, hUone, hUtwo⟩ := hprefix
      have hU : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
      have hLeleven : 11 ≤ L := by omega
      have hForward := physical_seventeen_cut (columnSum d L) L hU hLeleven hcU hcT hcR
        hUzero hUone hUtwo hUthree hUfour hUfive hUsix hUseven hUeight hUnine hU10
      exact ⟨hU10,hForward⟩
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

#print axioms actual196_0001000_ten_eight_four_nine_seventeen

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen
