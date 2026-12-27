import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport

/-!
SOURCE_ONLY_UNCOMPILED.
A symbolic refinement of the accepted SAME-history thirty-three-row endpoint.
The original seventeen binders, fourteen premises and five branch implications
are retained. The new argument joins the two actual nongrowth rows following
the growing row; it does not rerun a finite history model or assert reachability.
The imported accepted endpoint supplies the old list, not a new assumption.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwentySupport

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

/-- Coordinates remain U10, Q9, Q10, and the SAME reflected Q cut at L-10. -/
def twentyRows : List (Nat × Nat × Nat × Nat) :=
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
    (14, 2, 0, 0),
    (17, 4, 5, 0),
    (17, 4, 9, 1),
    (18, 4, 14, 1)
  ]

def TwentySupport (u q9 q10 k : Nat) : Prop :=
  (u, q9, q10, k) ∈ twentyRows ∧ u ≠ 15 ∧
    (u = 17 → q9 = 4 → q10 = 9 → k = 1)

/-- Two neighboring positions and four reflected carries in the SAME B,C,D. -/
def NinePlateau (B : Nat → Nat) (W : Nat) : Prop :=
  (B 10 = 9 ∨ B 10 = 14) ∧
  carry B (W - 10) = 1 ∧
  carry (nextColumns B W) (W - 10) = 1 ∧
  carry B (W - 11) = 1 ∧
  carry (nextColumns B W) (W - 11) = 1 ∧
  nextColumns B W 9 = 9 ∧
  nextColumns B W 10 = 9 ∧
  nextColumns (nextColumns B W) W 9 = 9 ∧
  nextColumns (nextColumns B W) W 10 = 9

private def allowedRow (p : Nat × Nat × Nat × Nat) : Bool :=
  decide (p.2.1 ≠ 4 ∨
    p.2.2.1 % 10 + p.2.1 + p.2.2.2 = 9 ∨
    14 ≤ p.2.2.1 % 10 + p.2.1 + p.2.2.2)

/-- A closed filter of the already-proved literal list, not a new history model. -/
private theorem filtered_rows :
    OuterElevenTenEightSeventeenEleventhSupport.eleventhRows.filter allowedRow =
      twentyRows := by
  rfl

private theorem old_rows_bounded :
    OuterElevenTenEightSeventeenEleventhSupport.eleventhRows.all
      (fun p => decide (p.2.2.1 % 10 + p.2.1 + p.2.2.2 ≤ 14)) = true := by
  rfl

private theorem old_support_bounded (u q9 q10 k : Nat)
    (h : OuterElevenTenEightSeventeenEleventhSupport.SeventeenEleventhSupport u q9 q10 k) :
    q10 % 10 + q9 + k ≤ 14 := by
  have hb : decide (q10 % 10 + q9 + k ≤ 14) = true :=
    (List.all_eq_true.mp old_rows_bounded) (u, q9, q10, k) h.1
  exact of_decide_eq_true hb

private theorem refine_support (u q9 q10 k : Nat)
    (h : OuterElevenTenEightSeventeenEleventhSupport.SeventeenEleventhSupport u q9 q10 k)
    (hnext : q9 = 4 → q10 % 10 + q9 + k = 9 ∨ 14 ≤ q10 % 10 + q9 + k) :
    TwentySupport u q9 q10 k := by
  have ha : allowedRow (u, q9, q10, k) = true := by
    unfold allowedRow
    apply decide_eq_true_eq.mpr
    by_cases hq : q9 = 4
    · exact Or.inr (hnext hq)
    · exact Or.inl hq
  have hm : (u, q9, q10, k) ∈
      OuterElevenTenEightSeventeenEleventhSupport.eleventhRows.filter allowedRow :=
    List.mem_filter.mpr ⟨h.1, ha⟩
  rw [filtered_rows] at hm
  exact ⟨hm, h.2.1, h.2.2⟩

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by
  omega

private theorem small_bit_zero (q k : Nat) (hq : q ≤ 4) (hk : k ≤ 1) :
    (q + k) / 10 = 0 := by
  omega

private theorem ten_bit_one (b : Nat) (hb : b ≤ 1) :
    (10 + b + 1) / 10 = 1 := by
  omega

private theorem ten_width_cases (L : Nat) (hL : 10 ≤ L) : L = 10 ∨ 11 ≤ L := by
  omega

private theorem seven_index (t : Nat) :
    t + 7 = ((((((t + 1) + 1) + 1) + 1) + 1) + 1) + 1 := by
  omega

/-- With zero low carries, a small second output forces both reflected cuts. -/
private theorem four_small_forces
    (p c y z : Nat) (hp : p ≤ 1) (hc : c ≤ 1)
    (hy : y = (4 + 0) % 10 + (4 + p) % 10)
    (hz : z = (y + 0) % 10 + (y + c) % 10)
    (hsmall : z ≤ 9) :
    p = 1 ∧ c = 1 ∧ y = 9 ∧ z = 9 := by
  subst y
  subst z
  rcases bit_cases p hp with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals omega

/-- Fixed quotients keep the scalar proof separate from the complete row context. -/
private theorem two_high_cuts_force
    (x a b y : Nat) (hx : x ≤ 14) (ha : a ≤ 1) (hb : b ≤ 1)
    (hX : (x + a) / 10 = 1)
    (hy : y = x % 10 + (x + a) % 10)
    (hY : (y + b) / 10 = 1) :
    (x = 9 ∨ x = 14) ∧ a = 1 ∧ b = 1 ∧ y = 9 := by
  have hcase : x = 9 ∨ 10 ≤ x := by omega
  rcases hcase with h9 | hten
  · subst x
    have ha1 : a = 1 := by omega
    subst a
    have hy9 : y = 9 := by omega
    subst y
    have hb1 : b = 1 := by omega
    exact ⟨Or.inl rfl, rfl, hb1, rfl⟩
  · have hxdiv : x / 10 = 1 := by omega
    have hxrem : x % 10 = x - 10 := by omega
    have harem : (x + a) % 10 = x + a - 10 := by omega
    rw [hxrem, harem] at hy
    have hx14 : x = 14 := by omega
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    have hy9 : y = 9 := by omega
    exact ⟨Or.inr hx14, ha1, hb1, hy9⟩


/-- Every carry and emission belongs to the same complete symmetric B,C,D. -/
private theorem same_zero_four_plateau
    (B : Nat → Nat) (W : Nat) (hB : Admissible W B) (hW : 11 ≤ W)
    (hcB : carry B W = 0) (hcC : carry (nextColumns B W) W = 0)
    (hB8 : B 8 = 0) (hB9 : B 9 = 4) (hB10 : B 10 ≤ 14)
    (hsmall : nextColumns (nextColumns B W) W 9 ≤ 9) :
    NinePlateau B W := by
  let C := nextColumns B W
  let D := nextColumns C W
  have hC : Admissible W C := by
    simpa only [C, nextWidth, hcB, if_true] using
      NormalizationBridge.admissible_next B W hB
  have hi8 : 8 < W := Nat.lt_of_lt_of_le (by decide : 8 < 11) hW
  have hi9 : 9 < W := Nat.lt_of_lt_of_le (by decide : 9 < 11) hW
  have hi10 : 10 < W := Nat.lt_of_lt_of_le (by decide : 10 < 11) hW
  have hb8 : carry B 8 ≤ 1 :=
    carry_bounded B W hB.2.2.1 8 (Nat.le_of_lt hi8)
  have hb9h : carry B (W - 9) ≤ 1 :=
    carry_bounded B W hB.2.2.1 (W - 9) (Nat.sub_le W 9)
  have hb10h : carry B (W - 10) ≤ 1 :=
    carry_bounded B W hB.2.2.1 (W - 10) (Nat.sub_le W 10)
  have hb11h : carry B (W - 11) ≤ 1 :=
    carry_bounded B W hB.2.2.1 (W - 11) (Nat.sub_le W 11)
  have hc8 : carry C 8 ≤ 1 :=
    carry_bounded C W hC.2.2.1 8 (Nat.le_of_lt hi8)
  have hc10h : carry C (W - 10) ≤ 1 :=
    carry_bounded C W hC.2.2.1 (W - 10) (Nat.sub_le W 10)
  have hc11h : carry C (W - 11) ≤ 1 :=
    carry_bounded C W hC.2.2.1 (W - 11) (Nat.sub_le W 11)
  have hBLow9 : carry B 9 = 0 := by
    change (B 8 + carry B 8) / 10 = 0
    rw [hB8]
    omega
  have hBLow10 : carry B 10 = 0 := by
    change (B 9 + carry B 9) / 10 = 0
    rw [hB9, hBLow9]
  have hC8 : C 8 ≤ 2 := by
    have he : C 8 = (B 8 + carry B 8) % 10 +
        (B 8 + carry B (W - 9)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B W 8 hi8 hB.2.2.2.1 hcB
    rw [hB8, Nat.zero_add, Nat.zero_add] at he
    have hl : carry B 8 % 10 = carry B 8 :=
      Nat.mod_eq_of_lt (by omega)
    have hh : carry B (W - 9) % 10 = carry B (W - 9) :=
      Nat.mod_eq_of_lt (by omega)
    rw [hl, hh] at he
    omega
  have hCLow9 : carry C 9 = 0 := by
    change (C 8 + carry C 8) / 10 = 0
    omega
  have hC9 : C 9 = (4 + 0) % 10 + (4 + carry B (W - 10)) % 10 := by
    have he : C 9 = (B 9 + carry B 9) % 10 +
        (B 9 + carry B (W - 10)) % 10 := by
      simpa only [C, Nat.sub_sub] using
        folded_emission_no_overflow B W 9 hi9 hB.2.2.2.1 hcB
    rw [hB9, hBLow9] at he
    exact he
  have hD9 : D 9 = (C 9 + 0) % 10 + (C 9 + carry C (W - 10)) % 10 := by
    have he : D 9 = (C 9 + carry C 9) % 10 +
        (C 9 + carry C (W - 10)) % 10 := by
      simpa only [D, Nat.sub_sub] using
        folded_emission_no_overflow C W 9 hi9 hC.2.2.2.1 hcC
    rw [hCLow9] at he
    exact he
  obtain ⟨hBp, hCp, hC9eq, hD9eq⟩ :=
    four_small_forces (carry B (W - 10)) (carry C (W - 10)) (C 9) (D 9)
      hb10h hc10h hC9 hD9 hsmall
  have hBHigh10 : carry B (W - 10) =
      (B 10 + carry B (W - 11)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition B W 10 hi10 hB.2.2.2.1).2
  have hC10 : C 10 = B 10 % 10 + (B 10 + carry B (W - 11)) % 10 := by
    simpa only [C, Nat.sub_sub, hBLow10, Nat.add_zero] using
      folded_emission_no_overflow B W 10 hi10 hB.2.2.2.1 hcB
  have hCHigh10 : carry C (W - 10) =
      (C 10 + carry C (W - 11)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition C W 10 hi10 hC.2.2.2.1).2
  obtain ⟨hx, hBa, hCb, hC10eq⟩ :=
    two_high_cuts_force (B 10) (carry B (W - 11)) (carry C (W - 11)) (C 10)
      hB10 hb11h hc11h (hBHigh10.symm.trans hBp) hC10 (hCHigh10.symm.trans hCp)
  have hCLow10 : carry C 10 = 0 := by
    change (C 9 + carry C 9) / 10 = 0
    rw [hC9eq, hCLow9]
  have hD10eq : D 10 = 9 := by
    have he : D 10 = (C 10 + carry C 10) % 10 +
        (C 10 + carry C (W - 11)) % 10 := by
      simpa only [D, Nat.sub_sub] using
        folded_emission_no_overflow C W 10 hi10 hC.2.2.2.1 hcC
    rw [hC10eq, hCLow10, hCb] at he
    exact he
  exact ⟨hx, hBp, hCp, hBa, hCb, hC9eq, hC10eq, hD9eq, hD10eq⟩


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

private def tRow : Ten := ⟨2, 15, 11, 1, 9, 17, 6, 9, 9, 15⟩
private def rRow (b : Nat) : Ten := ⟨5, 11, 3, 4, 9, 14, 14, 9, 9, 10 + b⟩
private def qRow (b c : Nat) : Ten := ⟨11, 2, 7, 9, 9, 9, 10, 0, 0, 1 + 2 * b + c⟩

private theorem t_step : ngTen (seedTen 4 9 17) 1 = tRow := by
  rfl

private theorem r_step (b : Nat) (hb : b ≤ 1) : ngTen tRow b = rRow b := by
  rcases bit_cases b hb with rfl | rfl <;> rfl

private theorem q_step (b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1) :
    ngTen (rRow b) c = qRow b c := by
  rcases bit_cases b hb with rfl | rfl
  all_goals rcases bit_cases c hc with rfl | rfl
  all_goals rfl

private theorem lowTen_successor (q : Nat → Nat) :
    carry q 10 = ((readTen q).c9 + (lowTen (readTen q)).c9) / 10 := by
  rfl

/-- Exact staged row equalities from the supplied U,T,R,Q, sharing both cuts. -/
private theorem physical_prefix_rows
    (U : Nat → Nat) (L : Nat)
    (hU : Admissible L U) (hL : 11 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0)
    (hSeed : readTen U = seedTen 4 9 17)
    (hCut : carry U (L - 10) = 1) :
    readTen (T U L) = tRow ∧
    readTen (R U L) = rRow (carry (T U L) (L - 10)) ∧
    readTen (Q U L) = qRow (carry (T U L) (L - 10))
      (carry (R U L) (L - 10)) := by
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hLten : 10 ≤ L := Nat.le_trans (by decide : 10 ≤ 11) hL
  have hTb : carry (T U L) (L - 10) ≤ 1 :=
    carry_bounded (T U L) L hT.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hRc : carry (R U L) (L - 10) ≤ 1 :=
    carry_bounded (R U L) L hR.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hTmodel := ngTen_actual U L hLten hU.2.2.2.1 hcU
  change readTen (T U L) = ngTen (readTen U) (carry U (L - 10)) at hTmodel
  rw [hSeed, hCut] at hTmodel
  have hTrow : readTen (T U L) = tRow := hTmodel.trans t_step
  have hRmodel := ngTen_actual (T U L) L hLten hT.2.2.2.1 hcT
  change readTen (R U L) = ngTen (readTen (T U L))
    (carry (T U L) (L - 10)) at hRmodel
  rw [hTrow] at hRmodel
  have hRrow : readTen (R U L) = rRow (carry (T U L) (L - 10)) :=
    hRmodel.trans (r_step _ hTb)
  have hQmodel := ngTen_actual (R U L) L hLten hR.2.2.2.1 hcR
  change readTen (Q U L) = ngTen (readTen (R U L))
    (carry (R U L) (L - 10)) at hQmodel
  rw [hRrow] at hQmodel
  have hQrow : readTen (Q U L) =
      qRow (carry (T U L) (L - 10)) (carry (R U L) (L - 10)) :=
    hQmodel.trans (q_step _ _ hTb hRc)
  exact ⟨hTrow, hRrow, hQrow⟩

/-- The three relevant growing emissions are tied to the SAME U,T,R,Q. -/
private theorem physical_grown_forms
    (U : Nat → Nat) (L : Nat) (hU : Admissible L U) (hL : 11 ≤ L)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hg : carry (Q U L) L = 1)
    (hSeed : readTen U = seedTen 4 9 17)
    (hCut : carry U (L - 10) = 1)
    (hQhi : Q U L 9 ≤ 4) :
    nextColumns (Q U L) L 8 = 0 ∧
    nextColumns (Q U L) L 9 = Q U L 9 ∧
    nextColumns (Q U L) L 10 =
      Q U L 10 % 10 + Q U L 9 + carry (Q U L) (L - 10) := by
  have hi7 : 7 < L := Nat.lt_of_lt_of_le (by decide : 7 < 11) hL
  have hi8 : 8 < L := Nat.lt_of_lt_of_le (by decide : 8 < 11) hL
  have hi9 : 9 < L := Nat.lt_of_lt_of_le (by decide : 9 < 11) hL
  have hi10 : 10 < L := Nat.lt_of_lt_of_le (by decide : 10 < 11) hL
  have hT : Admissible L (T U L) := by
    simpa only [T, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next U L hU
  have hR : Admissible L (R U L) := by
    simpa only [R, nextWidth, hcT, if_true] using
      NormalizationBridge.admissible_next (T U L) L hT
  have hQ : Admissible L (Q U L) := by
    simpa only [Q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next (R U L) L hR
  obtain ⟨hTrow, hRrow, hQrow⟩ :=
    physical_prefix_rows U L hU hL hcU hcT hcR hSeed hCut
  have hQcutBound : carry (Q U L) (L - 10) ≤ 1 :=
    carry_bounded (Q U L) L hQ.2.2.1 (L - 10) (Nat.sub_le L 10)
  have hQLow8 : carry (Q U L) 8 = 0 := by
    have h := congrArg Ten.c8 (lowTen_actual (Q U L))
    rw [hQrow] at h
    dsimp only [qRow, lowTen] at h
    exact h.symm
  have hQLow9 : carry (Q U L) 9 = 0 := by
    have h := congrArg Ten.c9 (lowTen_actual (Q U L))
    rw [hQrow] at h
    dsimp only [qRow, lowTen] at h
    exact h.symm
  have hQLow10 : carry (Q U L) 10 = 0 := by
    change (Q U L 9 + carry (Q U L) 9) / 10 = 0
    rw [hQLow9]
    exact small_bit_zero _ 0 hQhi (by decide)
  have hQ7 : Q U L 7 = 0 := congrArg Ten.c7 hQrow
  have hQ8 : Q U L 8 = 0 := congrArg Ten.c8 hQrow
  have hQHigh9 : carry (Q U L) (L - 9) = 0 := by
    have h : carry (Q U L) (L - 9) =
        (Q U L 9 + carry (Q U L) (L - 10)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition (Q U L) L 9 hi9 hQ.2.2.2.1).2
    exact h.trans (small_bit_zero _ _ hQhi hQcutBound)
  have hQHigh8 : carry (Q U L) (L - 8) = 0 := by
    have h : carry (Q U L) (L - 8) =
        (Q U L 8 + carry (Q U L) (L - 9)) / 10 := by
      simpa only [Nat.sub_sub] using
        (folded_carry_transition (Q U L) L 8 hi8 hQ.2.2.2.1).2
    rw [hQ8, hQHigh9] at h
    exact h
  have hQDelay7 : extended (Q U L) L (L - 8) = 0 := by
    have h := folded_delay_update (Q U L) L 7 hi7 hQ.2.2.2.1
    simpa only [Nat.sub_sub, hQ7, hQHigh8] using h
  have hQDelay8 : extended (Q U L) L (L - 9) = 0 := by
    have h := folded_delay_update (Q U L) L 8 hi8 hQ.2.2.2.1
    simpa only [Nat.sub_sub, hQ8, hQHigh9] using h
  have hQDelay9 : extended (Q U L) L (L - 10) =
      (Q U L 9 + carry (Q U L) (L - 10)) % 10 := by
    simpa only [Nat.sub_sub] using
      folded_delay_update (Q U L) L 9 hi9 hQ.2.2.2.1
  have hB8 : nextColumns (Q U L) L 8 = 0 := by
    have h := folded_emission_overflow (Q U L) L 8 hi8 hg
    simpa only [hQ8, hQLow8, hQDelay7] using h
  have hB9 : nextColumns (Q U L) L 9 = Q U L 9 := by
    have h := folded_emission_overflow (Q U L) L 9 hi9 hg
    rw [hQLow9, hQDelay8, Nat.add_zero, Nat.add_zero,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hQhi (by decide : 4 < 10))] at h
    exact h
  have hB10 : nextColumns (Q U L) L 10 =
      Q U L 10 % 10 + (Q U L 9 + carry (Q U L) (L - 10)) % 10 := by
    have h := folded_emission_overflow (Q U L) L 10 hi10 hg
    simpa only [hQLow10, Nat.add_zero, hQDelay9] using h
  have hmod : (Q U L 9 + carry (Q U L) (L - 10)) % 10 =
      Q U L 9 + carry (Q U L) (L - 10) :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hB10
  exact ⟨hB8, hB9, by simpa only [Nat.add_assoc] using hB10⟩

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

theorem actual196_0001000_ten_eight_seventeen_twenty_support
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
    TwentySupport (columnSum d L 10)
      (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
      (carry (Q (columnSum d L) L) (L - 10)) ∧
    (Q (columnSum d L) L 9 = 4 →
      NinePlateau (nextColumns (Q (columnSum d L) L) L) (L + 1)) := by
  intro hUfour hUfive hUseven hUeight hUnine
  have hOld :=
    OuterElevenTenEightSeventeenEleventhSupport.actual196_0001000_ten_eight_seventeen_eleventh_support
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  have hSeventeen :=
    OuterElevenTenEightFourNineSeventeen.actual196_0001000_ten_eight_four_nine_seventeen
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
      hUfour hUfive hUseven hUeight hUnine
  obtain ⟨hU10, hCut, _hQsix, hQlo, hQhi⟩ := hSeventeen
  have hContinuation :=
    OuterElevenTenNinthEightContinuation.actual196_0001000_ten_ninth_eight_continuation
      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree
  rcases hContinuation with hsmall | ⟨_hUfour, _hLeight, _hUsixBound, hCases⟩
  · exact False.elim ((by decide : ¬ (9 : Nat) ≤ 8)
      (by simpa only [hUfour] using hsmall))
  · rcases hCases with hEight | hNine
    · obtain ⟨_hUfive, hUsix, _hAzero, _hBzero, _hCone, _hDone,
        _hQthree, _hQfour, _hQfive, _hQlarge, hLten, _hNextCases,
        _a, _p, _V, _W, _ha, _hp, _hVeight, _hWV, _hLW, _hGrowA, _hGrowP,
        _hAP, _hPU, _hGrand, _hPred, _hPcut⟩ := hEight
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
      have hLeleven : 11 ≤ L := by
        rcases ten_width_cases L hLten with hLeq | hLeq
        · have hIndex : L - 1 - 0 = 9 := by rw [hLeq]
          have hs := hU.2.2.2.1 0
            (Nat.lt_of_lt_of_le (by decide : 0 < 10) hLten)
          rw [hIndex, hUzero, hUnine] at hs
          exact False.elim ((by decide : (1 : Nat) ≠ 17) hs)
        · exact hLeq
      have hSeed : readTen (columnSum d L) = seedTen 4 9 17 := by
        apply ten_ext <;> simp only [readTen, seedTen,
          hUzero, hUone, hUtwo, hUthree, hUfour, hUfive,
          hUsix, hUseven, hUeight, hUnine]
      obtain ⟨hB8, hB9, hB10⟩ :=
        physical_grown_forms (columnSum d L) L hU hLeleven hcU hcT hcR hg
          hSeed hCut hQhi
      have hB10bound : nextColumns (Q (columnSum d L) L) L 10 ≤ 14 := by
        rw [hB10]
        exact old_support_bounded _ _ _ _ hOld
      obtain ⟨hB, hSmall⟩ :=
        actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal
      have hPlateau : Q (columnSum d L) L 9 = 4 →
          NinePlateau (nextColumns (Q (columnSum d L) L) L) (L + 1) := by
        intro hQfour
        exact same_zero_four_plateau
          (nextColumns (Q (columnSum d L) L) L) (L + 1) hB
          (Nat.le_trans hLeleven (Nat.le_succ L)) h0 h1 hB8
          (hB9.trans hQfour) hB10bound
          (hSmall 9 (Nat.lt_trans
            (Nat.lt_of_lt_of_le (by decide : 9 < 11) hLeleven)
            (Nat.lt_succ_self L)))
      have hTwenty : TwentySupport (columnSum d L 10)
          (Q (columnSum d L) L 9) (Q (columnSum d L) L 10)
          (carry (Q (columnSum d L) L) (L - 10)) := by
        apply refine_support _ _ _ _ hOld
        intro hQfour
        rcases (hPlateau hQfour).1 with hnine | hfourteen
        · exact Or.inl (hB10.symm.trans hnine)
        · exact Or.inr (by
            simpa only [hB10.symm, hfourteen] using (Nat.le_refl 14))
      exact ⟨hTwenty, hPlateau⟩
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)

#print axioms actual196_0001000_ten_eight_seventeen_twenty_support

end P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwentySupport
