import P196.Foundations.LychrelDigitSums

/-!
Necessary predecessor structure for prefix10,1,9,0.
The final theorem concerns seven supplied physical edges of widths at least4.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private def Cell (x l h z u : Nat) : Prop :=
  10*u ≤ x+l ∧ x+l ≤ 10*u+9 ∧
  10*h ≤ x+z ∧ x+z ≤ 10*h+9

private def Window
    (A B C D l1 l2 l3 l4 r1 r2 r3 r4 clock : Nat) : Prop :=
  0 < A ∧ A ≤ 18 ∧ B ≤ 18 ∧ C ≤ 18 ∧ D ≤ 18 ∧
  l1 ≤ 1 ∧ l2 ≤ 1 ∧ l3 ≤ 1 ∧ l4 ≤ 1 ∧
  r1 ≤ 1 ∧ r2 ≤ 1 ∧ r3 ≤ 1 ∧ r4 ≤ 1 ∧
  Cell A 0 clock r1 l1 ∧ Cell B l1 r1 r2 l2 ∧
  Cell C l2 r2 r3 l3 ∧ Cell D l3 r3 r4 l4

private def NGFrame (A B C D Y0 Y1 Y2 Y3 : Nat) : Prop :=
  ∃ l1 l2 l3 l4 r1 r2 r3 r4 : Nat,
    Window A B C D l1 l2 l3 l4 r1 r2 r3 r4 0 ∧
    Y0+10*l1 = 2*A+r1 ∧
    Y1+10*(l2+r1) = 2*B+l1+r2 ∧
    Y2+10*(l3+r2) = 2*C+l2+r3 ∧
    Y3+10*(l4+r3) = 2*D+l3+r4

private def GFrame (A B C D Y0 Y1 Y2 Y3 : Nat) : Prop :=
  ∃ l1 l2 l3 l4 r1 r2 r3 r4 : Nat,
    Window A B C D l1 l2 l3 l4 r1 r2 r3 r4 1 ∧
    Y0+10*l1 = A+1 ∧
    Y1+10*(l2+1) = B+A+l1+r1 ∧
    Y2+10*(l3+r1) = C+B+l2+r2 ∧
    Y3+10*(l4+r2) = D+C+l3+r3

private theorem quotient_interval (x u : Nat) (hu : u = x/10) :
    10*u ≤ x ∧ x ≤ 10*u+9 := by
  omega

private theorem actual_cell (a : Nat → Nat) (L i : Nat)
    (ha : Admissible L a) (hi : i < L) :
    Cell (a i) (carry a i) (carry a (L-i))
      (carry a (L-(i+1))) (carry a (i+1)) := by
  obtain ⟨hl, hh⟩ := folded_carry_transition a L i hi ha.2.2.2.1
  have hind : L-1-i = L-(i+1) := by omega
  rw [hind] at hh
  exact ⟨(quotient_interval _ _ hl).1, (quotient_interval _ _ hl).2,
    (quotient_interval _ _ hh).1, (quotient_interval _ _ hh).2⟩

private theorem actual_window (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L) :
    Window (a 0) (a 1) (a 2) (a 3)
      (carry a 1) (carry a 2) (carry a 3) (carry a 4)
      (carry a (L-1)) (carry a (L-2)) (carry a (L-3))
      (carry a (L-4)) (carry a L) := by
  have hb := carry_bounded a L ha.2.2.1
  have c0 := actual_cell a L 0 ha (by omega)
  have c1 := actual_cell a L 1 ha (by omega)
  have c2 := actual_cell a L 2 ha (by omega)
  have c3 := actual_cell a L 3 ha (by omega)
  change Cell (a 0) 0 (carry a L) (carry a (L-1)) (carry a 1) at c0
  change Cell (a 1) (carry a 1) (carry a (L-1))
    (carry a (L-2)) (carry a 2) at c1
  change Cell (a 2) (carry a 2) (carry a (L-2))
    (carry a (L-3)) (carry a 3) at c2
  change Cell (a 3) (carry a 3) (carry a (L-3))
    (carry a (L-4)) (carry a 4) at c3
  exact ⟨ha.2.1, ha.2.2.1 0 (by omega), ha.2.2.1 1 (by omega),
    ha.2.2.1 2 (by omega), ha.2.2.1 3 (by omega),
    hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 hL,
    hb (L-1) (Nat.sub_le _ _), hb (L-2) (Nat.sub_le _ _),
    hb (L-3) (Nat.sub_le _ _), hb (L-4) (Nat.sub_le _ _),
    c0, c1, c2, c3⟩

private theorem ng_emission (a : Nat → Nat) (L i : Nat)
    (ha : Admissible L a) (hi : i < L) (hc : carry a L = 0) :
    nextColumns a L i+10*(carry a (i+1)+carry a (L-i)) =
      2*a i+carry a i+carry a (L-(i+1)) := by
  have he := next_column_no_overflow a L i hi ha.2.2.2.1 hc
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem g_emission (a : Nat → Nat) (L i : Nat)
    (ha : Admissible L a) (hi0 : 0 < i) (hi : i < L)
    (hc : carry a L = 1) :
    nextColumns a L i+10*(carry a (i+1)+carry a (L-(i-1))) =
      a i+a (i-1)+carry a i+carry a (L-i) := by
  have he := next_column_overflow_interior a L i hi0 hi ha.2.2.2.1 hc
  have hind : L-i+1 = L-(i-1) := by omega
  simpa only [hind] using he

private theorem actual_ng_frame (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L) (hc : carry a L = 0) :
    NGFrame (a 0) (a 1) (a 2) (a 3)
      (nextColumns a L 0) (nextColumns a L 1)
      (nextColumns a L 2) (nextColumns a L 3) := by
  have hw := actual_window a L ha hL
  rw [hc] at hw
  have e0 := ng_emission a L 0 ha (by omega) hc
  change nextColumns a L 0+10*(carry a 1+carry a L) =
    2*a 0+0+carry a (L-1) at e0
  rw [hc] at e0
  refine ⟨carry a 1, carry a 2, carry a 3, carry a 4,
    carry a (L-1), carry a (L-2), carry a (L-3), carry a (L-4),
    hw, ?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero] using e0
  · exact ng_emission a L 1 ha (by omega) hc
  · exact ng_emission a L 2 ha (by omega) hc
  · exact ng_emission a L 3 ha (by omega) hc

private theorem actual_g_frame (a : Nat → Nat) (L : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L) (hc : carry a L = 1) :
    GFrame (a 0) (a 1) (a 2) (a 3)
      (nextColumns a L 0) (nextColumns a L 1)
      (nextColumns a L 2) (nextColumns a L 3) := by
  have hw := actual_window a L ha hL
  rw [hc] at hw
  have e1 := g_emission a L 1 ha (by decide) (by omega) hc
  change nextColumns a L 1+10*(carry a 2+carry a L) =
    a 1+a 0+carry a 1+carry a (L-1) at e1
  rw [hc] at e1
  exact ⟨carry a 1, carry a 2, carry a 3, carry a 4,
    carry a (L-1), carry a (L-2), carry a (L-3), carry a (L-4),
    hw, next_column_overflow_outer a L ha.1 hc, e1,
    g_emission a L 2 ha (by decide) (by omega) hc,
    g_emission a L 3 ha (by decide) (by omega) hc⟩

private def R0 (A B C D : Nat) : Prop :=
  A = 10 ∧ B = 1 ∧ C = 9 ∧ D = 0

private def R1 (A B C D : Nat) : Prop :=
  A = 5 ∧ B = 0 ∧ ((C = 9 ∧ D = 10) ∨ (C = 14 ∧ D = 9))

private def R2 (A B C D : Nat) : Prop :=
  A = 2 ∧ B = 10 ∧
    ((C = 4 ∧ D = 5) ∨ (C = 9 ∧ D = 4) ∨
     (C = 6 ∧ (D = 9 ∨ D = 14)))

private def R3 (A B C D : Nat) : Prop :=
  (A = 1 ∧ B = 5 ∧
    ((C = 2 ∧ D = 2) ∨ (C = 3 ∧ (D = 4 ∨ D = 7)) ∨
     (C = 4 ∧ D = 12))) ∨
  (A = 11 ∧ (B = 8 ∨ B = 17) ∧
    (C = 1 ∨ C = 10) ∧ (D = 3 ∨ D = 12))

private def R4 (A B C D : Nat) : Prop :=
  A = 5 ∧
    ((B = 14 ∧ (C = 0 ∨ (C = 4 ∧ (D = 11 ∨ D = 16)))) ∨ B = 18)

private def R5 (A B C D : Nat) : Prop :=
  A = 2 ∧ B = 17 ∧ C = 1 ∧ (D = 15 ∨ D = 18)

private def R6 (A B C D : Nat) : Prop :=
  A = 1 ∧ B = 8 ∧ C = 10 ∧ (D = 17 ∨ D = 18)


private theorem bit_of_le_one (x : Nat) (hx : x ≤ 1) : x = 0 ∨ x = 1 := by
  omega

private theorem ng_r0 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : NGFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R0 Y0 Y1 Y2 Y3) : R1 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with ⟨rfl, rfl, rfl, rfl⟩
  have hfirst : A = 5 ∧ l1 = 0 ∧ r1 = 0 := by
    clear hp hA hB hC hD bl1 bl2 bl3 bl4 br2 br3 br4 l0b h0a l1a l1b h1a h1b l2a l2b h2a h2b
      l3a l3b h3a h3b e1 e2 e3
    omega
  rcases hfirst with ⟨rfl, rfl, rfl⟩
  have hsecond : B = 0 ∧ l2 = 0 ∧ r2 = 1 := by
    clear hp hA hB hC hD bl1 bl2 bl3 bl4 br1 br3 br4 l0a l0b h0a h0b l1b h1a l2a l2b h2a h2b
      l3a l3b h3a h3b e0 e2 e3
    omega
  rcases hsecond with ⟨rfl, rfl, rfl⟩
  have hbits : (l3 = 0 ∨ l3 = 1) ∧ (l4 = 0 ∨ l4 = 1) := by
    clear hp hA hB hC hD bl1 bl2 br1 br2 br3 br4 l0a l0b h0a h0b l1a l1b h1a h1b l2a l2b h2a
      h2b l3a l3b h3a h3b e0 e1 e2 e3
    omega
  rcases hbits with ⟨hl3, hl4⟩
  rcases hl3 with hl30 | hl31
  · have hthird : C = 9 ∧ r3 = 1 := by
      clear hp hA hB hC hD bl1 bl2 bl3 bl4 br1 br2 br4 l0a l0b h0a h0b l1a l1b h1a h1b l2a l2b
        h2a h2b l3a l3b h3a h3b e0 e1 e3 hl4
      omega
    rcases hthird with ⟨rfl, rfl⟩
    rcases hl4 with hl40 | hl41
    · exfalso
      clear hp hA hB hC hD bl1 bl2 bl3 bl4 br1 br2 br3 l0a l0b h0a h0b l1a l1b h1a h1b l2a l2b
        h2a h2b l3a l3b h3b e0 e1 e2
      omega
    · have hD10 : D = 10 := by
        clear hp hA hB hC hD bl1 bl2 bl3 bl4 br1 br2 br3 l0a l0b h0a h0b l1a l1b h1a h1b l2a
          l2b h2a h2b l3a l3b h3a h3b e0 e1 e2
        omega
      exact ⟨rfl, rfl, Or.inl ⟨rfl, hD10⟩⟩
  · have hthird : C = 14 ∧ r3 = 1 := by
      clear hp hA hB hC hD bl1 bl2 bl3 bl4 br1 br2 br4 l0a l0b h0a h0b l1a l1b h1a h1b l2a l2b
        h2a h2b l3a l3b h3a h3b e0 e1 e3 hl4
      omega
    rcases hthird with ⟨rfl, rfl⟩
    rcases hl4 with hl40 | hl41
    · exfalso
      clear hp hA hB hC hD bl1 bl2 bl3 bl4 br1 br2 br3 l0a l0b h0a h0b l1a l1b h1a h1b l2a l2b
        h2a h2b l3a l3b h3b e0 e1 e2
      omega
    · have hD9 : D = 9 := by
        clear hp hA hB hC hD bl1 bl2 bl3 bl4 br1 br2 br3 l0a l0b h0a h0b l1a l1b h1a h1b l2a
          l2b h2a h2b l3a l3b h3a h3b e0 e1 e2
        omega
      exact ⟨rfl, rfl, Or.inr ⟨rfl, hD9⟩⟩

private theorem g_r0 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : GFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R0 Y0 Y1 Y2 Y3) : R1 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with ⟨rfl, rfl, rfl, rfl⟩
  apply False.elim
  have hA9 : A = 9 := by
    clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY1
    try clear hY2
    omega
  have hl1 : l1 = 0 := by
    clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY1
    try clear hY2
    omega
  have hr1 : r1 = 1 := by
    clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY2
    omega
  subst A
  subst l1
  subst r1
  have hB11 : B = 11 := by
    clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY2
    omega
  have hl2 : l2 = 1 := by
    clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY2
    omega
  subst B
  subst l2
  have hl3 : l3 = 0 ∨ l3 = 1 := bit_of_le_one l3 bl3
  rcases hl3 with hl3 | hl3
  · have hr2 : r2 = 0 := by omega
    have hC7 : C = 7 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    omega
  · have hr2 : r2 = 1 := by omega
    have hC16 : C = 16 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    omega

private theorem ng_r1 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : NGFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R1 Y0 Y1 Y2 Y3) : R2 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  all_goals
    have hl1 : l1 = 0 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    have hA2 : A = 2 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    have hr1 : r1 = 1 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    subst A
    subst l1
    subst r1
    have hB10 : B = 10 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    have hl2 : l2 = 1 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    have hr2 : r2 = 0 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    subst B
    subst l2
    subst r2
    have hl3 : l3 = 0 ∨ l3 = 1 := bit_of_le_one l3 bl3
    have hl4 : l4 = 0 ∨ l4 = 1 := bit_of_le_one l4 bl4
    rcases hl3 with rfl | rfl <;>
      rcases hl4 with rfl | rfl <;>
      refine ⟨rfl, rfl, ?_⟩ <;> omega

private theorem g_r1 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : GFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R1 Y0 Y1 Y2 Y3) : R2 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with ⟨hY0, hY1, hrest⟩
  clear hrest
  exfalso
  have hA14 : A = 14 := by
    clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY1
    try clear hY2
    omega
  have hl11 : l1 = 1 := by
    clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY1
    try clear hY2
    omega
  omega

private theorem ng_r2 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : NGFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R2 Y0 Y1 Y2 Y3) : R3 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with
    ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩
  all_goals
    have hl1 : l1 = 0 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    have hA1 : A = 1 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    have hr1 : r1 = 0 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    subst A
    subst l1
    subst r1
    have hB5 : B = 5 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    have hl2 : l2 = 0 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    have hr2 : r2 = 0 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    subst B
    subst l2
    subst r2
    have hl3 : l3 = 0 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    subst l3
    have hl4 : l4 = 0 ∨ l4 = 1 := bit_of_le_one l4 bl4
    rcases hl4 with rfl | rfl <;> refine Or.inl ⟨rfl, rfl, ?_⟩ <;> omega

private theorem g_r2 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : GFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R2 Y0 Y1 Y2 Y3) : R3 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with
    ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩⟩
  all_goals
    have hA11 : A = 11 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    have hl1 : l1 = 1 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    subst A
    subst l1
    have hl2 : l2 = 0 ∨ l2 = 1 := bit_of_le_one l2 bl2
    have hl3 : l3 = 0 ∨ l3 = 1 := bit_of_le_one l3 bl3
    have hl4 : l4 = 0 ∨ l4 = 1 := bit_of_le_one l4 bl4
    rcases hl2 with rfl | rfl <;>
      rcases hl3 with rfl | rfl <;>
      rcases hl4 with rfl | rfl <;>
      refine Or.inr ⟨rfl, ?_, ?_, ?_⟩ <;> omega

private theorem ng_r3 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : NGFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R3 Y0 Y1 Y2 Y3) : R4 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with ⟨rfl, _, _⟩ | ⟨rfl, hY1, hY2, hY3⟩
  · apply False.elim
    omega
  · rcases hY1 with rfl | rfl <;>
      rcases hY2 with rfl | rfl <;>
      rcases hY3 with rfl | rfl
    all_goals
      have hl1 : l1 = 0 := by
        clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
        try clear hrest
        try clear hY3
        try clear hY3upper
        try clear hY3lower
        try clear hY1
        try clear hY2
        omega
      have hA5 : A = 5 := by
        clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
        try clear hrest
        try clear hY3
        try clear hY3upper
        try clear hY3lower
        try clear hY1
        try clear hY2
        omega
      have hr1 : r1 = 1 := by
        clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
        try clear hrest
        try clear hY3
        try clear hY3upper
        try clear hY3lower
        try clear hY2
        omega
      subst A
      subst l1
      subst r1
      have hl2 : l2 = 1 := by
        clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
        try clear hrest
        try clear hY3
        try clear hY3upper
        try clear hY3lower
        try clear hY2
        omega
      subst l2
      have hl3 : l3 = 0 ∨ l3 = 1 := bit_of_le_one l3 bl3
      have hl4 : l4 = 0 ∨ l4 = 1 := bit_of_le_one l4 bl4
      rcases hl3 with rfl | rfl <;>
        rcases hl4 with rfl | rfl <;>
        refine ⟨rfl, ?_⟩ <;> omega

private theorem g_r3 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : GFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R3 Y0 Y1 Y2 Y3) : R4 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  exfalso
  rcases hr with ⟨hY0, hY1, hrest⟩ | ⟨hY0, hY1, hY2, hY3⟩
  · have hA10 : A = 10 := by omega
    have hl11 : l1 = 1 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    by_cases hr10 : r1 = 0
    · have hB4 : B = 4 := by omega
      have hl20 : l2 = 0 := by
        clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
        try clear hrest
        try clear hY3
        try clear hY3upper
        try clear hY3lower
        try clear hY2
        omega
      have hY2low : 4 ≤ Y2 := by omega
      rcases hrest with ⟨hY2, hY3⟩ | ⟨hY2, hY3⟩ | ⟨hY2, hY3⟩
      · omega
      · clear hY3
        omega
      · have hr20 : r2 = 0 := by omega
        have hC0 : C = 0 := by
          clear e3 hD bl4 br4 l3a l3b h3a h3b
          try clear hrest
          try clear hY3
          try clear hY3upper
          try clear hY3lower
          omega
        have hl30 : l3 = 0 := by
          clear e3 hD bl4 br4 l3a l3b h3a h3b
          try clear hrest
          try clear hY3
          try clear hY3upper
          try clear hY3lower
          omega
        omega
    · have hr11 : r1 = 1 := by omega
      have hB13 : B = 13 := by
        clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
        try clear hrest
        try clear hY3
        try clear hY3upper
        try clear hY3lower
        try clear hY2
        omega
      have hl21 : l2 = 1 := by
        clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
        try clear hrest
        try clear hY3
        try clear hY3upper
        try clear hY3lower
        try clear hY2
        omega
      have hY2low : 3 ≤ Y2 := by omega
      rcases hrest with ⟨hY2, hY3⟩ | ⟨hY2, hY3⟩ | ⟨hY2, hY3⟩
      · omega
      · have hY3upper : Y3 ≤ 7 := by
          rcases hY3 with hY3 | hY3 <;> omega
        clear hY3
        have hr20 : r2 = 0 := by
          clear e3 hD bl4 br4 l3a l3b h3a h3b
          try clear hrest
          try clear hY3
          try clear hY3upper
          try clear hY3lower
          omega
        have hC9 : C = 9 := by
          clear e3 hD bl4 br4 l3a l3b h3a h3b
          try clear hrest
          try clear hY3
          try clear hY3upper
          try clear hY3lower
          omega
        have hl31 : l3 = 1 := by
          clear e3 hD bl4 br4 l3a l3b h3a h3b
          try clear hrest
          try clear hY3
          try clear hY3upper
          try clear hY3lower
          omega
        have hr30 : r3 = 0 := by
          clear e3 hD bl4 br4 l3a l3b h3a h3b
          try clear hrest
          try clear hY3
          try clear hY3upper
          try clear hY3lower
          omega
        omega
      · by_cases hr20 : r2 = 0
        · have hC0 : C = 0 := by omega
          have hl30 : l3 = 0 := by
            clear e3 hD bl4 br4 l3a l3b h3a h3b
            try clear hrest
            try clear hY3
            try clear hY3upper
            try clear hY3lower
            omega
          omega
        · have hr21 : r2 = 1 := by omega
          have hC9 : C = 9 := by
            clear e3 hD bl4 br4 l3a l3b h3a h3b
            try clear hrest
            try clear hY3
            try clear hY3upper
            try clear hY3lower
            omega
          have hl31 : l3 = 1 := by
            clear e3 hD bl4 br4 l3a l3b h3a h3b
            try clear hrest
            try clear hY3
            try clear hY3upper
            try clear hY3lower
            omega
          have hr31 : r3 = 1 := by
            clear e3 hD bl4 br4 l3a l3b h3a h3b
            try clear hrest
            try clear hY3
            try clear hY3upper
            try clear hY3lower
            omega
          omega
  · clear hY1 hY2 hY3
    omega

private theorem ng_r4 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : NGFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R4 Y0 Y1 Y2 Y3) : R5 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with
    ⟨rfl, ⟨rfl, rfl | ⟨rfl, rfl | rfl⟩⟩ | rfl⟩
  all_goals
    have hl1 : l1 = 0 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    have hA2 : A = 2 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    have hr1 : r1 = 1 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    subst A
    subst l1
    subst r1
    have hB17 : B = 17 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    have hl2 : l2 = 1 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    have hr2 : r2 = 0 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    subst B
    subst l2
    subst r2
    have hl3 : l3 = 0 ∨ l3 = 1 := bit_of_le_one l3 bl3
    have hl4 : l4 = 0 ∨ l4 = 1 := bit_of_le_one l4 bl4
    rcases hl3 with rfl | rfl <;>
      rcases hl4 with rfl | rfl <;>
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> omega

private theorem g_r4 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : GFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R4 Y0 Y1 Y2 Y3) : R5 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with ⟨hY0, hrest⟩
  exfalso
  have hA14 : A = 14 := by
    clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY1
    try clear hY2
    omega
  have hl11 : l1 = 1 := by
    clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY1
    try clear hY2
    omega
  rcases hrest with ⟨hY1, hrest⟩ | hY1
  · have hY2upper : Y2 ≤ 4 := by
      rcases hrest with hY2 | ⟨hY2, hY3⟩ <;> omega
    clear hrest
    have hr11 : r1 = 1 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    have hB18 : B = 18 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    have hl21 : l2 = 1 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    omega
  · omega

private theorem ng_r5 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : NGFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R5 Y0 Y1 Y2 Y3) : R6 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with ⟨rfl, rfl, rfl, rfl | rfl⟩
  all_goals
    have hl1 : l1 = 0 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    have hA1 : A = 1 := by
      clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY1
      try clear hY2
      omega
    have hr1 : r1 = 0 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    subst A
    subst l1
    subst r1
    have hB8 : B = 8 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    have hl2 : l2 = 0 := by
      clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      try clear hY2
      omega
    have hr2 : r2 = 1 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    subst B
    subst l2
    subst r2
    have hC10 : C = 10 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    have hl3 : l3 = 1 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    have hr3 : r3 = 1 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    subst C
    subst l3
    subst r3
    have hl4 : l4 = 0 ∨ l4 = 1 := bit_of_le_one l4 bl4
    rcases hl4 with rfl | rfl <;> refine ⟨rfl, rfl, rfl, ?_⟩ <;> omega

private theorem g_r5 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : GFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R5 Y0 Y1 Y2 Y3) : R6 A B C D := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with ⟨hY0, hY1, hY2, hrest⟩
  clear hrest
  exfalso
  have hA11 : A = 11 := by
    clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY1
    try clear hY2
    omega
  have hl11 : l1 = 1 := by
    clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY1
    try clear hY2
    omega
  omega

private theorem ng_r6 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : NGFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R6 Y0 Y1 Y2 Y3) : False := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with ⟨rfl, _, _, _⟩
  clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
  omega

private theorem g_r6 (A B C D Y0 Y1 Y2 Y3 : Nat)
    (hf : GFrame A B C D Y0 Y1 Y2 Y3)
    (hr : R6 Y0 Y1 Y2 Y3) : False := by
  rcases hf with ⟨l1, l2, l3, l4, r1, r2, r3, r4, hw, e0, e1, e2, e3⟩
  rcases hw with ⟨hp, hA, hB, hC, hD, bl1, bl2, bl3, bl4,
    br1, br2, br3, br4, c0, c1, c2, c3⟩
  rcases c0 with ⟨l0a, l0b, h0a, h0b⟩
  rcases c1 with ⟨l1a, l1b, h1a, h1b⟩
  rcases c2 with ⟨l2a, l2b, h2a, h2b⟩
  rcases c3 with ⟨l3a, l3b, h3a, h3b⟩
  rcases hr with ⟨hY0, hY1, hY2, hY3⟩
  exfalso
  have hY3lower : 17 ≤ Y3 := by
    rcases hY3 with hY3 | hY3 <;> omega
  clear hY3
  have hA10 : A = 10 := by
    clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY1
    try clear hY2
    omega
  have hl11 : l1 = 1 := by
    clear e1 e2 e3 hB hC hD bl2 bl3 bl4 br2 br3 br4 l1a l1b h1a h1b l2a l2b h2a h2b l3a l3b h3a h3b
    try clear hrest
    try clear hY3
    try clear hY3upper
    try clear hY3lower
    try clear hY1
    try clear hY2
    omega
  have hCeq : C+r2 = 3+10*l3 := by
    by_cases hr10 : r1 = 0
    · have hB7 : B = 7 := by omega
      have hl20 : l2 = 0 := by
        clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
        try clear hrest
        try clear hY3
        try clear hY3upper
        try clear hY3lower
        try clear hY2
        omega
      omega
    · have hr11 : r1 = 1 := by omega
      have hB16 : B = 16 := by
        clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
        try clear hrest
        try clear hY3
        try clear hY3upper
        try clear hY3lower
        try clear hY2
        omega
      have hl21 : l2 = 1 := by
        clear e2 e3 hC hD bl3 bl4 br3 br4 l2a l2b h2a h2b l3a l3b h3a h3b
        try clear hrest
        try clear hY3
        try clear hY3upper
        try clear hY3lower
        try clear hY2
        omega
      omega
  by_cases hr20 : r2 = 0
  · have hC3 : C = 3 := by omega
    have hl30 : l3 = 0 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    omega
  · have hr21 : r2 = 1 := by omega
    have hC12 : C = 12 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    have hl31 : l3 = 1 := by
      clear e3 hD bl4 br4 l3a l3b h3a h3b
      try clear hrest
      try clear hY3
      try clear hY3upper
      try clear hY3lower
      omega
    omega


private theorem lift_transfer
    (P Q : Nat → Nat → Nat → Nat → Prop)
    (hng : ∀ A B C D Y0 Y1 Y2 Y3,
      NGFrame A B C D Y0 Y1 Y2 Y3 →
      P Y0 Y1 Y2 Y3 → Q A B C D)
    (hg : ∀ A B C D Y0 Y1 Y2 Y3,
      GFrame A B C D Y0 Y1 Y2 Y3 →
      P Y0 Y1 Y2 Y3 → Q A B C D)
    (a b : Nat → Nat) (L M : Nat)
    (ha : Admissible L a) (hL : 4 ≤ L) (hM : 4 ≤ M)
    (hn : ∀ i, i < M → nextColumns a L i = b i)
    (hr : P (b 0) (b 1) (b 2) (b 3)) :
    Q (a 0) (a 1) (a 2) (a 3) := by
  have hb := carry_bounded a L ha.2.2.1 L (Nat.le_refl L)
  have hc : carry a L = 0 ∨ carry a L = 1 := by omega
  have e0 := hn 0 (by omega)
  have e1 := hn 1 (by omega)
  have e2 := hn 2 (by omega)
  have e3 := hn 3 (by omega)
  rcases hc with hc | hc
  · have hf := actual_ng_frame a L ha hL hc
    rw [e0, e1, e2, e3] at hf
    exact hng _ _ _ _ _ _ _ _ hf hr
  · have hf := actual_g_frame a L ha hL hc
    rw [e0, e1, e2, e3] at hf
    exact hg _ _ _ _ _ _ _ _ hf hr

private theorem history_state (q : Nat → Nat → Nat) (L : Nat → Nat)
    (ha0 : Admissible (L 0) (q 0)) (hL0 : 4 ≤ L 0)
    (hw : ∀ t, t < 7 → nextWidth (q t) (L t) = L (t+1))
    (hn : ∀ t, t < 7 → ∀ i, i < L (t+1) →
      nextColumns (q t) (L t) i = q (t+1) i) :
    ∀ t, t ≤ 7 → Admissible (L t) (q t) ∧ 4 ≤ L t := by
  intro t
  induction t with
  | zero =>
      intro _
      exact ⟨ha0, hL0⟩
  | succ t ih =>
      intro ht
      have ht7 : t < 7 := by omega
      obtain ⟨ha, hL⟩ := ih (by omega)
      have he := hw t ht7
      have haNext := NormalizationBridge.admissible_next (q t) (L t) ha
      rw [he] at haNext
      have hb := NormalizationBridge.admissible_congr (L (t+1))
        (nextColumns (q t) (L t)) (q (t+1)) haNext (hn t ht7)
      have hmono : L t ≤ L (t+1) := by
        rw [← he]
        unfold nextWidth
        split <;> omega
      exact ⟨hb, Nat.le_trans hL hmono⟩

/-- Seven supplied physical predecessor edges cannot end in prefix10,1,9,0.
Only the earliest row's admissibility and width bound are assumed; the complete
finite joins and actual width equations transport them through the same history. -/
theorem ten_one_nine_zero_has_no_seven_predecessors
    (q : Nat → Nat → Nat) (L : Nat → Nat)
    (ha0 : Admissible (L 0) (q 0)) (hL0 : 4 ≤ L 0)
    (hw : ∀ t, t < 7 → nextWidth (q t) (L t) = L (t+1))
    (hn : ∀ t, t < 7 → ∀ i, i < L (t+1) →
      nextColumns (q t) (L t) i = q (t+1) i)
    (h0 : q 7 0 = 10) (h1 : q 7 1 = 1)
    (h2 : q 7 2 = 9) (h3 : q 7 3 = 0) : False := by
  have hs := history_state q L ha0 hL0 hw hn
  have p7 : R0 (q 7 0) (q 7 1) (q 7 2) (q 7 3) :=
    ⟨h0, h1, h2, h3⟩
  have p6 := lift_transfer R0 R1 ng_r0 g_r0
    (q 6) (q 7) (L 6) (L 7)
    (hs 6 (by decide)).1 (hs 6 (by decide)).2 (hs 7 (by decide)).2
    (hn 6 (by decide)) p7
  have p5 := lift_transfer R1 R2 ng_r1 g_r1
    (q 5) (q 6) (L 5) (L 6)
    (hs 5 (by decide)).1 (hs 5 (by decide)).2 (hs 6 (by decide)).2
    (hn 5 (by decide)) p6
  have p4 := lift_transfer R2 R3 ng_r2 g_r2
    (q 4) (q 5) (L 4) (L 5)
    (hs 4 (by decide)).1 (hs 4 (by decide)).2 (hs 5 (by decide)).2
    (hn 4 (by decide)) p5
  have p3 := lift_transfer R3 R4 ng_r3 g_r3
    (q 3) (q 4) (L 3) (L 4)
    (hs 3 (by decide)).1 (hs 3 (by decide)).2 (hs 4 (by decide)).2
    (hn 3 (by decide)) p4
  have p2 := lift_transfer R4 R5 ng_r4 g_r4
    (q 2) (q 3) (L 2) (L 3)
    (hs 2 (by decide)).1 (hs 2 (by decide)).2 (hs 3 (by decide)).2
    (hn 2 (by decide)) p3
  have p1 := lift_transfer R5 R6 ng_r5 g_r5
    (q 1) (q 2) (L 1) (L 2)
    (hs 1 (by decide)).1 (hs 1 (by decide)).2 (hs 2 (by decide)).2
    (hn 1 (by decide)) p2
  exact lift_transfer R6 (fun _ _ _ _ => False) ng_r6 g_r6
    (q 0) (q 1) (L 0) (L 1) ha0 hL0 (hs 1 (by decide)).2
    (hn 0 (by decide)) p1

#print axioms ten_one_nine_zero_has_no_seven_predecessors

end P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion
