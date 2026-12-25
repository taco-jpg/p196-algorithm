import P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment
import P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical

open DecimalDigits FoldedDecimal
open OverflowCarryNormalization CarryHistory
open P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
The four-column candidate is applied to one actual nine-edge folded history.
Its nine input bits are the actual carries at the width-minus-four cuts.
No independent row, carry, inverse word, or numeric orbit is substituted.
The imported scalar check and six-edge alignment require their own native
acceptance; this consumer does not assert that either pending gate passed.
-/

private def quad (q : Nat → Nat) : Quad := ⟨q 0, q 1, q 2, q 3⟩

private def LowQuad (q : Quad) : Prop :=
  q.a ≤ 9 ∧ q.b ≤ 9 ∧ q.c ≤ 9 ∧ q.d ≤ 9

/-- Extract the terminal four columns while the word and width are symbolic. -/
private theorem quad_low (q : Nat → Nat) (W : Nat) (hW : 4 ≤ W)
    (ht : ∀ i, i < W → q i ≤ 9) : LowQuad (quad q) := by
  exact ⟨ht 0 (Nat.lt_of_lt_of_le (by decide : 0 < 4) hW),
    ht 1 (Nat.lt_of_lt_of_le (by decide : 1 < 4) hW),
    ht 2 (Nat.lt_of_lt_of_le (by decide : 2 < 4) hW),
    ht 3 (Nat.lt_of_lt_of_le (by decide : 3 < 4) hW)⟩

private theorem high_cut (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    carry q (L - i) = (q i + carry q (L - (i + 1))) / 10 := by
  have h := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have he : L - 1 - i = L - (i + 1) := by omega
  simpa only [he] using h

private theorem nongrowth_at (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hc : carry q L = 0) :
    nextColumns q L i =
      (q i + carry q i) % 10 +
      (q i + carry q (L - (i + 1))) % 10 := by
  have h := folded_emission_no_overflow q L i hi ha.2.2.2.1 hc
  have he : L - 1 - i = L - (i + 1) := by omega
  simpa only [he] using h

private theorem growth_at (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hc : carry q L = 1) :
    nextColumns q L i =
      (q i + carry q i) % 10 +
      (q (i - 1) + carry q (L - i)) % 10 := by
  have he := folded_emission_overflow q L i hi hc
  have hd := folded_delay_update q L (i - 1) (by omega) ha.2.2.2.1
  have hi1 : i - 1 + 1 = i := by omega
  have hcut : L - 1 - (i - 1) = L - i := by omega
  have hd' : extended q L (L - i) =
      (q (i - 1) + carry q (L - i)) % 10 := by
    simpa only [hi1, hcut] using hd
  rw [hd'] at he
  exact he

/-- The scalar transition emits exactly the first four coefficients of
the actual successor, with the actual high cut and actual total carry. -/
private theorem physical_step (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) :
    step (quad q) (carry q L) (carry q (L - 4)) =
      some (quad (nextColumns q L)) := by
  have hh0 : carry q L =
      (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_zero] using high_cut q L 0 ha (by omega)
  have hh1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 :=
    high_cut q L 1 ha (by omega)
  have hh2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 :=
    high_cut q L 2 ha (by omega)
  have hh3 : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 :=
    high_cut q L 3 ha (by omega)
  have hl1 : carry q 1 = q 0 / 10 := by
    simp only [carry, Nat.add_zero]
  have hl2 : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3 : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hc : carry q L = 0
  · have e0 : nextColumns q L 0 =
        q 0 % 10 + (q 0 + carry q (L - 1)) % 10 := by
      simpa only [carry, Nat.add_zero] using
        nongrowth_at q L 0 ha (by omega) hc
    have e1 := nongrowth_at q L 1 ha (by omega) hc
    have e2 := nongrowth_at q L 2 ha (by omega) hc
    have e3 := nongrowth_at q L 3 ha (by omega) hc
    simp only [step, quad, ← hh3, ← hh2, ← hh1, ← hh0,
      ← hl1, ← hl2, ← hl3, if_pos (Eq.refl (carry q L)), if_pos hc]
    rw [e0, e1, e2, e3]
    rfl
  · have hc1 : carry q L = 1 := by omega
    have e0 : nextColumns q L 0 = 1 + q 0 % 10 := by
      have h := folded_emission_overflow q L 0 (by omega) hc1
      simpa [carry, extended, hc1, Nat.add_comm] using h
    have e1 := growth_at q L 1 ha (by omega) (by omega) hc1
    have e2 := growth_at q L 2 ha (by omega) (by omega) hc1
    have e3 := growth_at q L 3 ha (by omega) (by omega) hc1
    simp only [step, quad, ← hh3, ← hh2, ← hh1, ← hh0,
      ← hl1, ← hl2, ← hl3, if_pos (Eq.refl (carry q L)), if_neg hc]
    rw [e0, e1, e2, e3]
    rfl

private theorem iter_width_ge (s : Nat → Nat) (L k : Nat) :
    L ≤ (iterPairs s L k).1 := by
  induction k with
  | zero => exact Nat.le_refl L
  | succ k ih =>
      change L ≤ nextWidth (iterPairs s L k).2 (iterPairs s L k).1
      unfold nextWidth
      split <;> omega

private def encode9 (b : Nat → Nat) : Nat :=
  b 0 + 2 * b 1 + 4 * b 2 + 8 * b 3 + 16 * b 4 +
    32 * b 5 + 64 * b 6 + 128 * b 7 + 256 * b 8

private theorem encode9_spec (b : Nat → Nat)
    (hb : ∀ i, i < 9 → b i ≤ 1) :
    encode9 b < 512 ∧ ∀ i : Fin 9, cut (encode9 b) i.val = b i.val := by
  have hb0 := hb 0 (by decide)
  have hb1 := hb 1 (by decide)
  have hb2 := hb 2 (by decide)
  have hb3 := hb 3 (by decide)
  have hb4 := hb 4 (by decide)
  have hb5 := hb 5 (by decide)
  have hb6 := hb 6 (by decide)
  have hb7 := hb 7 (by decide)
  have hb8 := hb 8 (by decide)
  constructor
  · unfold encode9
    omega
  · rintro ⟨i, hi⟩
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (encode9 b / 1) % 2 = b 0
      unfold encode9
      omega
    · change (encode9 b / 2) % 2 = b 1
      unfold encode9
      omega
    · change (encode9 b / 4) % 2 = b 2
      unfold encode9
      omega
    · change (encode9 b / 8) % 2 = b 3
      unfold encode9
      omega
    · change (encode9 b / 16) % 2 = b 4
      unfold encode9
      omega
    · change (encode9 b / 32) % 2 = b 5
      unfold encode9
      omega
    · change (encode9 b / 64) % 2 = b 6
      unfold encode9
      omega
    · change (encode9 b / 128) % 2 = b 7
      unfold encode9
      omega
    · change (encode9 b / 256) % 2 = b 8
      unfold encode9
      omega

private theorem checked_prefix (q : Quad) (a b c : Nat)
    (ha : q.a = a) (hb : q.b = b) (hc : q.c = c) :
    withPrefix q a b c = some q := by
  simp [withPrefix, ha, hb, hc]

/-- The candidate follows the supplied scalar rows.  This proof never
unfolds an actual iterated folded word. -/
private theorem candidate_of_rows (row : Nat → Quad) (x code : Nat)
    (hrow0 : row 0 = (⟨7, 4, 9, x⟩ : Quad))
    (hstep : ∀ k : Fin 9,
      step (row k.val)
        (([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
        (cut code k.val) = some (row (k.val + 1)))
    (hp1 : withPrefix (row 1) 14 8 18 = some (row 1))
    (hp2 : withPrefix (row 2) 5 13 17 = some (row 2))
    (hp3 : withPrefix (row 3) 11 7 16 = some (row 3))
    (hp4 : withPrefix (row 4) 2 9 14 = some (row 4))
    (hp5 : withPrefix (row 5) 5 9 9 = some (row 5))
    (hp6 : withPrefix (row 6) 11 9 9 = some (row 6))
    (ht9 : LowQuad (row 9)) :
    candidate x code = some (row 6).d := by
  have he0 : step (row 0) 0 (cut code 0) =
      some (row 1) := hstep ⟨0, by decide⟩
  have he1 : step (row 1) 1 (cut code 1) =
      some (row 2) := hstep ⟨1, by decide⟩
  have he2 : step (row 2) 0 (cut code 2) =
      some (row 3) := hstep ⟨2, by decide⟩
  have he3 : step (row 3) 1 (cut code 3) =
      some (row 4) := hstep ⟨3, by decide⟩
  have he4 : step (row 4) 0 (cut code 4) =
      some (row 5) := hstep ⟨4, by decide⟩
  have he5 : step (row 5) 0 (cut code 5) =
      some (row 6) := hstep ⟨5, by decide⟩
  have he6 : step (row 6) 1 (cut code 6) =
      some (row 7) := hstep ⟨6, by decide⟩
  have he7 : step (row 7) 0 (cut code 7) =
      some (row 8) := hstep ⟨7, by decide⟩
  have he8 : step (row 8) 0 (cut code 8) =
      some (row 9) := hstep ⟨8, by decide⟩
  have ht9' : (row 9).a ≤ 9 ∧ (row 9).b ≤ 9 ∧
      (row 9).c ≤ 9 ∧ (row 9).d ≤ 9 := ht9
  have hbind {α β : Type} (a : α) (f : α → Option β) :
      (some a >>= f) = f a := rfl
  unfold candidate
  rw [← hrow0]
  simp only [he0, hp1, he1, hp2, he2, hp3,
    he3, hp4, he4, hp5, he5, hp6, he6, he7, he8, Option.bind, hbind,
    if_pos ht9']

/-- Necessary fourth-column support along the supplied physical history. -/
theorem nine_step_fourth_column_support
    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)
    (hclock : ∀ k : Fin 9,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      (iterPairs s L k.val).2 0 =
        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      (iterPairs s L k.val).2 1 =
        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)
    (hterminal : ∀ i, i < (iterPairs s L 9).1 →
      (iterPairs s L 9).2 i ≤ 9) :
    (s 3 = 2 ∨ s 3 = 4 ∨ s 3 = 6 ∨ s 3 = 8 ∨ s 3 = 9) ∧
    ((iterPairs s L 6).2 3 = 4 ∨ (iterPairs s L 6).2 3 = 5 ∨
      (iterPairs s L 6).2 3 = 6 ∨ (iterPairs s L 6).2 3 = 7 ∨
      (iterPairs s L 6).2 3 = 9) := by
  have hclock6 : ∀ k : Fin 6,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0] : List Nat).getD k.val 0 := by
    rintro ⟨k, hk⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hclock ⟨0, by decide⟩
    · exact hclock ⟨1, by decide⟩
    · exact hclock ⟨2, by decide⟩
    · exact hclock ⟨3, by decide⟩
    · exact hclock ⟨4, by decide⟩
    · exact hclock ⟨5, by decide⟩
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6⟩ :=
    P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment.six_step_third_alignment
      s L ha hL hclock6 hheads hthird
  have hs0 : s 0 = 7 := (hheads ⟨0, by decide⟩).1
  have hs1 : s 1 = 4 := (hheads ⟨0, by decide⟩).2
  have hL4 : 4 ≤ L := by
    have hn : L ≠ 3 := by
      intro he
      have hsym := ha.2.2.2.1 0 ha.1
      have hsym' : s 0 = s 2 := by simpa only [he] using hsym
      omega
    omega
  have hw (k : Nat) : 4 ≤ (iterPairs s L k).1 :=
    Nat.le_trans hL4 (iter_width_ge s L k)
  let row : Nat → Quad := fun k => quad (iterPairs s L k).2
  let boundary : Nat → Nat := fun k =>
    carry (iterPairs s L k).2 ((iterPairs s L k).1 - 4)
  have hb : ∀ k, k < 9 → boundary k ≤ 1 := by
    intro k _
    exact carry_bounded (iterPairs s L k).2 (iterPairs s L k).1
      (iterPairs_admissible s L k ha).2.2.1
      ((iterPairs s L k).1 - 4) (by omega)
  obtain ⟨hcode, hcuts⟩ := encode9_spec boundary hb
  have hstep (k : Fin 9) :
      step (row k.val)
        (([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
        (cut (encode9 boundary) k.val) = some (row (k.val + 1)) := by
    rw [← hclock k, hcuts k]
    change step (quad (iterPairs s L k.val).2)
        (carry (iterPairs s L k.val).2 (iterPairs s L k.val).1)
        (carry (iterPairs s L k.val).2 ((iterPairs s L k.val).1 - 4)) =
      some (quad (nextColumns (iterPairs s L k.val).2 (iterPairs s L k.val).1))
    exact physical_step (iterPairs s L k.val).2 (iterPairs s L k.val).1
      (iterPairs_admissible s L k.val ha) (hw k.val)
  have hrow0 : row 0 = (⟨7, 4, 9, s 3⟩ : Quad) := by
    change (⟨s 0, s 1, s 2, s 3⟩ : Quad) = ⟨7, 4, 9, s 3⟩
    rw [hs0, hs1, ht0]
  have hp1 : withPrefix (row 1) 14 8 18 = some (row 1) :=
    checked_prefix (row 1) 14 8 18
      (hheads ⟨1, by decide⟩).1 (hheads ⟨1, by decide⟩).2 ht1
  have hp2 : withPrefix (row 2) 5 13 17 = some (row 2) :=
    checked_prefix (row 2) 5 13 17
      (hheads ⟨2, by decide⟩).1 (hheads ⟨2, by decide⟩).2 ht2
  have hp3 : withPrefix (row 3) 11 7 16 = some (row 3) :=
    checked_prefix (row 3) 11 7 16
      (hheads ⟨3, by decide⟩).1 (hheads ⟨3, by decide⟩).2 ht3
  have hp4 : withPrefix (row 4) 2 9 14 = some (row 4) :=
    checked_prefix (row 4) 2 9 14
      (hheads ⟨4, by decide⟩).1 (hheads ⟨4, by decide⟩).2 ht4
  have hp5 : withPrefix (row 5) 5 9 9 = some (row 5) :=
    checked_prefix (row 5) 5 9 9
      (hheads ⟨5, by decide⟩).1 (hheads ⟨5, by decide⟩).2 ht5
  have hp6 : withPrefix (row 6) 11 9 9 = some (row 6) :=
    checked_prefix (row 6) 11 9 9
      (hheads ⟨6, by decide⟩).1 (hheads ⟨6, by decide⟩).2 ht6
  have ht9 := quad_low (iterPairs s L 9).2 (iterPairs s L 9).1
    (hw 9) hterminal
  have hcand := candidate_of_rows row (s 3) (encode9 boundary)
    hrow0 hstep hp1 hp2 hp3 hp4 hp5 hp6 ht9
  dsimp only [row, quad] at hcand
  have hx : s 3 < 19 := by
    have h := ha.2.2.1 3 (by omega)
    omega
  exact candidate_support ⟨s 3, hx⟩ ⟨encode9 boundary, hcode⟩
    ((iterPairs s L 6).2 3) hcand

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical.nine_step_fourth_column_support

end P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical
