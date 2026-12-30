import P196.Direct196Nongrowth.OneNineClockFrontier

/-! SOURCE_ONLY_UNCOMPILED.
Complete SAME-tuple k=3, E1 != 9 refinement.
The25 necessary head tuples do not assert reachability or exclude full words. -/
namespace Direct196Nongrowth.K3NotNineHeadRefinement
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open Direct196Nongrowth.OneNineClockFrontier
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Five groups containing25 tuples (G0,G1,E0,E1,D0). -/
def HeadCases (a b x z y : Nat) : Prop :=
  (a = 10 ∧ x = 1 ∧
    ((y = 4 ∧
      ((b = 0 ∧ z = 1) ∨ ((b = 1 ∨ b = 10) ∧ z = 2) ∨
        (b = 9 ∧ (z = 0 ∨ z = 1)))) ∨
     (y = 5 ∧
      (((b = 3 ∨ b = 12) ∧ z = 4) ∨
       ((b = 4 ∨ b = 13) ∧ z = 5) ∨
       ((b = 5 ∨ b = 14) ∧ z = 6) ∨
       ((b = 6 ∨ b = 15) ∧ z = 7))) ∨
     (b = 18 ∧ z = 10 ∧ y = 6))) ∨
  (a = 11 ∧ x = 2 ∧
    ((y = 8 ∧
      ((b = 0 ∧ z = 2) ∨ (b = 9 ∧ (z = 1 ∨ z = 2)))) ∨
     (y = 9 ∧
      (((b = 2 ∨ b = 11) ∧ z = 4) ∨
       ((b = 3 ∨ b = 12) ∧ z = 5) ∨
       ((b = 4 ∨ b = 13) ∧ z = 6) ∨
       ((b = 5 ∨ b = 14) ∧ z = 7)))))

private theorem scalar_incoming_ten
    (b z r : Nat) (hb : b ≤ 18) (hr : r ≤ 1)
    (hz : z + 10 * ((b + 1) / 10 + 1) = b + 10 + 1 + (b + r) / 10) :
    (b ≤ 8 ∧ z = b + 1) ∨
    (b = 9 ∧ (z = 0 ∨ z = 1)) ∨
    (10 ≤ b ∧ z + 8 = b) := by
  by_cases h8 : b ≤ 8
  · have hq1 : (b + 1) / 10 = 0 := by omega
    have hq2 : (b + r) / 10 = 0 := by omega
    rw [hq1, hq2] at hz
    exact Or.inl ⟨h8, by omega⟩
  · by_cases h9 : b = 9
    · subst b
      have hq : (9 + r) / 10 ≤ 1 := by omega
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · have hq1 : (b + 1) / 10 = 1 := by omega
      have hq2 : (b + r) / 10 = 1 := by omega
      rw [hq1, hq2] at hz
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)

#check scalar_incoming_ten

private theorem scalar_incoming_eleven
    (b z r : Nat) (hb : b ≤ 18) (hr : r ≤ 1)
    (hz : z + 10 * ((b + 1) / 10 + 1) = b + 11 + 1 + (b + r) / 10) :
    (b ≤ 8 ∧ z = b + 2) ∨
    (b = 9 ∧ (z = 1 ∨ z = 2)) ∨
    (10 ≤ b ∧ z + 7 = b) := by
  by_cases h8 : b ≤ 8
  · have hq1 : (b + 1) / 10 = 0 := by omega
    have hq2 : (b + r) / 10 = 0 := by omega
    rw [hq1, hq2] at hz
    exact Or.inl ⟨h8, by omega⟩
  · by_cases h9 : b = 9
    · subst b
      have hq : (9 + r) / 10 ≤ 1 := by omega
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
    · have hq1 : (b + 1) / 10 = 1 := by omega
      have hq2 : (b + r) / 10 = 1 := by omega
      rw [hq1, hq2] at hz
      exact Or.inr (Or.inr ⟨by omega, by omega⟩)

#check scalar_incoming_eleven

private theorem scalar_post_low
    (x z v w y s u : Nat) (hz : z ≤ 2) (hs : s ≤ 1) (hu : u ≤ 1)
    (hv : v = 2 * x + (z + s) / 10)
    (hw : w = z % 10 + (z + s) % 10)
    (hy : y = 2 * v + (w + u) / 10)
    (hg : DoubleLowGuard z s u) : y = 4 * x := by
  have hzCases : z = 0 ∨ z = 1 ∨ z = 2 := by omega
  have hsCases : s = 0 ∨ s = 1 := by omega
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases hzCases with rfl | rfl | rfl <;>
    rcases hsCases with rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    simp_all [DoubleLowGuard] <;>
    omega

#check scalar_post_low

private theorem scalar_post_middle
    (x z v w y s u : Nat) (hz4 : 4 ≤ z) (hz7 : z ≤ 7)
    (hs : s ≤ 1) (hu : u ≤ 1)
    (hv : v = 2 * x + (z + s) / 10)
    (hw : w = z % 10 + (z + s) % 10)
    (hy : y = 2 * v + (w + u) / 10)
    (hg : DoubleLowGuard z s u) : y = 4 * x + 1 := by
  have hzCases : z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by omega
  have hsCases : s = 0 ∨ s = 1 := by omega
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases hzCases with rfl | rfl | rfl | rfl <;>
    rcases hsCases with rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    simp_all [DoubleLowGuard] <;>
    omega

#check scalar_post_middle

private theorem scalar_post_high
    (x z v w y s u : Nat) (hz10 : 10 ≤ z) (hz11 : z ≤ 11)
    (hs : s ≤ 1) (hu : u ≤ 1)
    (hv : v = 2 * x + (z + s) / 10)
    (hw : w = z % 10 + (z + s) % 10)
    (hy : y = 2 * v + (w + u) / 10)
    (hg : DoubleLowGuard z s u) : y = 4 * x + 2 := by
  have hzCases : z = 10 ∨ z = 11 := by omega
  have hsCases : s = 0 ∨ s = 1 := by omega
  have huCases : u = 0 ∨ u = 1 := by omega
  rcases hzCases with rfl | rfl <;>
    rcases hsCases with rfl | rfl <;>
    rcases huCases with rfl | rfl <;>
    simp_all [DoubleLowGuard] <;>
    omega

#check scalar_post_high

private theorem scalar_post_cases
    (x z v w y s u : Nat) (hz : z ≤ 11) (hs : s ≤ 1) (hu : u ≤ 1)
    (hv : v = 2 * x + (z + s) / 10)
    (hw : w = z % 10 + (z + s) % 10)
    (hy : y = 2 * v + (w + u) / 10)
    (hg : DoubleLowGuard z s u) (hnine : z ≠ 9) :
    (z ≤ 2 ∧ y = 4 * x) ∨
    (4 ≤ z ∧ z ≤ 7 ∧ y = 4 * x + 1) ∨
    (10 ≤ z ∧ z ≤ 11 ∧ y = 4 * x + 2) := by
  have hn3 : z ≠ 3 := by
    intro he
    rw [he] at hg
    simp [DoubleLowGuard] at hg
  have hn8 : z ≠ 8 := by
    intro he
    rw [he] at hg
    simp [DoubleLowGuard] at hg
  have hgroups : z ≤ 2 ∨ (4 ≤ z ∧ z ≤ 7) ∨ (10 ≤ z ∧ z ≤ 11) := by omega
  rcases hgroups with h | h | h
  · exact Or.inl ⟨h, scalar_post_low x z v w y s u h hs hu hv hw hy hg⟩
  · exact Or.inr (Or.inl ⟨h.1, h.2,
      scalar_post_middle x z v w y s u h.1 h.2 hs hu hv hw hy hg⟩)
  · exact Or.inr (Or.inr ⟨h.1, h.2,
      scalar_post_high x z v w y s u h.1 h.2 hs hu hv hw hy hg⟩)

#check scalar_post_cases

private theorem scalar_assemble_ten
    (b z y : Nat) (hb : b ≤ 18)
    (hi : (b ≤ 8 ∧ z = b + 1) ∨
      (b = 9 ∧ (z = 0 ∨ z = 1)) ∨ (10 ≤ b ∧ z + 8 = b))
    (hp : (z ≤ 2 ∧ y = 4) ∨
      (4 ≤ z ∧ z ≤ 7 ∧ y = 5) ∨ (10 ≤ z ∧ z ≤ 11 ∧ y = 6)) :
    HeadCases 10 b 1 z y := by
  apply Or.inl
  refine ⟨rfl, rfl, ?_⟩
  rcases hp with ⟨hz2, hy⟩ | ⟨hz4, hz7, hy⟩ | ⟨hz10, hz11, hy⟩
  · apply Or.inl
    refine ⟨hy, ?_⟩
    rcases hi with ⟨hb8, he⟩ | ⟨hb9, he⟩ | ⟨hb10, he⟩
    · have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with h0 | h1
      · exact Or.inl ⟨h0, by omega⟩
      · exact Or.inr (Or.inl ⟨Or.inl h1, by omega⟩)
    · exact Or.inr (Or.inr ⟨hb9, he⟩)
    · have h10 : b = 10 := by omega
      exact Or.inr (Or.inl ⟨Or.inr h10, by omega⟩)
  · apply Or.inr
    apply Or.inl
    refine ⟨hy, ?_⟩
    have hpair : b + 1 = z ∨ b = z + 8 := by
      rcases hi with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;> omega
    have hzCases : z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by omega
    rcases hzCases with h4 | h5 | h6 | h7
    · exact Or.inl ⟨by omega, h4⟩
    · exact Or.inr (Or.inl ⟨by omega, h5⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h6⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, h7⟩))
  · have h18 : b = 18 := by
      rcases hi with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;> omega
    have hz10' : z = 10 := by
      rcases hi with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;> omega
    exact Or.inr (Or.inr ⟨h18, hz10', hy⟩)

#check scalar_assemble_ten

private theorem scalar_assemble_eleven
    (b z y : Nat) (hb : b ≤ 18) (hy9 : y ≤ 9)
    (hi : (b ≤ 8 ∧ z = b + 2) ∨
      (b = 9 ∧ (z = 1 ∨ z = 2)) ∨ (10 ≤ b ∧ z + 7 = b))
    (hp : (z ≤ 2 ∧ y = 8) ∨
      (4 ≤ z ∧ z ≤ 7 ∧ y = 9) ∨ (10 ≤ z ∧ z ≤ 11 ∧ y = 10)) :
    HeadCases 11 b 2 z y := by
  apply Or.inr
  refine ⟨rfl, rfl, ?_⟩
  rcases hp with ⟨hz2, hy⟩ | ⟨hz4, hz7, hy⟩ | ⟨hz10, hz11, hy⟩
  · apply Or.inl
    refine ⟨hy, ?_⟩
    rcases hi with ⟨hb8, he⟩ | ⟨hb9, he⟩ | ⟨hb10, he⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨hb9, he⟩
    · exact False.elim (by omega)
  · apply Or.inr
    refine ⟨hy, ?_⟩
    have hpair : b + 2 = z ∨ b = z + 7 := by
      rcases hi with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;> omega
    have hzCases : z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 := by omega
    rcases hzCases with h4 | h5 | h6 | h7
    · exact Or.inl ⟨by omega, h4⟩
    · exact Or.inr (Or.inl ⟨by omega, h5⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, h6⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, h7⟩))
  · exact False.elim (by omega)

#check scalar_assemble_eleven

private theorem scalar_head_cases
    (a b x z v w y r s u : Nat)
    (ha : a = 10 ∨ a = 11) (hb : b ≤ 18)
    (hr : r ≤ 1) (hs : s ≤ 1) (hu : u ≤ 1)
    (hx : x + 9 = a)
    (hz : z + 10 * ((b + 1) / 10 + 1) = b + a + 1 + (b + r) / 10)
    (hv : v = 2 * x + (z + s) / 10)
    (hw : w = z % 10 + (z + s) % 10)
    (hy : y = 2 * v + (w + u) / 10)
    (hz0 : (x + (z + s) / 10) / 10 = 0)
    (hv0 : (v + (w + u) / 10) / 10 = 0)
    (hy9 : y ≤ 9) (hg : DoubleLowGuard z s u) (hnine : z ≠ 9) :
    HeadCases a b x z y := by
  rcases ha with ha | ha
  · subst a
    have hx1 : x = 1 := by omega
    subst x
    have hi := scalar_incoming_ten b z r hb hr hz
    have hz11 : z ≤ 11 := by
      rcases hi with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;> omega
    have hp := scalar_post_cases 1 z v w y s u hz11 hs hu hv hw hy hg hnine
    change (z ≤ 2 ∧ y = 4) ∨
      (4 ≤ z ∧ z ≤ 7 ∧ y = 5) ∨ (10 ≤ z ∧ z ≤ 11 ∧ y = 6) at hp
    exact scalar_assemble_ten b z y hb hi hp
  · subst a
    have hx2 : x = 2 := by omega
    subst x
    have hi := scalar_incoming_eleven b z r hb hr hz
    have hz11 : z ≤ 11 := by
      rcases hi with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;> omega
    have hp := scalar_post_cases 2 z v w y s u hz11 hs hu hv hw hy hg hnine
    change (z ≤ 2 ∧ y = 8) ∨
      (4 ≤ z ∧ z ≤ 7 ∧ y = 9) ∨ (10 ≤ z ∧ z ≤ 11 ∧ y = 10) at hp
    exact scalar_assemble_eleven b z y hb hy9 hi hp

#check scalar_head_cases


/-- Small arithmetic interfaces isolate the physical endpoint from its large context. -/
private theorem r3_outer_zero_low (a b : Nat)
    (hz : (a + b) / 10 = 0) : a / 10 = 0 := by
  omega

private theorem r3_two_maps_bounds (x v y s u : Nat)
    (hv : v = 2 * x + s) (hy : y = 2 * v + u) (hy9 : y ≤ 9) :
    x ≤ 2 ∧ v ≤ 4 := by
  omega

private theorem r3_growing_outer_cases (a x b : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1) (hterminal : (a + b) / 10 = 1)
    (hx2 : x ≤ 2) (hx : x + 10 * (a / 10) = a + 1) :
    (a = 10 ∧ x = 1) ∨ (a = 11 ∧ x = 2) := by
  omega

private theorem last_carry (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    carry q L = (q 0 + carry q (L - 1)) / 10 := by
  have he : L = L - 1 + 1 := by omega
  have ho : q 0 = q (L - 1) := by simpa only [Nat.sub_zero] using hs 0 hL
  calc
    carry q L = carry q (L - 1 + 1) := congrArg (carry q) he
    _ = (q (L - 1) + carry q (L - 1)) / 10 := rfl
    _ = (q 0 + carry q (L - 1)) / 10 := by rw [← ho]

#check last_carry

private theorem penultimate_carry (q : Nat → Nat) (L : Nat)
    (hL : 2 ≤ L) (hs : ∀ i, i < L → q i = q (L - 1 - i)) :
    carry q (L - 1) = (q 1 + carry q (L - 2)) / 10 := by
  have he : L - 1 = L - 2 + 1 := by omega
  have hi : L - 1 - 1 = L - 2 := by omega
  have ho : q 1 = q (L - 2) := by simpa only [hi] using hs 1 (by omega)
  calc
    carry q (L - 1) = carry q (L - 2 + 1) := congrArg (carry q) he
    _ = (q (L - 2) + carry q (L - 2)) / 10 := rfl
    _ = (q 1 + carry q (L - 2)) / 10 := by rw [← ho]

#check penultimate_carry

/-- Every premise of the full original leaf remains on this SAME tuple.
Every possible full witness receives one of25 joined head tuples.
No width cutoff, detached predecessor or E1=9 premise is added. -/
theorem full_leaf_head_cases
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hfinal : carry (columnSum d L) L = 0)
    (hlow : ∀ i, i < L → columnSum d L i ≤ 9)
    (hg : Canonical (orbit 196 (t - 3)) g W)
    (hgrow : carry (columnSum g W) W = 1)
    (hlater : ∀ s, t - 3 < s → s ≤ t →
      ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit 196 s) f K →
        carry (columnSum f K) K = 0)
    (hfull : OneNineClockProfiledRun t L 3 W d e g)
    (hnine : columnSum e L 1 ≠ 9) :
    HeadCases (columnSum g W 0) (columnSum g W 1)
      (columnSum e L 0) (columnSum e L 1) (columnSum d L 0) := by
  have _common := And.intro ht (And.intro hcan (And.intro hfirst hpal))
  have _physical := And.intro hfinal hlater
  let G := columnSum g W
  let E := columnSum e L
  let Q := nextColumns E L
  let D := nextColumns Q L
  change carry G W = 1 at hgrow
  have hp := hfull.previous.original.entry.full.profiled
  have run := hp.run
  obtain ⟨a, A, ha, hA, _⟩ := DecimalWidthGrowth.numeric196_width_bounds (t - 3)
  have hWA : W = A :=
    (DecimalPrefixObstruction.canonical_columns_agree
      (orbit 196 (t - 3)) g a W A hg ha).1
  have hW : 2 ≤ W := by omega
  have hWL := hfull.previous.original.entry.incoming_width
  have hL : 3 ≤ L := by omega
  have hW0 : 0 < W := Nat.lt_of_lt_of_le (by decide : 0 < 2) hW
  have hW1 : 1 < W := Nat.lt_of_lt_of_le (by decide : 1 < 2) hW
  have hL0 : 0 < L := Nat.lt_of_lt_of_le (by decide : 0 < 3) hL
  have hL1 : 1 < L := Nat.lt_of_lt_of_le (by decide : 1 < 3) hL
  have hL2 : 2 ≤ L := Nat.le_trans (by decide : 2 ≤ 3) hL
  have hGbound : ∀ i, i < W → G i ≤ 18 := columnSum_bounded g W hg.2.1
  have hEbound : ∀ i, i < L → E i ≤ 18 := columnSum_bounded e L run.start.2.1
  have hGsym : ∀ i, i < W → G i = G (W - 1 - i) := columnSum_symmetric g W
  have hEsym : ∀ i, i < L → E i = E (L - 1 - i) := columnSum_symmetric e L
  obtain ⟨hEzero, hQzero', _, _⟩ := run.literal_carries t L 3 d e
  change carry E L = 0 at hEzero
  have hQzero : carry Q L = 0 := hQzero' (by decide)
  have hQeq : Q = columnSum (output E) L := by
    funext i
    simp only [Q, nextColumns, hEzero, if_true]
  have hQbound : ∀ i, i < L → Q i ≤ 18 := by
    rw [hQeq]
    exact columnSum_bounded (output E) L (fun i _ => output_bounded E i)
  have hQsym : ∀ i, i < L → Q i = Q (L - 1 - i) := by
    rw [hQeq]
    exact columnSum_symmetric (output E) L
  have hDcolumns : ∀ i, i < L → D i = columnSum d L i := by
    intro i hi
    simpa only [iterPairs, nextWidth, hEzero, if_true] using run.final_columns i hi
  have hDlow : D 0 ≤ 9 := by
    rw [hDcolumns 0 hL0]
    exact hlow 0 hL0
  have hEG0 := hfull.previous.original.entry.incoming_columns 0 (by omega)
  have hEG1 := hfull.previous.original.entry.incoming_columns 1 (by omega)
  change nextColumns G W 0 = E 0 at hEG0
  change nextColumns G W 1 = E 1 at hEG1
  have hGlow : carry G 1 = G 0 / 10 := by simp only [carry, Nat.add_zero]
  have hElo : carry E 1 = E 0 / 10 := by simp only [carry, Nat.add_zero]
  have hQlo : carry Q 1 = Q 0 / 10 := by simp only [carry, Nat.add_zero]
  have hGh := carry_bounded G W hGbound (W - 1) (Nat.sub_le W 1)
  have hEh := carry_bounded E L hEbound (L - 1) (Nat.sub_le L 1)
  have hQh := carry_bounded Q L hQbound (L - 1) (Nat.sub_le L 1)
  have hGt := last_carry G W hW0 hGsym
  have hEt := last_carry E L hL0 hEsym
  have hQt := last_carry Q L hL0 hQsym
  have hElo0 : carry E 1 = 0 :=
    hElo.trans (r3_outer_zero_low (E 0) (carry E (L - 1))
      (hEt.symm.trans hEzero))
  have hQlo0 : carry Q 1 = 0 :=
    hQlo.trans (r3_outer_zero_low (Q 0) (carry Q (L - 1))
      (hQt.symm.trans hQzero))
  have hEzero0 : carry E 0 = 0 := rfl
  have hQzero0 : carry Q 0 = 0 := rfl
  have hQ0 := next_column_no_overflow E L 0 hL0 hEsym hEzero
  change Q 0 + 10 * (carry E 1 + carry E (L - 0)) =
    2 * E 0 + carry E 0 + carry E (L - 1 - 0) at hQ0
  simp only [Nat.sub_zero, hElo0, hEzero, hEzero0,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hQ0
  have hD0 := next_column_no_overflow Q L 0 hL0 hQsym hQzero
  change D 0 + 10 * (carry Q 1 + carry Q (L - 0)) =
    2 * Q 0 + carry Q 0 + carry Q (L - 1 - 0) at hD0
  simp only [Nat.sub_zero, hQlo0, hQzero, hQzero0,
    Nat.add_zero, Nat.zero_add, Nat.mul_zero] at hD0
  have hSmall := r3_two_maps_bounds (E 0) (Q 0) (D 0)
    (carry E (L - 1)) (carry Q (L - 1)) hQ0 hD0 hDlow
  have hE0small : E 0 ≤ 2 := hSmall.1
  have hQ0small : Q 0 ≤ 4 := hSmall.2
  have hGouter := next_column_overflow_outer G W hW0 hgrow
  rw [hEG0, hGlow] at hGouter
  have houter : (G 0 = 10 ∧ E 0 = 1) ∨ (G 0 = 11 ∧ E 0 = 2) :=
    r3_growing_outer_cases (G 0) (E 0) (carry G (W - 1))
      (hGbound 0 hW0) hGh (hGt.symm.trans hgrow) hE0small hGouter
  have hGlow1 : carry G 1 = 1 := hGlow.trans (by
    rcases houter with ⟨ha,hx⟩ | ⟨ha,hx⟩
    · rw [ha]
      decide
    · rw [ha]
      decide)
  have hG2 : carry G 2 = (G 1 + 1) / 10 := by
    change (G 1 + carry G 1) / 10 = _
    rw [hGlow1]
  have hGpen := penultimate_carry G W hW hGsym
  have hEpen := penultimate_carry E L hL2 hEsym
  have hQpen := penultimate_carry Q L hL2 hQsym
  have hGinner := carry_bounded G W hGbound (W - 2) (Nat.sub_le W 2)
  have hEinner := carry_bounded E L hEbound (L - 2) (Nat.sub_le L 2)
  have hQinner := carry_bounded Q L hQbound (L - 2) (Nat.sub_le L 2)
  have hGin := next_column_overflow_interior G W 1 (by decide) hW1 hGsym hgrow
  have hWlast : W - 1 + 1 = W :=
    Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hW)
  simp only [hEG1, Nat.sub_self, hWlast, hG2, hgrow, hGlow1] at hGin
  have hQone := next_column_eq_image E L 1 hL1 hEsym hEzero
  change Q 1 = image (E 1) (carry E 1) (carry E (L - 1 - 1)) at hQone
  have hidx : L - 1 - 1 = L - 2 := by simp only [Nat.sub_sub]
  simp only [hElo0, hidx, image, Nat.add_zero] at hQone
  have hguard := (hp.three (by rfl) 1 hL1).1
  change DoubleLowGuard (E 1)
    (carry E 1 + carry E (L - 1 - 1))
    (carry Q 1 + carry Q (L - 1 - 1)) at hguard
  simp only [hElo0, hQlo0, hidx, Nat.zero_add] at hguard
  have hQlinear : Q 0 = 2 * E 0 + (E 1 + carry E (L - 2)) / 10 := by
    simpa only [hEpen] using hQ0
  have hDlinear : D 0 = 2 * Q 0 + (Q 1 + carry Q (L - 2)) / 10 := by
    simpa only [hQpen] using hD0
  have hz : E 1 + 10 * ((G 1 + 1) / 10 + 1) =
      G 1 + G 0 + 1 + (G 1 + carry G (W - 2)) / 10 := by
    simpa only [hGpen] using hGin
  have haHead : G 0 = 10 ∨ G 0 = 11 :=
    houter.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hxHead : E 0 + 9 = G 0 := by
    rcases houter with ⟨ha,hx⟩ | ⟨ha,hx⟩
    · rw [ha,hx]
      decide
    · rw [ha,hx]
      decide
  have hETerminal : (E 0 + (E 1 + carry E (L - 2)) / 10) / 10 = 0 := by
    simpa only [hEpen] using (hEt.symm.trans hEzero)
  have hQTerminal : (Q 0 + (Q 1 + carry Q (L - 2)) / 10) / 10 = 0 := by
    simpa only [hQpen] using (hQt.symm.trans hQzero)
  have hcase := scalar_head_cases (G 0) (G 1) (E 0) (E 1)
    (Q 0) (Q 1) (D 0) (carry G (W - 2)) (carry E (L - 2)) (carry Q (L - 2))
    haHead (hGbound 1 hW1) hGinner hEinner hQinner hxHead
    hz hQlinear hQone hDlinear hETerminal hQTerminal hDlow hguard hnine
  rw [hDcolumns 0 hL0] at hcase
  exact hcase

#print axioms full_leaf_head_cases

end Direct196Nongrowth.K3NotNineHeadRefinement
