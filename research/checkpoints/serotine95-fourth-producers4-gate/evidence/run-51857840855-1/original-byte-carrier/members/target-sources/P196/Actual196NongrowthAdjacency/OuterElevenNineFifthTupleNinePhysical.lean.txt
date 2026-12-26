import P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment
import P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical
import P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport
import P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic
import P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNinePhysical

open DecimalDigits FoldedDecimal
open OverflowCarryNormalization CarryHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
The complete necessary Q9 fifth-tuple cover for one SAME physical history.
Only the original eight history premises and the row-six fourth equality
are assumed. No saved table membership or extra width premise is used.
All source and dependency native statuses are recorded outside this file.
-/

private theorem ng_formulas (q : Nat → Nat) (L c l2 l3 : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hthird : q 2 = c) (hl2 : carry q 2 = l2) (hl3 : carry q 3 = l3)
    (hg : carry q L = 0) :
    nextColumns q L 2 =
        (c + l2) % 10 + (c + (q 3 + carry q (L - 4)) / 10) % 10 ∧
    nextColumns q L 3 =
        (q 3 + l3) % 10 + (q 3 + carry q (L - 4)) % 10 := by
  have hcut2 : L - 1 - 2 = L - 3 := by omega
  have hcut3 : L - 1 - 3 = L - 4 := by omega
  have hh : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [hcut3] using
      (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  have he2 := folded_emission_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have he3 := folded_emission_no_overflow q L 3 (by omega) ha.2.2.2.1 hg
  constructor
  · simpa only [hcut2, hthird, hl2, hh] using he2
  · simpa only [hcut3, hl3] using he3

private theorem g_formula (q : Nat → Nat) (L c l3 : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (hthird : q 2 = c) (hl3 : carry q 3 = l3)
    (hg : carry q L = 1) :
    nextColumns q L 3 =
      (q 3 + l3) % 10 + (c + (q 3 + carry q (L - 4)) / 10) % 10 := by
  have hcut2 : L - 1 - 2 = L - 3 := by omega
  have hcut3 : L - 1 - 3 = L - 4 := by omega
  have hh : carry q (L - 3) =
      (q 3 + carry q (L - 4)) / 10 := by
    simpa only [hcut3] using
      (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  have hd : extended q L (L - 3) =
      (q 2 + carry q (L - 3)) % 10 := by
    simpa only [hcut2] using
      folded_delay_update q L 2 (by omega) ha.2.2.2.1
  have he := folded_emission_overflow q L 3 (by omega) hg
  simpa only [hd, hthird, hl3, hh] using he

private theorem high_chain (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L) :
    carry q (L - 3) = (q 3 + carry q (L - 4)) / 10 ∧
    carry q (L - 2) = (q 2 + carry q (L - 3)) / 10 ∧
    carry q (L - 1) = (q 1 + carry q (L - 2)) / 10 := by
  have h3 : L - 1 - 3 = L - 4 := by omega
  have h2 : L - 1 - 2 = L - 3 := by omega
  have h1 : L - 1 - 1 = L - 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simpa only [h3] using
      (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
  · simpa only [h2] using
      (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  · simpa only [h1] using
      (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2

private theorem growth_1199 (q : Nat → Nat) (L b : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : q 0 = 11) (h1 : q 1 = 9) (h2 : q 2 = 9) (h3 : q 3 = 9)
    (hb : carry q (L - 4) = b) (hbnd : b ≤ 1)
    (hg : carry q L = 1) :
    nextColumns q L 0 = 2 ∧ nextColumns q L 1 = 1 + b ∧
    nextColumns q L 2 + 9 * b = 9 ∧
    nextColumns q L 3 + 9 * b = 9 := by
  obtain ⟨hh3, hh2, hh1⟩ := high_chain q L ha hL
  rw [h3, hb] at hh3
  have hhi3 : carry q (L - 3) = b := by omega
  rw [h2, hhi3] at hh2
  have hhi2 : carry q (L - 2) = b := by omega
  rw [h1, hhi2] at hh1
  have hhi1 : carry q (L - 1) = b := by omega
  have hl1 : carry q 1 = 1 := by simp [carry, h0]
  have hl2 : carry q 2 = 1 := by simp [carry, h0, h1]
  have hl3 : carry q 3 = 1 := by simp [carry, h0, h1, h2]
  have hl4 : carry q 4 = 1 := by simp [carry, h0, h1, h2, h3]
  have hi1 : L - 1 + 1 = L := by omega
  have hi2 : L - 2 + 1 = L - 1 := by omega
  have hi3 : L - 3 + 1 = L - 2 := by omega
  have he0 := next_column_overflow_outer q L ha.1 hg
  have he1 := next_column_overflow_interior q L 1 (by decide)
    (by omega) ha.2.2.2.1 hg
  have he2 := next_column_overflow_interior q L 2 (by decide)
    (by omega) ha.2.2.2.1 hg
  have he3 := next_column_overflow_interior q L 3 (by decide)
    (by omega) ha.2.2.2.1 hg
  rw [hl1, h0] at he0
  rw [hi1, hl2, hg, h1, h0, hl1, hhi1] at he1
  rw [hi2, hl3, hhi1, h2, h1, hl2, hhi2] at he2
  rw [hi3, hl4, hhi2, h3, h2, hl3, hhi3] at he3
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem nongrowth_2199_general (q : Nat → Nat) (L b : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : q 0 = 2) (h1 : q 1 = 1) (h2 : q 2 = 9) (h3 : q 3 = 9)
    (hb : carry q (L - 4) = b) (hbnd : b ≤ 1) (hg : carry q L = 0) :
    nextColumns q L 0 = 4 ∧ nextColumns q L 1 = 2 + b ∧
    nextColumns q L 2 + 9 * b = 18 ∧ nextColumns q L 3 + 9 * b = 18 := by
  obtain ⟨hh3, hh2, hh1⟩ := high_chain q L ha hL
  rw [h3, hb] at hh3
  have hhi3 : carry q (L - 3) = b := by omega
  rw [h2, hhi3] at hh2
  have hhi2 : carry q (L - 2) = b := by omega
  rw [h1, hhi2] at hh1
  have hhi1 : carry q (L - 1) = 0 := by omega
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by simp [carry, h0]
  have hl2 : carry q 2 = 0 := by simp [carry, h0, h1]
  have hl3 : carry q 3 = 0 := by simp [carry, h0, h1, h2]
  have hl4 : carry q 4 = 0 := by simp [carry, h0, h1, h2, h3]
  have hi1 : L - 1 - 1 = L - 2 := by omega
  have hi2 : L - 1 - 2 = L - 3 := by omega
  have hi3 : L - 1 - 3 = L - 4 := by omega
  have he0 := next_column_no_overflow q L 0 (by omega) ha.2.2.2.1 hg
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have he3 := next_column_no_overflow q L 3 (by omega) ha.2.2.2.1 hg
  simp only [Nat.sub_zero] at he0
  rw [hl1, hg, h0, hl0, hhi1] at he0
  rw [hi1, hl2, hhi1, h1, hl1, hhi2] at he1
  rw [hi2, hl3, hhi2, h2, hl2, hhi3] at he2
  rw [hi3, hl4, hhi3, h3, hl3, hb] at he3
  exact ⟨by omega, by omega, by omega, by omega⟩


private theorem nongrowth_2200_general (q : Nat → Nat) (L b : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : q 0 = 2) (h1 : q 1 = 2) (h2 : q 2 = 0) (h3 : q 3 = 0)
    (hb : carry q (L - 4) = b) (hbnd : b ≤ 1) (hg : carry q L = 0) :
    nextColumns q L 0 = 4 ∧ nextColumns q L 1 = 4 ∧
    nextColumns q L 2 = 0 ∧ nextColumns q L 3 = b := by
  obtain ⟨hh3, hh2, hh1⟩ := high_chain q L ha hL
  rw [h3, hb] at hh3
  have hhi3 : carry q (L - 3) = 0 := by omega
  rw [h2, hhi3] at hh2
  have hhi2 : carry q (L - 2) = 0 := by omega
  rw [h1, hhi2] at hh1
  have hhi1 : carry q (L - 1) = 0 := by omega
  have hl0 : carry q 0 = 0 := rfl
  have hl1 : carry q 1 = 0 := by simp [carry, h0]
  have hl2 : carry q 2 = 0 := by simp [carry, h0, h1]
  have hl3 : carry q 3 = 0 := by simp [carry, h0, h1, h2]
  have hl4 : carry q 4 = 0 := by simp [carry, h0, h1, h2, h3]
  have hi1 : L - 1 - 1 = L - 2 := by omega
  have hi2 : L - 1 - 2 = L - 3 := by omega
  have hi3 : L - 1 - 3 = L - 4 := by omega
  have he0 := next_column_no_overflow q L 0 (by omega) ha.2.2.2.1 hg
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hg
  have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hg
  have he3 := next_column_no_overflow q L 3 (by omega) ha.2.2.2.1 hg
  simp only [Nat.sub_zero] at he0
  rw [hl1, hg, h0, hl0, hhi1] at he0
  rw [hi1, hl2, hhi1, h1, hl1, hhi2] at he1
  rw [hi2, hl3, hhi2, h2, hl2, hhi3] at he2
  rw [hi3, hl4, hhi3, h3, hl3, hb] at he3
  exact ⟨by omega, by omega, by omega, by omega⟩



private theorem forbidden_421818 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 4 ≤ L)
    (h0 : q 0 = 4) (h1 : q 1 = 2) (h2 : q 2 = 18) (h3 : q 3 = 18)
    (hb : carry q (L - 4) ≤ 1) (hg : carry q L = 0) :
    nextColumns q L 2 = 17 := by
  have hl2 : carry q 2 = 0 := by simp [carry, h0, h1]
  have hl3 : carry q 3 = 1 := by simp [carry, h0, h1, h2]
  have hh := (ng_formulas q L 18 0 1 ha hL h2 hl2 hl3 hg).1
  have hq : (18 + carry q (L - 4)) / 10 = 1 := by omega
  rw [h3, hq] at hh
  exact hh

private theorem terminal_nine_cut (b v : Nat) (_b : b ≤ 1) (_v : v ≤ 9)
    (_eq : v = 9 + (9 + b) % 10) : b = 1 := by omega

private theorem bit_div_zero (b : Nat) (_b : b ≤ 1) : b / 10 = 0 := by omega


private theorem scalar_window (n : Nat) (_lo : 10 ≤ n) (_hi : n < 20) :
    n % 10 + 10 = n := by
  have _q : n / 10 = 1 := by omega
  have _m := Nat.mod_add_div n 10
  omega

private theorem fourth_first (x0 x1 x2 b0 b1 : Nat)
    (_b0 : b0 ≤ 1) (_b1 : b1 ≤ 1) (_x1 : x1 ≤ 18)
    (_start : x0 = 2 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9)
    (_middle : x2 = 13 ∨ x2 = 17 ∨ x2 = 18)
    (_e0 : x1 = 2 * x0 + b0)
    (_e1 : x2 = (x1 + 1) % 10 + 8 + (x1 + b1) / 10) :
    (x0 = 2 ∧ x1 = 4 ∧ x2 = 13 ∧ b0 = 0) ∨
      (x0 = 6 ∧ x1 = 13 ∧ x2 = 13 ∧ b0 = 1) ∨
      (x0 = 4 ∧ x1 = 8 ∧ x2 = 17 ∧ b0 = 0) ∨
      (x0 = 8 ∧ x1 = 17 ∧ x2 = 17 ∧ b0 = 1) ∨
      (x0 = 9 ∧ x1 = 18 ∧ x2 = 18 ∧ b0 = 0) := by
  have _bits : b0 = 0 ∨ b0 = 1 := by omega
  rcases _start with rfl | rfl | rfl | rfl | rfl
  all_goals rcases _bits with rfl | rfl
  all_goals simp only [Nat.reduceMul, Nat.reduceAdd] at _e0
  all_goals subst x1
  all_goals omega

private theorem fourth_middle13 (x3 x4 b2 b3 : Nat)
    (_b2 : b2 ≤ 1) (_b3 : b3 ≤ 1)
    (_e2 : x3 = (13 + 1) % 10 + (13 + b2) % 10)
    (_e3 : x4 = (x3 + 1) % 10 + 6 + (x3 + b3) / 10) :
    x3 = 7 + b2 ∧ x4 = 14 + b2 := by
  have _m0 := scalar_window (13 + b2) (by omega) (by omega)
  have _x3 : x3 = 7 + b2 := by omega
  have _q : (x3 + b3) / 10 = 0 := by omega
  have _m1 : (x3 + 1) % 10 = x3 + 1 := Nat.mod_eq_of_lt (by omega)
  omega

private theorem fourth_middle17 (x3 x4 b2 b3 : Nat)
    (_b2 : b2 ≤ 1) (_b3 : b3 ≤ 1)
    (_end : x4 = 14 ∨ x4 = 15 ∨ x4 = 16)
    (_e2 : x3 = (17 + 1) % 10 + (17 + b2) % 10)
    (_e3 : x4 = (x3 + 1) % 10 + 6 + (x3 + b3) / 10) :
    x3 = 16 ∧ x4 = 14 ∧ b2 = 1 := by
  have _m0 := scalar_window (17 + b2) (by omega) (by omega)
  have _x3 : x3 = 15 + b2 := by omega
  have _q : (x3 + b3) / 10 = 1 := by omega
  have _m1 := scalar_window (x3 + 1) (by omega) (by omega)
  omega

private theorem fourth_tail (x4 x5 b4 b5 : Nat)
    (_b4 : b4 ≤ 1) (_b5 : b5 ≤ 1)
    (_start : x4 = 14 ∨ x4 = 15 ∨ x4 = 16)
    (_e4 : x5 = (x4 + 1) % 10 + (x4 + b4) % 10)
    (_cut : 10 ≤ x5 + b5)
    (_e5 : 9 = x5 % 10 + (x5 + b5) % 10) :
    (x4 = 14 ∧ x5 = 9 ∧ b4 = 0 ∧ b5 = 1) ∨
      (x4 = 16 ∧ x5 = 14 ∧ b4 = 1 ∧ b5 = 1) := by
  have _m0 := scalar_window (x4 + 1) (by omega) (by omega)
  have _m1 := scalar_window (x4 + b4) (by omega) (by omega)
  have _x5 : x5 + 19 = 2 * x4 + b4 := by omega
  have _m2 := scalar_window (x5 + b5) (by omega) (by omega)
  by_cases _lo : x5 < 10
  · have _m3 : x5 % 10 = x5 := Nat.mod_eq_of_lt _lo
    left
    omega
  · have _m3 := scalar_window x5 (by omega) (by omega)
    right
    omega

private theorem fourth_tail_projection (x4 x5 b4 b5 : Nat)
    (_tail : (x4 = 14 ∧ x5 = 9 ∧ b4 = 0 ∧ b5 = 1) ∨
      (x4 = 16 ∧ x5 = 14 ∧ b4 = 1 ∧ b5 = 1)) :
    x4 = 14 ∨ x4 = 16 := by omega

private theorem fourth_middle13_finish (x3 x4 b2 : Nat)
    (_b2 : b2 ≤ 1) (_x3 : x3 = 7 + b2) (_x4 : x4 = 14 + b2)
    (_tail : x4 = 14 ∨ x4 = 16) : x3 = 7 ∧ x4 = 14 ∧ b2 = 0 := by
  omega

private theorem fourth_tail_low (x4 x5 b4 b5 : Nat)
    (_x4 : x4 = 14)
    (_tail : (x4 = 14 ∧ x5 = 9 ∧ b4 = 0 ∧ b5 = 1) ∨
      (x4 = 16 ∧ x5 = 14 ∧ b4 = 1 ∧ b5 = 1)) :
    x5 = 9 ∧ b4 = 0 ∧ b5 = 1 := by omega

private theorem three_top_bits (b2 b4 b5 : Nat)
    (_b2 : b2 ≤ 1) (_b4 : b4 ≤ 1) (_b5 : b5 ≤ 1)
    (_eq : 9 = 2 + 4 * b2 + 2 * b4 + b5) :
    b2 = 1 ∧ b4 = 1 ∧ b5 = 1 := by omega

private theorem fourth_trace
    (x0 x1 x2 x3 x4 x5 x6 b0 b1 b2 b3 b4 b5 : Nat)
    (_b0 : b0 ≤ 1) (_b1 : b1 ≤ 1) (_b2 : b2 ≤ 1)
    (_b3 : b3 ≤ 1) (_b4 : b4 ≤ 1) (_b5 : b5 ≤ 1)
    (_x1 : x1 ≤ 18)
    (_start : x0 = 2 ∨ x0 = 4 ∨ x0 = 6 ∨ x0 = 8 ∨ x0 = 9)
    (_middle : x2 = 13 ∨ x2 = 17 ∨ x2 = 18)
    (_later : x4 = 14 ∨ x4 = 15 ∨ x4 = 16)
    (_cut0 : x0 + b0 < 10)
    (_e0 : x1 = 2 * x0 + b0)
    (_e1 : x2 = (x1 + 1) % 10 + 8 + (x1 + b1) / 10)
    (_e2 : x3 = (x2 + 1) % 10 + (x2 + b2) % 10)
    (_e3 : x4 = (x3 + 1) % 10 + 6 + (x3 + b3) / 10)
    (_e4 : x5 = (x4 + 1) % 10 + (x4 + b4) % 10)
    (_cut5 : 10 ≤ x5 + b5)
    (_e5 : x6 = x5 % 10 + (x5 + b5) % 10) (_end : x6 = 9) :
    (x0 = 2 ∧ x1 = 4 ∧ x2 = 13 ∧ x3 = 7 ∧ x4 = 14 ∧ x5 = 9 ∧
      b0 = 0 ∧ b2 = 0 ∧ b4 = 0 ∧ b5 = 1) ∨
    (x0 = 6 ∧ x1 = 13 ∧ x2 = 13 ∧ x3 = 7 ∧ x4 = 14 ∧ x5 = 9 ∧
      b0 = 1 ∧ b2 = 0 ∧ b4 = 0 ∧ b5 = 1) ∨
    (x0 = 4 ∧ x1 = 8 ∧ x2 = 17 ∧ x3 = 16 ∧ x4 = 14 ∧ x5 = 9 ∧
      b0 = 0 ∧ b2 = 1 ∧ b4 = 0 ∧ b5 = 1) ∨
    (x0 = 8 ∧ x1 = 17 ∧ x2 = 17 ∧ x3 = 16 ∧ x4 = 14 ∧ x5 = 9 ∧
      b0 = 1 ∧ b2 = 1 ∧ b4 = 0 ∧ b5 = 1) ∨
    (x0 = 9 ∧ x1 = 18 ∧ x2 = 18 ∧ x3 = 18 ∧ x4 = 16 ∧ x5 = 14 ∧
      b0 = 0 ∧ b2 = 1 ∧ b4 = 1 ∧ b5 = 1) := by
  have _first := fourth_first x0 x1 x2 b0 b1 _b0 _b1 _x1
    _start _middle _e0 _e1
  have _e5' := _e5
  rw [_end] at _e5'
  have _tail := fourth_tail x4 x5 b4 b5 _b4 _b5 _later _e4 _cut5 _e5'
  rcases _first with _two | _six | _four | _eight | _nine
  · obtain ⟨_x0, _x1', _x2, _b0'⟩ := _two
    have _e2' := _e2
    rw [_x2] at _e2'
    obtain ⟨_x3, _x4⟩ := fourth_middle13 x3 x4 b2 b3 _b2 _b3 _e2' _e3
    obtain ⟨_x3', _x4', _b2'⟩ := fourth_middle13_finish x3 x4 b2 _b2 _x3 _x4
      (fourth_tail_projection x4 x5 b4 b5 _tail)
    obtain ⟨_x5, _b4', _b5'⟩ := fourth_tail_low x4 x5 b4 b5 _x4' _tail
    exact Or.inl ⟨_x0, _x1', _x2, _x3', _x4', _x5, _b0', _b2', _b4', _b5'⟩
  · obtain ⟨_x0, _x1', _x2, _b0'⟩ := _six
    have _e2' := _e2
    rw [_x2] at _e2'
    obtain ⟨_x3, _x4⟩ := fourth_middle13 x3 x4 b2 b3 _b2 _b3 _e2' _e3
    obtain ⟨_x3', _x4', _b2'⟩ := fourth_middle13_finish x3 x4 b2 _b2 _x3 _x4
      (fourth_tail_projection x4 x5 b4 b5 _tail)
    obtain ⟨_x5, _b4', _b5'⟩ := fourth_tail_low x4 x5 b4 b5 _x4' _tail
    exact Or.inr (Or.inl
      ⟨_x0, _x1', _x2, _x3', _x4', _x5, _b0', _b2', _b4', _b5'⟩)
  · obtain ⟨_x0, _x1', _x2, _b0'⟩ := _four
    have _e2' := _e2
    rw [_x2] at _e2'
    obtain ⟨_x3, _x4, _b2'⟩ :=
      fourth_middle17 x3 x4 b2 b3 _b2 _b3 _later _e2' _e3
    obtain ⟨_x5, _b4', _b5'⟩ := fourth_tail_low x4 x5 b4 b5 _x4 _tail
    exact Or.inr (Or.inr (Or.inl
      ⟨_x0, _x1', _x2, _x3, _x4, _x5, _b0', _b2', _b4', _b5'⟩))
  · obtain ⟨_x0, _x1', _x2, _b0'⟩ := _eight
    have _e2' := _e2
    rw [_x2] at _e2'
    obtain ⟨_x3, _x4, _b2'⟩ :=
      fourth_middle17 x3 x4 b2 b3 _b2 _b3 _later _e2' _e3
    obtain ⟨_x5, _b4', _b5'⟩ := fourth_tail_low x4 x5 b4 b5 _x4 _tail
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_x0, _x1', _x2, _x3, _x4, _x5, _b0', _b2', _b4', _b5'⟩)))
  · obtain ⟨_x0, _x1', _x2, _b0'⟩ := _nine
    have _cut0' := _cut0
    have _e0' := _e0
    rw [_x0] at _cut0' _e0'
    obtain ⟨_, _, _, _x3, _x4, _x5, _x6⟩ :=
      P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic.initial_nine_fourth_trace
        x1 x2 x3 x4 x5 x6 b0 b1 b2 b3 b4 b5
        _b1 _b2 _b3 _b4 _b5 _cut0' _e0' _e1 _e2 _e3 _e4 _e5
    rw [_end] at _x6
    obtain ⟨_b2', _b4', _b5'⟩ := three_top_bits b2 b4 b5 _b2 _b4 _b5 _x6
    rw [_b2'] at _x3 _x4
    rw [_b2', _b4'] at _x5
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨_x0, _x1', _x2, _x3, _x4, _x5, _b0', _b2', _b4', _b5'⟩)))

private theorem digit_offset (a b : Nat) (_b : b ≤ 1) (_a : a % 10 ≤ 8) :
    (a + b) % 10 = a % 10 + b := by
  rw [Nat.add_mod]
  rw [Nat.mod_eq_of_lt (by omega : b < 10)]
  exact Nat.mod_eq_of_lt (by omega)

/- Keep the only finite-index arithmetic outside the concrete history context. -/
private theorem index_lt_six_cases (k : Nat) (hk : k < 6) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  omega

/- The large composition is proved with opaque row parameters.  The caller
supplies the symbolic successor equality, so numeral iterPairs histories are
never unfolded while elaborating the arithmetic and terminal branches. -/
private theorem joint_support_of_rows
    (R : Nat → Nat → Nat) (W : Nat → Nat)
    (hr : ∀ k : Nat, Admissible (W k) (R k))
    (hnext : ∀ k : Nat, R (k + 1) = nextColumns (R k) (W k))
    (hf : ∀ k : Nat,
      6 ≤ W k ∧
      carry (R k) (W k - 4) ≤ 1 ∧ carry (R k) (W k - 5) ≤ 1 ∧
      (R k 4 + carry (R k) (W k - 5)) / 10 = carry (R k) (W k - 4) ∧
      (carry (R k) (W k) = 0 →
        R (k + 1) 4 =
          (R k 4 + (R k 3 + carry (R k) 3) / 10) % 10 +
            (R k 4 + carry (R k) (W k - 5)) % 10) ∧
      (carry (R k) (W k) = 1 →
        R (k + 1) 4 =
          (R k 4 + (R k 3 + carry (R k) 3) / 10) % 10 +
            (R k 3 + carry (R k) (W k - 4)) % 10))
    (hclock : ∀ k : Fin 9,
      carry (R k.val) (W k.val) =
        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)
    (hheads : ∀ k : Fin 7,
      R k.val 0 = ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧
      R k.val 1 = ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)
    (hthirds : R 0 2 = 9 ∧ R 1 2 = 18 ∧ R 2 2 = 17 ∧
      R 3 2 = 16 ∧ R 4 2 = 14 ∧ R 5 2 = 9 ∧ R 6 2 = 9)
    (hterminal : ∀ i, i < W 9 → R 9 i ≤ 9)
    (hq3 : R 6 3 = 9) :
    (R 0 3 = 2 ∧ ((R 0 4 = 0 ∧ (R 6 4 = 9 ∨ R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨ (R 0 4 = 5 ∧ R 6 4 = 9))) ∨
    (R 0 3 = 6 ∧ ((R 0 4 = 9 ∧ (R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨
      (R 0 4 = 10 ∧ (R 6 4 = 9 ∨ R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨
      (R 0 4 = 14 ∧ (R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨ (R 0 4 = 15 ∧ R 6 4 = 9))) ∨
    (R 0 3 = 4 ∧ ((R 0 4 = 0 ∧ (R 6 4 = 10 ∨ R 6 4 = 11 ∨ R 6 4 = 13)) ∨
      (R 0 4 = 1 ∧ (R 6 4 = 9 ∨ R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨
      (R 0 4 = 3 ∧ (R 6 4 = 6 ∨ R 6 4 = 7 ∨ R 6 4 = 9 ∨ R 6 4 = 10 ∨ R 6 4 = 11 ∨
        R 6 4 = 13 ∨ R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨
      (R 0 4 = 5 ∧ (R 6 4 = 9 ∨ R 6 4 = 10 ∨ R 6 4 = 11 ∨ R 6 4 = 13 ∨
        R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨
      (R 0 4 = 7 ∧ (R 6 4 = 6 ∨ R 6 4 = 7 ∨ R 6 4 = 9 ∨ R 6 4 = 10 ∨ R 6 4 = 11 ∨
        R 6 4 = 13 ∨ R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨ (R 0 4 = 8 ∧ R 6 4 = 9))) ∨
    (R 0 3 = 8 ∧ ((R 0 4 = 10 ∧ (R 6 4 = 10 ∨ R 6 4 = 11 ∨ R 6 4 = 13)) ∨
      (R 0 4 = 11 ∧ (R 6 4 = 9 ∨ R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨
      (R 0 4 = 13 ∧ (R 6 4 = 6 ∨ R 6 4 = 7 ∨ R 6 4 = 9 ∨ R 6 4 = 10 ∨ R 6 4 = 11 ∨
        R 6 4 = 13 ∨ R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨
      (R 0 4 = 15 ∧ (R 6 4 = 9 ∨ R 6 4 = 10 ∨ R 6 4 = 11 ∨ R 6 4 = 13 ∨
        R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨
      (R 0 4 = 17 ∧ (R 6 4 = 6 ∨ R 6 4 = 7 ∨ R 6 4 = 9 ∨ R 6 4 = 10 ∨ R 6 4 = 11 ∨
        R 6 4 = 13 ∨ R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16)) ∨ (R 0 4 = 18 ∧ R 6 4 = 9))) ∨
    (R 0 3 = 9 ∧ ((R 0 4 = 1 ∧ (R 6 4 = 4 ∨ R 6 4 = 5 ∨ R 6 4 = 6)) ∨
      (R 0 4 = 2 ∧ (R 6 4 = 7 ∨ R 6 4 = 9 ∨ R 6 4 = 10 ∨ R 6 4 = 11 ∨ R 6 4 = 13 ∨ R 6 4 = 14)) ∨
      (R 0 4 = 4 ∧ (R 6 4 = 4 ∨ R 6 4 = 5 ∨ R 6 4 = 6 ∨ R 6 4 = 7 ∨ R 6 4 = 9 ∨ R 6 4 = 10)) ∨
      (R 0 4 = 6 ∧ (R 6 4 = 4 ∨ R 6 4 = 5 ∨ R 6 4 = 6 ∨ R 6 4 = 7 ∨ R 6 4 = 9 ∨ R 6 4 = 10 ∨
        R 6 4 = 11 ∨ R 6 4 = 13 ∨ R 6 4 = 14)) ∨
      (R 0 4 = 8 ∧ (R 6 4 = 4 ∨ R 6 4 = 5 ∨ R 6 4 = 6 ∨ R 6 4 = 7 ∨ R 6 4 = 9 ∨ R 6 4 = 10)) ∨
      (R 0 4 = 9 ∧ (R 6 4 = 11 ∨ R 6 4 = 13 ∨ R 6 4 = 14 ∨ R 6 4 = 15 ∨ R 6 4 = 16 ∨ R 6 4 = 18)))) := by
  let X : Nat → Nat := fun k => R k 3
  let Y : Nat → Nat := fun k => R k 4
  let B : Nat → Nat := fun k => carry (R k) (W k - 4)
  let C : Nat → Nat := fun k => carry (R k) (W k - 5)
  obtain ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6⟩ := hthirds
  have hw (k : Nat) : 4 ≤ W k := by
    have hh := (hf k).1
    omega
  have hb (k : Nat) : B k ≤ 1 := (hf k).2.1
  have hc (k : Nat) : C k ≤ 1 := (hf k).2.2.1
  have fcut (k : Nat) : (Y k + C k) / 10 = B k := (hf k).2.2.2.1
  have fng (k : Nat) (hg : carry (R k) (W k) = 0) :
      Y (k + 1) =
        (Y k + (X k + carry (R k) 3) / 10) % 10 +
          (Y k + C k) % 10 := (hf k).2.2.2.2.1 hg
  have fg (k : Nat) (hg : carry (R k) (W k) = 1) :
      Y (k + 1) =
        (Y k + (X k + carry (R k) 3) / 10) % 10 +
          (X k + B k) % 10 := (hf k).2.2.2.2.2 hg
  have hx (k : Nat) : X k ≤ 18 :=
    (hr k).2.2.1 3 (by have hh := hw k; omega)
  have hp00 : R 0 0 = 7 := (hheads ⟨0, by decide⟩).1
  have hp01 : R 0 1 = 4 := (hheads ⟨0, by decide⟩).2
  have hp02 : R 0 2 = 9 := ht0
  have hg0 : carry (R 0) (W 0) = 0 := hclock ⟨0, by decide⟩
  have hl02 : carry (R 0) 2 = 0 := by
    simp [carry, hp00, hp01]
  have hl03 : carry (R 0) 3 = 0 := by
    simp [carry, hp00, hp01, hp02]
  have hp10 : R 1 0 = 14 := (hheads ⟨1, by decide⟩).1
  have hp11 : R 1 1 = 8 := (hheads ⟨1, by decide⟩).2
  have hp12 : R 1 2 = 18 := ht1
  have hg1 : carry (R 1) (W 1) = 1 := hclock ⟨1, by decide⟩
  have hl13 : carry (R 1) 3 = 1 := by
    simp [carry, hp10, hp11, hp12]
  have hp20 : R 2 0 = 5 := (hheads ⟨2, by decide⟩).1
  have hp21 : R 2 1 = 13 := (hheads ⟨2, by decide⟩).2
  have hp22 : R 2 2 = 17 := ht2
  have hg2 : carry (R 2) (W 2) = 0 := hclock ⟨2, by decide⟩
  have hl22 : carry (R 2) 2 = 1 := by
    simp [carry, hp20, hp21]
  have hl23 : carry (R 2) 3 = 1 := by
    simp [carry, hp20, hp21, hp22]
  have hp30 : R 3 0 = 11 := (hheads ⟨3, by decide⟩).1
  have hp31 : R 3 1 = 7 := (hheads ⟨3, by decide⟩).2
  have hp32 : R 3 2 = 16 := ht3
  have hg3 : carry (R 3) (W 3) = 1 := hclock ⟨3, by decide⟩
  have hl33 : carry (R 3) 3 = 1 := by
    simp [carry, hp30, hp31, hp32]
  have hp40 : R 4 0 = 2 := (hheads ⟨4, by decide⟩).1
  have hp41 : R 4 1 = 9 := (hheads ⟨4, by decide⟩).2
  have hp42 : R 4 2 = 14 := ht4
  have hg4 : carry (R 4) (W 4) = 0 := hclock ⟨4, by decide⟩
  have hl42 : carry (R 4) 2 = 0 := by
    simp [carry, hp40, hp41]
  have hl43 : carry (R 4) 3 = 1 := by
    simp [carry, hp40, hp41, hp42]
  have hp50 : R 5 0 = 5 := (hheads ⟨5, by decide⟩).1
  have hp51 : R 5 1 = 9 := (hheads ⟨5, by decide⟩).2
  have hp52 : R 5 2 = 9 := ht5
  have hg5 : carry (R 5) (W 5) = 0 := hclock ⟨5, by decide⟩
  have hl52 : carry (R 5) 2 = 0 := by
    simp [carry, hp50, hp51]
  have hl53 : carry (R 5) 3 = 0 := by
    simp [carry, hp50, hp51, hp52]
  have hp60 : R 6 0 = 11 := (hheads ⟨6, by decide⟩).1
  have hp61 : R 6 1 = 9 := (hheads ⟨6, by decide⟩).2
  have hp62 : R 6 2 = 9 := ht6
  have hn0 : R 1 2 = 9 + (9 + (X 0 + B 0) / 10) % 10 ∧
      X 1 = X 0 % 10 + (X 0 + B 0) % 10 := by
    have hh := ng_formulas (R 0) (W 0) 9 0 0
      (hr 0) (hw 0) hp02 hl02 hl03 hg0
    rw [← hnext 0] at hh
    exact hh
  have hc0 : X 0 + B 0 < 10 := by
    have hxx := hx 0
    have hbb := hb 0
    have hq : (X 0 + B 0) / 10 ≤ 1 := by omega
    have hc : (X 0 + B 0) / 10 = 0 ∨ (X 0 + B 0) / 10 = 1 := by omega
    rcases hc with hzero | hone
    · omega
    · have hh := hn0.1
      rw [hp12, hone] at hh
      omega
  have he0 : X 1 = 2 * X 0 + B 0 := by
    have hm0 : X 0 % 10 = X 0 := Nat.mod_eq_of_lt (by omega)
    have hm1 : (X 0 + B 0) % 10 = X 0 + B 0 := Nat.mod_eq_of_lt hc0
    have hh := hn0.2
    rw [hm0, hm1] at hh
    omega
  have he1 : X 2 = (X 1 + 1) % 10 + 8 + (X 1 + B 1) / 10 := by
    have hstep := g_formula (R 1) (W 1) 18 1
      (hr 1) (hw 1) hp12 hl13 hg1
    rw [← hnext 1] at hstep
    have hh : X 2 = (X 1 + 1) % 10 +
        (18 + (X 1 + B 1) / 10) % 10 := hstep
    have hq : (X 1 + B 1) / 10 ≤ 1 := by
      have hxx := hx 1
      have hbb := hb 1
      omega
    have hd : (18 + (X 1 + B 1) / 10) / 10 = 1 := by omega
    have hm := Nat.mod_add_div (18 + (X 1 + B 1) / 10) 10
    omega
  have hn2 : R 3 2 = 8 + (17 + (X 2 + B 2) / 10) % 10 ∧
      X 3 = (X 2 + 1) % 10 + (X 2 + B 2) % 10 := by
    have hh := ng_formulas (R 2) (W 2) 17 1 1
      (hr 2) (hw 2) hp22 hl22 hl23 hg2
    rw [← hnext 2] at hh
    exact hh
  have hc2 : 10 ≤ X 2 + B 2 := by
    have hxx := hx 2
    have hbb := hb 2
    have hq : (X 2 + B 2) / 10 ≤ 1 := by omega
    have hc : (X 2 + B 2) / 10 = 0 ∨ (X 2 + B 2) / 10 = 1 := by omega
    rcases hc with hzero | hone
    · have hh := hn2.1
      rw [hp32, hzero] at hh
      omega
    · omega
  have he3 : X 4 = (X 3 + 1) % 10 + 6 + (X 3 + B 3) / 10 := by
    have hstep := g_formula (R 3) (W 3) 16 1
      (hr 3) (hw 3) hp32 hl33 hg3
    rw [← hnext 3] at hstep
    have hh : X 4 = (X 3 + 1) % 10 +
        (16 + (X 3 + B 3) / 10) % 10 := hstep
    have hq : (X 3 + B 3) / 10 ≤ 1 := by
      have hxx := hx 3
      have hbb := hb 3
      omega
    have hd : (16 + (X 3 + B 3) / 10) / 10 = 1 := by omega
    have hm := Nat.mod_add_div (16 + (X 3 + B 3) / 10) 10
    omega
  have hn4 : R 5 2 = 4 + (14 + (X 4 + B 4) / 10) % 10 ∧
      X 5 = (X 4 + 1) % 10 + (X 4 + B 4) % 10 := by
    have hh := ng_formulas (R 4) (W 4) 14 0 1
      (hr 4) (hw 4) hp42 hl42 hl43 hg4
    rw [← hnext 4] at hh
    exact hh
  have hc4 : 10 ≤ X 4 + B 4 := by
    have hxx := hx 4
    have hbb := hb 4
    have hq : (X 4 + B 4) / 10 ≤ 1 := by omega
    have hc : (X 4 + B 4) / 10 = 0 ∨ (X 4 + B 4) / 10 = 1 := by omega
    rcases hc with hzero | hone
    · have hh := hn4.1
      rw [hp52, hzero] at hh
      omega
    · omega
  have hn5 : R 6 2 = 9 + (9 + (X 5 + B 5) / 10) % 10 ∧
      X 6 = X 5 % 10 + (X 5 + B 5) % 10 := by
    have hh := ng_formulas (R 5) (W 5) 9 0 0
      (hr 5) (hw 5) hp52 hl52 hl53 hg5
    rw [← hnext 5] at hh
    exact hh
  have hc5 : 10 ≤ X 5 + B 5 := by
    have hxx := hx 5
    have hbb := hb 5
    have hq : (X 5 + B 5) / 10 ≤ 1 := by omega
    have hc : (X 5 + B 5) / 10 = 0 ∨ (X 5 + B 5) / 10 = 1 := by omega
    rcases hc with hzero | hone
    · have hh := hn5.1
      rw [hp62, hzero] at hh
      omega
    · omega
  obtain ⟨hx0support, hx2support, hx4support, _⟩ :=
    P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport.six_recurrence_support
      (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6)
      (B 0) (B 1) (B 2) (B 3) (B 4) (B 5)
      (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5)
      (hx 0) (hx 1) (hx 2) (hx 3) (hx 4) (hx 5) (hx 6)
      hc0 he0 he1 hc2 hn2.2 he3 hc4 hn4.2 hc5 hn5.2

  have hx6 : X 6 = 9 := hq3
  have hg6 : carry (R 6) (W 6) = 1 := hclock ⟨6, by decide⟩
  have hg7 : carry (R 7) (W 7) = 0 := hclock ⟨7, by decide⟩
  have hg8 : carry (R 8) (W 8) = 0 := hclock ⟨8, by decide⟩
  have hl63 : carry (R 6) 3 = 1 := by simp [carry, hp60, hp61, hp62]
  have hyb (k : Nat) : Y k ≤ 18 :=
    (hr k).2.2.1 4 (by have hh := (hf k).1; omega)
  have hrow7 := growth_1199 (R 6) (W 6) (B 6) (hr 6) (hw 6)
    hp60 hp61 hp62 hx6 rfl (hb 6) hg6
  rw [← hnext 6] at hrow7
  obtain ⟨pg0, pg1, pg2, pg3⟩ :
      R 7 0 = 2 ∧ R 7 1 = 1 + B 6 ∧
      R 7 2 + 9 * B 6 = 9 ∧ R 7 3 + 9 * B 6 = 9 := hrow7
  have hfuture : carry (R 7) 4 = 0 ∧ carry (R 8) 4 = 0 ∧
      (B 6 = 0 → B 8 = 1) := by
    have hcases : B 6 = 0 ∨ B 6 = 1 := by have hh := hb 6; omega
    rcases hcases with hzero | hone
    · rw [hzero] at pg1 pg2 pg3
      have hp71 : R 7 1 = 1 := pg1
      have hp72 : R 7 2 = 9 := pg2
      have hp73 : R 7 3 = 9 := pg3
      have hl74 : carry (R 7) 4 = 0 := by
        simp [carry, pg0, hp71, hp72, hp73]
      have hb7one : B 7 = 1 := by
        have hbits : B 7 = 0 ∨ B 7 = 1 := by have hh := hb 7; omega
        rcases hbits with hbad | hgood
        · have hrow8 := nongrowth_2199_general (R 7) (W 7) 0 (hr 7) (hw 7)
            pg0 hp71 hp72 hp73 hbad (by decide) hg7
          rw [← hnext 7] at hrow8
          obtain ⟨p0, p1, p2, p3⟩ :
              R 8 0 = 4 ∧ R 8 1 = 2 ∧ R 8 2 = 18 ∧ R 8 3 = 18 := hrow8
          have hrow9 := forbidden_421818 (R 8) (W 8) (hr 8) (hw 8)
            p0 p1 p2 p3 (hb 8) hg8
          rw [← hnext 8] at hrow9
          have hbad9 : R 9 2 = 17 := hrow9
          have hsmall : R 9 2 ≤ 9 :=
            hterminal 2 (by have hh := (hf 9).1; omega)
          rw [hbad9] at hsmall
          exact False.elim ((Nat.not_le_of_gt (by decide : 9 < 17)) hsmall)
        · exact hgood
      have hrow8 := nongrowth_2199_general (R 7) (W 7) 1 (hr 7) (hw 7)
        pg0 hp71 hp72 hp73 hb7one (by decide) hg7
      rw [← hnext 7] at hrow8
      obtain ⟨p0, p1, p2sum, p3sum⟩ :
          R 8 0 = 4 ∧ R 8 1 = 3 ∧
          R 8 2 + 9 = 18 ∧ R 8 3 + 9 = 18 := hrow8
      have p2 : R 8 2 = 9 := Nat.add_right_cancel p2sum
      have p3 : R 8 3 = 9 := Nat.add_right_cancel p3sum
      have hl82 : carry (R 8) 2 = 0 := by simp [carry, p0, p1]
      have hl83 : carry (R 8) 3 = 0 := by simp [carry, p0, p1, p2]
      have hl84 : carry (R 8) 4 = 0 := by simp [carry, p0, p1, p2, p3]
      have he9 : R 9 3 = 9 + (9 + B 8) % 10 := by
        have hh := (ng_formulas (R 8) (W 8) 9 0 0
          (hr 8) (hw 8) p2 hl82 hl83 hg8).2
        rw [← hnext 8] at hh
        rw [p3] at hh
        exact hh
      have hb8one : B 8 = 1 := terminal_nine_cut (B 8) (R 9 3) (hb 8)
        (hterminal 3 (by have hh := (hf 9).1; omega)) he9
      exact ⟨hl74, hl84, fun _ => hb8one⟩
    · rw [hone] at pg1 pg2 pg3
      have hp71 : R 7 1 = 2 := pg1
      have hp72 : R 7 2 = 0 := Nat.add_right_cancel pg2
      have hp73 : R 7 3 = 0 := Nat.add_right_cancel pg3
      have hl74 : carry (R 7) 4 = 0 := by
        simp [carry, pg0, hp71, hp72, hp73]
      have hrow8 := nongrowth_2200_general (R 7) (W 7) (B 7) (hr 7) (hw 7)
        pg0 hp71 hp72 hp73 rfl (hb 7) hg7
      rw [← hnext 7] at hrow8
      obtain ⟨p0, p1, p2, p3⟩ :
          R 8 0 = 4 ∧ R 8 1 = 4 ∧ R 8 2 = 0 ∧ R 8 3 = B 7 := hrow8
      have hb7div : B 7 / 10 = 0 := bit_div_zero (B 7) (hb 7)
      have hl84 : carry (R 8) 4 = 0 := by
        simp [carry, p0, p1, p2, p3, hb7div]
      refine ⟨hl74, hl84, ?_⟩
      intro hbad
      exact False.elim (Nat.zero_ne_one (hbad.symm.trans hone))
  have fy7 : Y 7 = (Y 6 + 1) % 10 + (9 + (Y 6 + C 6) / 10) % 10 := by
    have hh := fg 6 hg6
    rw [hx6, hl63] at hh
    rw [← fcut 6] at hh
    exact hh
  have fy8 : Y 8 = Y 7 % 10 + (Y 7 + C 7) % 10 := by
    have hh := fng 7 hg7
    have hlow : (X 7 + carry (R 7) 3) / 10 = 0 := hfuture.1
    rw [hlow] at hh
    exact hh
  have fy9 : Y 9 = Y 8 % 10 + (Y 8 + C 8) % 10 := by
    have hh := fng 8 hg8
    have hlow : (X 8 + carry (R 8) 3) / 10 = 0 := hfuture.2.1
    rw [hlow] at hh
    exact hh
  have hend :=
    P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.future_fifth_support
      (Y 6) (Y 7) (Y 8) (Y 9) (C 6) (C 7) (C 8)
      (hyb 6) (hc 6) (hc 7) (hc 8) fy7 fy8 fy9
      (hterminal 4 (by have hh := (hf 9).1; omega))
      (fun h => (fcut 8).trans (hfuture.2.2 ((fcut 6).symm.trans h)))

  have htrace := fourth_trace
    (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (X 6)
    (B 0) (B 1) (B 2) (B 3) (B 4) (B 5)
    (hb 0) (hb 1) (hb 2) (hb 3) (hb 4) (hb 5) (hx 1)
    hx0support hx2support hx4support hc0 he0 he1 hn2.2 he3 hn4.2 hc5 hn5.2 hx6
  rcases htrace with htwo | hsix | hfour | height | hnine
  · obtain ⟨dx0, dx1, dx2, dx3, dx4, dx5, db0, db2, db4, db5⟩ := htwo
    have fe0 : Y 1 = Y 0 % 10 + (Y 0 + C 0) % 10 := by
      have hh := fng 0 hg0
      rw [dx0, hl03] at hh
      exact hh
    have fe1 : Y 2 = Y 1 % 10 + 4 + (Y 1 + C 1) / 10 := by
      have hh := fg 1 hg1
      rw [dx1, hl13] at hh
      rw [digit_offset 4 (B 1) (hb 1) (by decide), ← fcut 1] at hh
      simpa only [Nat.add_assoc] using hh
    have fe2 : Y 3 = (Y 2 + 1) % 10 + (Y 2 + C 2) % 10 := by
      have hh := fng 2 hg2
      rw [dx2, hl23] at hh
      exact hh
    have fe3 : Y 4 = Y 3 % 10 + 7 + (Y 3 + C 3) / 10 := by
      have hh := fg 3 hg3
      rw [dx3, hl33] at hh
      rw [digit_offset 7 (B 3) (hb 3) (by decide), ← fcut 3] at hh
      simpa only [Nat.add_assoc] using hh
    have fe4 : Y 5 = (Y 4 + 1) % 10 + (Y 4 + C 4) % 10 := by
      have hh := fng 4 hg4
      rw [dx4, hl43] at hh
      exact hh
    have fe5 : Y 6 = Y 5 % 10 + (Y 5 + C 5) % 10 := by
      have hh := fng 5 hg5
      rw [dx5, hl53] at hh
      exact hh
    have fc0 : (Y 0 + C 0) / 10 = 0 := (fcut 0).trans db0
    have fc2 : (Y 2 + C 2) / 10 = 0 := (fcut 2).trans db2
    have fc4 : (Y 4 + C 4) / 10 = 0 := (fcut 4).trans db4
    have fc5 : (Y 5 + C 5) / 10 = 1 := (fcut 5).trans db5
    have hcover :=
      P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_two_fifth_tuple_cover
        (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) (Y 6)
        (C 0) (C 1) (C 2) (C 3) (C 4) (C 5)
        (hyb 0) (hyb 1) (hyb 2) (hyb 3) (hyb 4)
        (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5)
        fc0 fe0 fe1 fc2 fe2 fe3 fc4 fe4 fc5 fe5 hend
    exact Or.inl ⟨dx0, hcover⟩
  · obtain ⟨dx0, dx1, dx2, dx3, dx4, dx5, db0, db2, db4, db5⟩ := hsix
    have fe0 : Y 1 = Y 0 % 10 + (Y 0 + C 0) % 10 := by
      have hh := fng 0 hg0
      rw [dx0, hl03] at hh
      exact hh
    have fe1 : Y 2 = (Y 1 + 1) % 10 + 3 + (Y 1 + C 1) / 10 := by
      have hh := fg 1 hg1
      rw [dx1, hl13] at hh
      rw [digit_offset 13 (B 1) (hb 1) (by decide), ← fcut 1] at hh
      simpa only [Nat.add_assoc] using hh
    have fe2 : Y 3 = (Y 2 + 1) % 10 + (Y 2 + C 2) % 10 := by
      have hh := fng 2 hg2
      rw [dx2, hl23] at hh
      exact hh
    have fe3 : Y 4 = Y 3 % 10 + 7 + (Y 3 + C 3) / 10 := by
      have hh := fg 3 hg3
      rw [dx3, hl33] at hh
      rw [digit_offset 7 (B 3) (hb 3) (by decide), ← fcut 3] at hh
      simpa only [Nat.add_assoc] using hh
    have fe4 : Y 5 = (Y 4 + 1) % 10 + (Y 4 + C 4) % 10 := by
      have hh := fng 4 hg4
      rw [dx4, hl43] at hh
      exact hh
    have fe5 : Y 6 = Y 5 % 10 + (Y 5 + C 5) % 10 := by
      have hh := fng 5 hg5
      rw [dx5, hl53] at hh
      exact hh
    have fc0 : (Y 0 + C 0) / 10 = 1 := (fcut 0).trans db0
    have fc2 : (Y 2 + C 2) / 10 = 0 := (fcut 2).trans db2
    have fc4 : (Y 4 + C 4) / 10 = 0 := (fcut 4).trans db4
    have fc5 : (Y 5 + C 5) / 10 = 1 := (fcut 5).trans db5
    have hcover :=
      P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_six_fifth_tuple_cover
        (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) (Y 6)
        (C 0) (C 1) (C 2) (C 3) (C 4) (C 5)
        (hyb 0) (hyb 1) (hyb 2) (hyb 3) (hyb 4)
        (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5)
        fc0 fe0 fe1 fc2 fe2 fe3 fc4 fe4 fc5 fe5 hend
    exact Or.inr (Or.inl ⟨dx0, hcover⟩)
  · obtain ⟨dx0, dx1, dx2, dx3, dx4, dx5, db0, db2, db4, db5⟩ := hfour
    have fe0 : Y 1 = Y 0 % 10 + (Y 0 + C 0) % 10 := by
      have hh := fng 0 hg0
      rw [dx0, hl03] at hh
      exact hh
    have fe1 : Y 2 = Y 1 % 10 + 8 + (Y 1 + C 1) / 10 := by
      have hh := fg 1 hg1
      rw [dx1, hl13] at hh
      rw [digit_offset 8 (B 1) (hb 1) (by decide), ← fcut 1] at hh
      simpa only [Nat.add_assoc] using hh
    have fe2 : Y 3 = (Y 2 + 1) % 10 + (Y 2 + C 2) % 10 := by
      have hh := fng 2 hg2
      rw [dx2, hl23] at hh
      exact hh
    have fe3 : Y 4 = (Y 3 + 1) % 10 + 6 + (Y 3 + C 3) / 10 := by
      have hh := fg 3 hg3
      rw [dx3, hl33] at hh
      rw [digit_offset 16 (B 3) (hb 3) (by decide), ← fcut 3] at hh
      simpa only [Nat.add_assoc] using hh
    have fe4 : Y 5 = (Y 4 + 1) % 10 + (Y 4 + C 4) % 10 := by
      have hh := fng 4 hg4
      rw [dx4, hl43] at hh
      exact hh
    have fe5 : Y 6 = Y 5 % 10 + (Y 5 + C 5) % 10 := by
      have hh := fng 5 hg5
      rw [dx5, hl53] at hh
      exact hh
    have fc0 : (Y 0 + C 0) / 10 = 0 := (fcut 0).trans db0
    have fc2 : (Y 2 + C 2) / 10 = 1 := (fcut 2).trans db2
    have fc4 : (Y 4 + C 4) / 10 = 0 := (fcut 4).trans db4
    have fc5 : (Y 5 + C 5) / 10 = 1 := (fcut 5).trans db5
    have hcover :=
      P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_four_fifth_tuple_cover
        (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) (Y 6)
        (C 0) (C 1) (C 2) (C 3) (C 4) (C 5)
        (hyb 0) (hyb 1) (hyb 2) (hyb 3) (hyb 4)
        (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5)
        fc0 fe0 fe1 fc2 fe2 fe3 fc4 fe4 fc5 fe5 hend
    exact Or.inr (Or.inr (Or.inl ⟨dx0, hcover⟩))
  · obtain ⟨dx0, dx1, dx2, dx3, dx4, dx5, db0, db2, db4, db5⟩ := height
    have fe0 : Y 1 = Y 0 % 10 + (Y 0 + C 0) % 10 := by
      have hh := fng 0 hg0
      rw [dx0, hl03] at hh
      exact hh
    have fe1 : Y 2 = (Y 1 + 1) % 10 + 7 + (Y 1 + C 1) / 10 := by
      have hh := fg 1 hg1
      rw [dx1, hl13] at hh
      rw [digit_offset 17 (B 1) (hb 1) (by decide), ← fcut 1] at hh
      simpa only [Nat.add_assoc] using hh
    have fe2 : Y 3 = (Y 2 + 1) % 10 + (Y 2 + C 2) % 10 := by
      have hh := fng 2 hg2
      rw [dx2, hl23] at hh
      exact hh
    have fe3 : Y 4 = (Y 3 + 1) % 10 + 6 + (Y 3 + C 3) / 10 := by
      have hh := fg 3 hg3
      rw [dx3, hl33] at hh
      rw [digit_offset 16 (B 3) (hb 3) (by decide), ← fcut 3] at hh
      simpa only [Nat.add_assoc] using hh
    have fe4 : Y 5 = (Y 4 + 1) % 10 + (Y 4 + C 4) % 10 := by
      have hh := fng 4 hg4
      rw [dx4, hl43] at hh
      exact hh
    have fe5 : Y 6 = Y 5 % 10 + (Y 5 + C 5) % 10 := by
      have hh := fng 5 hg5
      rw [dx5, hl53] at hh
      exact hh
    have fc0 : (Y 0 + C 0) / 10 = 1 := (fcut 0).trans db0
    have fc2 : (Y 2 + C 2) / 10 = 1 := (fcut 2).trans db2
    have fc4 : (Y 4 + C 4) / 10 = 0 := (fcut 4).trans db4
    have fc5 : (Y 5 + C 5) / 10 = 1 := (fcut 5).trans db5
    have hcover :=
      P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_eight_fifth_tuple_cover
        (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) (Y 6)
        (C 0) (C 1) (C 2) (C 3) (C 4) (C 5)
        (hyb 0) (hyb 1) (hyb 2) (hyb 3) (hyb 4)
        (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5)
        fc0 fe0 fe1 fc2 fe2 fe3 fc4 fe4 fc5 fe5 hend
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨dx0, hcover⟩)))
  · obtain ⟨dx0, dx1, dx2, dx3, dx4, dx5, db0, db2, db4, db5⟩ := hnine
    have fe0 : Y 1 = Y 0 % 10 + (Y 0 + C 0) % 10 := by
      have hh := fng 0 hg0
      rw [dx0, hl03] at hh
      exact hh
    have fe1 : Y 2 = (Y 1 + 1) % 10 + 8 + (Y 1 + C 1) / 10 := by
      have hh := fg 1 hg1
      rw [dx1, hl13] at hh
      rw [digit_offset 18 (B 1) (hb 1) (by decide), ← fcut 1] at hh
      simpa only [Nat.add_assoc] using hh
    have fe2 : Y 3 = (Y 2 + 1) % 10 + (Y 2 + C 2) % 10 := by
      have hh := fng 2 hg2
      rw [dx2, hl23] at hh
      exact hh
    have fe3 : Y 4 = (Y 3 + 1) % 10 + 8 + (Y 3 + C 3) / 10 := by
      have hh := fg 3 hg3
      rw [dx3, hl33] at hh
      rw [digit_offset 18 (B 3) (hb 3) (by decide), ← fcut 3] at hh
      simpa only [Nat.add_assoc] using hh
    have fe4 : Y 5 = (Y 4 + 1) % 10 + (Y 4 + C 4) % 10 := by
      have hh := fng 4 hg4
      rw [dx4, hl43] at hh
      exact hh
    have fe5 : Y 6 = (Y 5 + 1) % 10 + (Y 5 + C 5) % 10 := by
      have hh := fng 5 hg5
      rw [dx5, hl53] at hh
      exact hh
    have fc0 : (Y 0 + C 0) / 10 = 0 := (fcut 0).trans db0
    have fc2 : (Y 2 + C 2) / 10 = 1 := (fcut 2).trans db2
    have fc4 : (Y 4 + C 4) / 10 = 1 := (fcut 4).trans db4
    have fc5 : (Y 5 + C 5) / 10 = 1 := (fcut 5).trans db5
    have hcover :=
      P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_nine_fifth_tuple_cover
        (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) (Y 6)
        (C 0) (C 1) (C 2) (C 3) (C 4) (C 5)
        (hyb 0) (hyb 1) (hyb 2) (hyb 3) (hyb 4)
        (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (hc 5)
        fc0 fe0 fe1 fc2 fe2 fe3 fc4 fe4 fc5 fe5 hend
    exact Or.inr (Or.inr (Or.inr (Or.inr (⟨dx0, hcover⟩))))

/-- Necessary correlated cover of all118 Q9 fifth tuples, derived symbolically. -/
theorem nine_step_fourth_nine_joint_support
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
      (iterPairs s L 9).2 i ≤ 9)
    (hq3 : (iterPairs s L 6).2 3 = 9) :
    (s 3 = 2 ∧ ((s 4 = 0 ∧ ((iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨ (s 4 = 5 ∧ (iterPairs s L 6).2 4 = 9))) ∨
    (s 3 = 6 ∧ ((s 4 = 9 ∧ ((iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨
      (s 4 = 10 ∧ ((iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨
      (s 4 = 14 ∧ ((iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨ (s 4 = 15 ∧ (iterPairs s L 6).2 4 = 9))) ∨
    (s 3 = 4 ∧ ((s 4 = 0 ∧ ((iterPairs s L 6).2 4 = 10 ∨ (iterPairs s L 6).2 4 = 11 ∨ (iterPairs s L 6).2 4 = 13)) ∨
      (s 4 = 1 ∧ ((iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨
      (s 4 = 3 ∧ ((iterPairs s L 6).2 4 = 6 ∨ (iterPairs s L 6).2 4 = 7 ∨ (iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 10 ∨ (iterPairs s L 6).2 4 = 11 ∨
        (iterPairs s L 6).2 4 = 13 ∨ (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨
      (s 4 = 5 ∧ ((iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 10 ∨ (iterPairs s L 6).2 4 = 11 ∨ (iterPairs s L 6).2 4 = 13 ∨
        (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨
      (s 4 = 7 ∧ ((iterPairs s L 6).2 4 = 6 ∨ (iterPairs s L 6).2 4 = 7 ∨ (iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 10 ∨ (iterPairs s L 6).2 4 = 11 ∨
        (iterPairs s L 6).2 4 = 13 ∨ (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨ (s 4 = 8 ∧ (iterPairs s L 6).2 4 = 9))) ∨
    (s 3 = 8 ∧ ((s 4 = 10 ∧ ((iterPairs s L 6).2 4 = 10 ∨ (iterPairs s L 6).2 4 = 11 ∨ (iterPairs s L 6).2 4 = 13)) ∨
      (s 4 = 11 ∧ ((iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨
      (s 4 = 13 ∧ ((iterPairs s L 6).2 4 = 6 ∨ (iterPairs s L 6).2 4 = 7 ∨ (iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 10 ∨ (iterPairs s L 6).2 4 = 11 ∨
        (iterPairs s L 6).2 4 = 13 ∨ (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨
      (s 4 = 15 ∧ ((iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 10 ∨ (iterPairs s L 6).2 4 = 11 ∨ (iterPairs s L 6).2 4 = 13 ∨
        (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨
      (s 4 = 17 ∧ ((iterPairs s L 6).2 4 = 6 ∨ (iterPairs s L 6).2 4 = 7 ∨ (iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 10 ∨ (iterPairs s L 6).2 4 = 11 ∨
        (iterPairs s L 6).2 4 = 13 ∨ (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16)) ∨ (s 4 = 18 ∧ (iterPairs s L 6).2 4 = 9))) ∨
    (s 3 = 9 ∧ ((s 4 = 1 ∧ ((iterPairs s L 6).2 4 = 4 ∨ (iterPairs s L 6).2 4 = 5 ∨ (iterPairs s L 6).2 4 = 6)) ∨
      (s 4 = 2 ∧ ((iterPairs s L 6).2 4 = 7 ∨ (iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 10 ∨ (iterPairs s L 6).2 4 = 11 ∨ (iterPairs s L 6).2 4 = 13 ∨ (iterPairs s L 6).2 4 = 14)) ∨
      (s 4 = 4 ∧ ((iterPairs s L 6).2 4 = 4 ∨ (iterPairs s L 6).2 4 = 5 ∨ (iterPairs s L 6).2 4 = 6 ∨ (iterPairs s L 6).2 4 = 7 ∨ (iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 10)) ∨
      (s 4 = 6 ∧ ((iterPairs s L 6).2 4 = 4 ∨ (iterPairs s L 6).2 4 = 5 ∨ (iterPairs s L 6).2 4 = 6 ∨ (iterPairs s L 6).2 4 = 7 ∨ (iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 10 ∨
        (iterPairs s L 6).2 4 = 11 ∨ (iterPairs s L 6).2 4 = 13 ∨ (iterPairs s L 6).2 4 = 14)) ∨
      (s 4 = 8 ∧ ((iterPairs s L 6).2 4 = 4 ∨ (iterPairs s L 6).2 4 = 5 ∨ (iterPairs s L 6).2 4 = 6 ∨ (iterPairs s L 6).2 4 = 7 ∨ (iterPairs s L 6).2 4 = 9 ∨ (iterPairs s L 6).2 4 = 10)) ∨
      (s 4 = 9 ∧ ((iterPairs s L 6).2 4 = 11 ∨ (iterPairs s L 6).2 4 = 13 ∨ (iterPairs s L 6).2 4 = 14 ∨ (iterPairs s L 6).2 4 = 15 ∨ (iterPairs s L 6).2 4 = 16 ∨ (iterPairs s L 6).2 4 = 18)))) := by
  have hclock6 : ∀ k : Fin 6,
      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =
        ([0, 1, 0, 1, 0, 0] : List Nat).getD k.val 0 := by
    rintro ⟨k, hk⟩
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 :=
      index_lt_six_cases k hk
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
  let R : Nat → Nat → Nat := fun k => (iterPairs s L k).2
  let W : Nat → Nat := fun k => (iterPairs s L k).1
  let X : Nat → Nat := fun k => R k 3
  let Y : Nat → Nat := fun k => R k 4
  let B : Nat → Nat := fun k => carry (R k) (W k - 4)
  let C : Nat → Nat := fun k => carry (R k) (W k - 5)
  have hr (k : Nat) : Admissible (W k) (R k) :=
    iterPairs_admissible s L k ha
  have hf (k : Nat) :
      6 ≤ W k ∧ B k ≤ 1 ∧ C k ≤ 1 ∧
      (Y k + C k) / 10 = B k ∧
      (carry (R k) (W k) = 0 →
        Y (k + 1) =
          (Y k + (X k + carry (R k) 3) / 10) % 10 +
            (Y k + C k) % 10) ∧
      (carry (R k) (W k) = 1 →
        Y (k + 1) =
          (Y k + (X k + carry (R k) 3) / 10) % 10 +
            (X k + B k) % 10) := by
    obtain ⟨hwidth, _, _, _, hhigh4, hhigh5, _, hcut, hno, hyes⟩ :=
      P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical.physical_fifth_history
        s L ha hL hs0 hs1 ht0 k
    exact ⟨hwidth, hhigh4, hhigh5, hcut.symm, hno, hyes⟩
  have hnext (k : Nat) : R (k + 1) = nextColumns (R k) (W k) := rfl
  exact joint_support_of_rows R W hr hnext hf hclock hheads
    ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6⟩ hterminal hq3

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNinePhysical.nine_step_fourth_nine_joint_support

end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNinePhysical
