import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Necessary SAME physical ancestry after q3=1,q4=17.
This module neither excludes the survivor nor constructs an actual orbit. -/
namespace Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open Lychrel196 DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

def Forced11922Ports (M : Nat) (r : Nat → Nat) : Prop :=
  r 0 = 1 ∧ r 1 = 10 ∧ r 2 = 9 ∧ r 3 = 2 ∧ r 4 = 2 ∧
  carry r 1 = 0 ∧ carry r 2 = 1 ∧ carry r 3 = 1 ∧
  carry r 4 = 0 ∧ carry r 5 = 0 ∧
  carry r (M - 1) = 1 ∧ carry r (M - 2) = 0 ∧
  carry r (M - 3) = 0 ∧ carry r (M - 4) = 0 ∧ carry r (M - 5) = 0

def Growing1018Ports (L : Nat) (a : Nat → Nat) : Prop :=
  a 0 = 10 ∧ a 1 = 18 ∧
  carry a 1 = 1 ∧ carry a 2 = 1 ∧ carry a (L - 1) = 1 ∧
  ((a 2 = 0 ∧ carry a 3 = 0 ∧ carry a (L - 2) = 0 ∧
      ((a 3 = 2 ∧ carry a 4 = 0 ∧ carry a (L - 3) = 0 ∧
          a 4 = 0 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0) ∨
       (a 3 = 11 ∧ carry a 4 = 1 ∧ carry a (L - 3) = 1 ∧
          ((a 4 = 0 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0) ∨
           (a 4 = 9 ∧ carry a 5 = 1 ∧ carry a (L - 4) = 1 ∧
             carry a (L - 5) = 1))))) ∨
    (a 2 = 9 ∧ carry a 3 = 1 ∧ carry a (L - 2) = 1 ∧
      carry a (L - 3) = 1 ∧ a 3 = 11 ∧ carry a 4 = 1 ∧
      ((a 4 = 0 ∧ carry a 5 = 0 ∧ carry a (L - 4) = 0) ∨
       (a 4 = 9 ∧ carry a 5 = 1 ∧ carry a (L - 4) = 1 ∧
         carry a (L - 5) = 1))))

private def Cell (x y l h lo bi : Nat) : Prop :=
  x ≤ 18 ∧ l ≤ 1 ∧ h ≤ 1 ∧ lo ≤ 1 ∧ bi ≤ 1 ∧
  lo = (x + l) / 10 ∧ h = (x + bi) / 10 ∧
  y + 10 * (lo + h) = 2 * x + l + bi

private theorem cell_even (n x lo bi : Nat) (h : Cell x (2 * n) 0 0 lo bi) :
    x = n ∧ lo = 0 ∧ bi = 0 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem cell_three (x lo bi : Nat) (h : Cell x 3 0 0 lo bi) :
    x = 1 ∧ lo = 0 ∧ bi = 1 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem cell_zero (x lo bi : Nat) (h : Cell x 0 0 1 lo bi) :
    x = 10 ∧ lo = 1 ∧ bi = 0 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem cell_nine (x lo bi : Nat) (h : Cell x 9 1 0 lo bi) :
    (x = 4 ∧ lo = 0 ∧ bi = 0) ∨ (x = 9 ∧ lo = 1 ∧ bi = 0) := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem cell_five_zero (x lo bi : Nat) (h : Cell x 5 0 0 lo bi) :
    x = 2 ∧ lo = 0 ∧ bi = 1 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem cell_five_one (x lo bi : Nat) (h : Cell x 5 1 0 lo bi) :
    x = 2 ∧ lo = 0 ∧ bi = 0 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem cell_one_low (x lo bi : Nat) (h : Cell x 1 0 0 lo bi) :
    x = 0 ∧ lo = 0 ∧ bi = 1 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem cell_one_both (x lo bi : Nat) (h : Cell x 1 1 1 lo bi) :
    x = 10 ∧ lo = 1 ∧ bi = 0 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem grow_head_three (x l b : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (low : l = x / 10) (back : 1 = (x + b) / 10)
    (eq : 3 + 10 * l = x + 1) :
    x = 12 ∧ l = 1 := by omega

private theorem grow_zero_after_twelve (x l b : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (low : l = (x + 1) / 10)
    (eq : 10 * (l + 1) = x + 13 + b) : False := by omega

private theorem grow_head_one (x l : Nat)
    (hp : 0 < x) (hx : x ≤ 18) (hl : l ≤ 1)
    (eq : 1 + 10 * l = x + 1) :
    x = 10 ∧ l = 1 := by omega

private theorem grow_second_ten (x l b c : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (low : l = (x + 1) / 10) (back : b = (x + c) / 10)
    (eq : 10 + 10 * (l + 1) = x + 11 + b) :
    x = 18 ∧ l = 1 ∧ b = 1 := by omega

private theorem grow_third_four_or_nine (x l b c y : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hy : y = 4 ∨ y = 9)
    (low : l = (x + 1) / 10) (back : b = (x + c) / 10)
    (eq : y + 10 * (l + 1) = x + 19 + b) :
    y = 9 ∧
    ((x = 0 ∧ l = 0 ∧ b = 0) ∨ (x = 9 ∧ l = 1 ∧ b = 1 ∧ c = 1)) := by
  omega

private theorem grow_fourth_zero (x l b c : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (low : l = x / 10) (back : b = (x + c) / 10)
    (eq : 2 + 10 * l = x + b) :
    (x = 2 ∧ l = 0 ∧ b = 0) ∨ (x = 11 ∧ l = 1 ∧ b = 1) := by omega

private theorem grow_fourth_nine (x l c : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hc : c ≤ 1)
    (low : l = (x + 1) / 10) (back : 1 = (x + c) / 10)
    (eq : 2 + 10 * (l + 1) = x + 11) :
    x = 11 ∧ l = 1 := by omega

private theorem actual_ng_cell (L : Nat) (a : Nat → Nat) (i : Nat)
    (ha : Admissible L a) (hc : carry a L = 0) (hi : i < L) :
    Cell (a i) (nextColumns a L i) (carry a i) (carry a (L - i))
      (carry a (i + 1)) (carry a (L - (i + 1))) := by
  have cb := carry_bounded a L ha.2.2.1
  have tr := folded_carry_transition a L i hi ha.2.2.2.1
  have eq := next_column_no_overflow a L i hi ha.2.2.2.1 hc
  have index : L - 1 - i = L - (i + 1) := by omega
  rw [index] at tr eq
  exact ⟨ha.2.2.1 i hi, cb i (by omega), cb (L - i) (by omega),
    cb (i + 1) (by omega), cb (L - (i + 1)) (by omega), tr.1, tr.2, eq⟩

private theorem actual_growing_eq (L : Nat) (a : Nat → Nat) (i : Nat)
    (ha : Admissible L a) (hc : carry a L = 1)
    (hi0 : 0 < i) (hi : i < L) :
    nextColumns a L i +
      10 * (carry a (i + 1) + carry a (L - (i - 1))) =
    a i + a (i - 1) + carry a i + carry a (L - i) := by
  have eq := next_column_overflow_interior a L i hi0 hi ha.2.2.2.1 hc
  have index : L - i + 1 = L - (i - 1) := by omega
  rw [index] at eq
  exact eq

private theorem actual_back (L : Nat) (a : Nat → Nat) (i : Nat)
    (ha : Admissible L a) (hi : i < L) :
    carry a (L - i) = (a i + carry a (L - (i + 1))) / 10 := by
  have tr := folded_carry_transition a L i hi ha.2.2.2.1
  have index : L - 1 - i = L - (i + 1) := by omega
  rw [index] at tr
  exact tr.2

private theorem growing_three_zero_impossible (L : Nat) (a b : Nat → Nat)
    (ha : Admissible L a) (hL : 2 ≤ L) (hc : carry a L = 1)
    (map : ∀ i, i < L + 1 → nextColumns a L i = b i)
    (b0 : b 0 = 3) (b1 : b 1 = 0) : False := by
  have cb := carry_bounded a L ha.2.2.1
  have e0 := next_column_overflow_outer a L (by omega) hc
  rw [map 0 (by omega), b0] at e0
  have low1 : carry a 1 = a 0 / 10 := rfl
  have back0 := actual_back L a 0 ha (by omega)
  change carry a L = (a 0 + carry a (L - 1)) / 10 at back0
  rw [hc] at back0
  obtain ⟨a0, c1⟩ := grow_head_three (a 0) (carry a 1) (carry a (L - 1))
    (ha.2.2.1 0 (by omega)) (cb 1 (by omega)) (cb (L - 1) (by omega))
    low1 back0 e0
  have e1 := actual_growing_eq L a 1 ha hc (by omega) (by omega)
  rw [map 1 (by omega), b1] at e1
  change 0 + 10 * (carry a 2 + carry a L) =
    a 1 + a 0 + carry a 1 + carry a (L - 1) at e1
  rw [hc, a0, c1] at e1
  have low2 : carry a 2 = (a 1 + carry a 1) / 10 := rfl
  rw [c1] at low2
  exact grow_zero_after_twelve (a 1) (carry a 2) (carry a (L - 1))
    (ha.2.2.1 1 (by omega)) (cb 2 (by omega)) (cb (L - 1) (by omega))
    low2 (by omega)

private theorem nongrowing_head_one_impossible (L : Nat) (a : Nat → Nat)
    (ha : Admissible L a) (hc : carry a L = 0)
    (head : nextColumns a L 0 = 1) : False := by
  have c := actual_ng_cell L a 0 ha hc ha.1
  rw [head] at c
  change Cell (a 0) 1 (carry a 0) (carry a L) (carry a 1) (carry a (L - 1)) at c
  have zero : carry a 0 = 0 := rfl
  rw [zero, hc] at c
  have forced := cell_one_low (a 0) (carry a 1) (carry a (L - 1)) c
  have positive := ha.2.1
  omega

private theorem cell_seventeen_one_zero (x lo bi : Nat)
    (h : Cell x 17 1 0 lo bi) : x = 8 ∧ lo = 0 ∧ bi = 0 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem cell_four_high (x lo bi : Nat)
    (h : Cell x 4 0 1 lo bi) : x = 12 ∧ lo = 1 ∧ bi = 0 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem two_after_two (x l b c : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (low : l = x / 10) (back : b = (x + c) / 10)
    (eq : 2 + 10 * l = x + 2 + b) :
    x = 0 ∧ l = 0 ∧ b = 0 := by omega

private theorem two_after_eleven (x l b c : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (low : l = (x + 1) / 10) (back : b = (x + c) / 10)
    (eq : 2 + 10 * (l + 1) = x + 12 + b) :
    (x = 0 ∧ l = 0 ∧ b = 0) ∨
      (x = 9 ∧ l = 1 ∧ b = 1 ∧ c = 1) := by omega

theorem retained_ng_maps_force_30954_tail
    (L : Nat) (u v q : Nat → Nat)
    (hu : Admissible L u) (hv : Admissible L v)
    (cu : carry u L = 0) (cv : carry v L = 0)
    (uv : ∀ i, i < L → nextColumns u L i = v i)
    (vq : ∀ i, i < L → nextColumns v L i = q i)
    (hL : 5 ≤ L)
    (ul : carry u 3 = 0) (ub : carry u (L - 3) = 0)
    (vl : carry v 3 = 1) (vb : carry v (L - 3) = 1)
    (q3 : q 3 = 1) (q4 : q 4 = 17) :
    v 3 = 10 ∧ carry v 4 = 1 ∧ carry v (L - 4) = 0 ∧
    v 4 = 8 ∧ carry v 5 = 0 ∧ carry v (L - 5) = 0 ∧
    u 3 = 5 ∧ carry u 4 = 0 ∧ carry u (L - 4) = 0 ∧
    u 4 = 4 ∧ carry u 5 = 0 ∧ carry u (L - 5) = 0 := by
  have cv3 := actual_ng_cell L v 3 hv cv (by omega)
  have cv4 := actual_ng_cell L v 4 hv cv (by omega)
  have cu3 := actual_ng_cell L u 3 hu cu (by omega)
  have cu4 := actual_ng_cell L u 4 hu cu (by omega)
  rw [vq 3 (by omega), q3] at cv3
  change Cell (v 3) 1 (carry v 3) (carry v (L - 3))
    (carry v 4) (carry v (L - 4)) at cv3
  rw [vl, vb] at cv3
  obtain ⟨v3, vl4, vb4⟩ :=
    cell_one_both (v 3) (carry v 4) (carry v (L - 4)) cv3
  rw [vq 4 (by omega), q4] at cv4
  change Cell (v 4) 17 (carry v 4) (carry v (L - 4))
    (carry v 5) (carry v (L - 5)) at cv4
  rw [vl4, vb4] at cv4
  obtain ⟨v4, vl5, vb5⟩ :=
    cell_seventeen_one_zero (v 4) (carry v 5) (carry v (L - 5)) cv4
  rw [uv 3 (by omega), v3] at cu3
  change Cell (u 3) 10 (carry u 3) (carry u (L - 3))
    (carry u 4) (carry u (L - 4)) at cu3
  rw [ul, ub] at cu3
  obtain ⟨u3, ul4, ub4⟩ :=
    cell_even 5 (u 3) (carry u 4) (carry u (L - 4)) cu3
  rw [uv 4 (by omega), v4] at cu4
  change Cell (u 4) 8 (carry u 4) (carry u (L - 4))
    (carry u 5) (carry u (L - 5)) at cu4
  rw [ul4, ub4] at cu4
  obtain ⟨u4, ul5, ub5⟩ :=
    cell_even 4 (u 4) (carry u 5) (carry u (L - 5)) cu4
  exact ⟨v3, vl4, vb4, v4, vl5, vb5, u3, ul4, ub4, u4, ul5, ub5⟩

private theorem ng_prefix_30954 (L : Nat) (r u : Nat → Nat)
    (hr : Admissible L r) (hL : 5 ≤ L) (hc : carry r L = 0)
    (map : ∀ i, i < L → nextColumns r L i = u i)
    (u0 : u 0 = 3) (u1 : u 1 = 0) (u2 : u 2 = 9)
    (u3 : u 3 = 5) (u4 : u 4 = 4) :
    r 0 = 1 ∧ r 1 = 10 ∧ carry r 1 = 0 ∧ carry r (L - 1) = 1 ∧
    carry r 2 = 1 ∧ carry r (L - 2) = 0 ∧
    ((r 2 = 4 ∧ carry r 3 = 0 ∧ carry r (L - 3) = 0 ∧
        r 3 = 2 ∧ carry r 4 = 0 ∧ carry r (L - 4) = 1 ∧
        r 4 = 12 ∧ carry r 5 = 1 ∧ carry r (L - 5) = 0) ∨
     (r 2 = 9 ∧ carry r 3 = 1 ∧ carry r (L - 3) = 0 ∧
        r 3 = 2 ∧ carry r 4 = 0 ∧ carry r (L - 4) = 0 ∧
        r 4 = 2 ∧ carry r 5 = 0 ∧ carry r (L - 5) = 0)) := by
  have c0 := actual_ng_cell L r 0 hr hc (by omega)
  rw [map 0 (by omega), u0] at c0
  have c1 := actual_ng_cell L r 1 hr hc (by omega)
  rw [map 1 (by omega), u1] at c1
  have c2 := actual_ng_cell L r 2 hr hc (by omega)
  rw [map 2 (by omega), u2] at c2
  have c3 := actual_ng_cell L r 3 hr hc (by omega)
  rw [map 3 (by omega), u3] at c3
  have c4 := actual_ng_cell L r 4 hr hc (by omega)
  rw [map 4 (by omega), u4] at c4
  change Cell (r 0) 3 (carry r 0) (carry r L)
    (carry r 1) (carry r (L - 1)) at c0
  have zero : carry r 0 = 0 := rfl
  rw [zero, hc] at c0
  obtain ⟨r0, l1, b1⟩ :=
    cell_three (r 0) (carry r 1) (carry r (L - 1)) c0
  change Cell (r 1) 0 (carry r 1) (carry r (L - 1))
    (carry r 2) (carry r (L - 2)) at c1
  change Cell (r 2) 9 (carry r 2) (carry r (L - 2))
    (carry r 3) (carry r (L - 3)) at c2
  change Cell (r 3) 5 (carry r 3) (carry r (L - 3))
    (carry r 4) (carry r (L - 4)) at c3
  change Cell (r 4) 4 (carry r 4) (carry r (L - 4))
    (carry r 5) (carry r (L - 5)) at c4
  rw [l1, b1] at c1
  obtain ⟨r1, l2, b2⟩ :=
    cell_zero (r 1) (carry r 2) (carry r (L - 2)) c1
  rw [l2, b2] at c2
  have branches := cell_nine (r 2) (carry r 3) (carry r (L - 3)) c2
  refine ⟨r0, r1, l1, b1, l2, b2, ?_⟩
  rcases branches with ⟨r2, l3, b3⟩ | ⟨r2, l3, b3⟩
  · rw [l3, b3] at c3
    obtain ⟨r3, l4, b4⟩ :=
      cell_five_zero (r 3) (carry r 4) (carry r (L - 4)) c3
    rw [l4, b4] at c4
    obtain ⟨r4, l5, b5⟩ :=
      cell_four_high (r 4) (carry r 5) (carry r (L - 5)) c4
    exact Or.inl ⟨r2, l3, b3, r3, l4, b4, r4, l5, b5⟩
  · rw [l3, b3] at c3
    obtain ⟨r3, l4, b4⟩ :=
      cell_five_one (r 3) (carry r 4) (carry r (L - 4)) c3
    rw [l4, b4] at c4
    obtain ⟨r4, l5, b5⟩ :=
      cell_even 2 (r 4) (carry r 5) (carry r (L - 5)) c4
    exact Or.inr ⟨r2, l3, b3, r3, l4, b4, r4, l5, b5⟩

private theorem growing_prefix_11922_ports (L : Nat) (a r : Nat → Nat)
    (ha : Admissible L a) (hL : 5 ≤ L) (hc : carry a L = 1)
    (map : ∀ i, i < L + 1 → nextColumns a L i = r i)
    (r0 : r 0 = 1) (r1 : r 1 = 10)
    (rows : (r 2 = 4 ∧ r 3 = 2 ∧ r 4 = 12) ∨
      (r 2 = 9 ∧ r 3 = 2 ∧ r 4 = 2)) :
    r 2 = 9 ∧ Growing1018Ports L a := by
  have cb := carry_bounded a L ha.2.2.1
  have e0 := next_column_overflow_outer a L (by omega) hc
  rw [map 0 (by omega), r0] at e0
  obtain ⟨a0, c1⟩ := grow_head_one (a 0) (carry a 1)
    ha.2.1 (ha.2.2.1 0 (by omega)) (cb 1 (by omega)) e0
  have low2 : carry a 2 = (a 1 + carry a 1) / 10 := rfl
  have back1 := actual_back L a 1 ha (by omega)
  change carry a (L - 1) = (a 1 + carry a (L - 2)) / 10 at back1
  have e1 := actual_growing_eq L a 1 ha hc (by omega) (by omega)
  rw [map 1 (by omega)] at e1
  change r 1 + 10 * (carry a 2 + carry a L) =
    a 1 + a 0 + carry a 1 + carry a (L - 1) at e1
  have low3 : carry a 3 = (a 2 + carry a 2) / 10 := rfl
  have back2 := actual_back L a 2 ha (by omega)
  change carry a (L - 2) = (a 2 + carry a (L - 3)) / 10 at back2
  have e2 := actual_growing_eq L a 2 ha hc (by omega) (by omega)
  rw [map 2 (by omega)] at e2
  change r 2 + 10 * (carry a 3 + carry a (L - 1)) =
    a 2 + a 1 + carry a 2 + carry a (L - 2) at e2
  have low4 : carry a 4 = (a 3 + carry a 3) / 10 := rfl
  have back3 := actual_back L a 3 ha (by omega)
  change carry a (L - 3) = (a 3 + carry a (L - 4)) / 10 at back3
  have e3 := actual_growing_eq L a 3 ha hc (by omega) (by omega)
  rw [map 3 (by omega)] at e3
  change r 3 + 10 * (carry a 4 + carry a (L - 2)) =
    a 3 + a 2 + carry a 3 + carry a (L - 3) at e3
  have low5 : carry a 5 = (a 4 + carry a 4) / 10 := rfl
  have back4 := actual_back L a 4 ha (by omega)
  change carry a (L - 4) = (a 4 + carry a (L - 5)) / 10 at back4
  have e4 := actual_growing_eq L a 4 ha hc (by omega) (by omega)
  rw [map 4 (by omega)] at e4
  change r 4 + 10 * (carry a 5 + carry a (L - 3)) =
    a 4 + a 3 + carry a 4 + carry a (L - 4) at e4
  rw [r1, hc, a0, c1] at e1
  rw [c1] at low2
  obtain ⟨a1, c2, b1⟩ := grow_second_ten (a 1) (carry a 2)
    (carry a (L - 1)) (carry a (L - 2))
    (ha.2.2.1 1 (by omega)) (cb 2 (by omega))
    (cb (L - 1) (by omega)) (cb (L - 2) (by omega))
    low2 back1 (by omega)
  rw [a1, c2, b1] at e2
  rw [c2] at low3
  have r2cases : r 2 = 4 ∨ r 2 = 9 := by
    rcases rows with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have third := grow_third_four_or_nine (a 2) (carry a 3)
    (carry a (L - 2)) (carry a (L - 3)) (r 2)
    (ha.2.2.1 2 (by omega)) (cb 3 (by omega))
    (cb (L - 2) (by omega)) (cb (L - 3) (by omega))
    r2cases low3 back2 (by omega)
  have r3 : r 3 = 2 := by rcases rows with h | h <;> omega
  have r4 : r 4 = 2 := by
    have r2 := third.1
    rcases rows with h | h <;> omega
  rw [r3] at e3
  rw [r4] at e4
  refine ⟨third.1, ?_⟩
  unfold Growing1018Ports
  refine ⟨a0, a1, c1, c2, b1, ?_⟩
  rcases third.2 with ⟨a2, c3, b2⟩ | ⟨a2, c3, b2, b3⟩
  · apply Or.inl
    refine ⟨a2, c3, b2, ?_⟩
    rw [a2, c3, b2] at e3
    rw [c3] at low4
    have fourth := grow_fourth_zero (a 3) (carry a 4)
      (carry a (L - 3)) (carry a (L - 4))
      (ha.2.2.1 3 (by omega)) (cb 4 (by omega))
      (cb (L - 3) (by omega)) (cb (L - 4) (by omega))
      (by simpa only [Nat.add_zero] using low4) back3 (by omega)
    rcases fourth with ⟨a3, c4, b3⟩ | ⟨a3, c4, b3⟩
    · rw [a3, c4, b3] at e4
      rw [c4] at low5
      obtain ⟨a4, c5, b4⟩ :=
        two_after_two (a 4) (carry a 5) (carry a (L - 4)) (carry a (L - 5))
          (ha.2.2.1 4 (by omega)) (cb 5 (by omega))
          (cb (L - 4) (by omega)) (cb (L - 5) (by omega))
          (by simpa only [Nat.add_zero] using low5) back4 (by omega)
      exact Or.inl ⟨a3, c4, b3, a4, c5, b4⟩
    · rw [a3, c4, b3] at e4
      rw [c4] at low5
      have fifth :=
        two_after_eleven (a 4) (carry a 5) (carry a (L - 4)) (carry a (L - 5))
          (ha.2.2.1 4 (by omega)) (cb 5 (by omega))
          (cb (L - 4) (by omega)) (cb (L - 5) (by omega))
          low5 back4 (by omega)
      exact Or.inr ⟨a3, c4, b3, fifth⟩
  · apply Or.inr
    rw [a2, c3, b2, b3] at e3
    rw [c3] at low4
    rw [b3] at back3
    obtain ⟨a3, c4⟩ := grow_fourth_nine (a 3) (carry a 4) (carry a (L - 4))
      (ha.2.2.1 3 (by omega)) (cb 4 (by omega)) (cb (L - 4) (by omega))
      low4 back3 (by omega)
    rw [a3, c4, b3] at e4
    rw [c4] at low5
    have fifth :=
      two_after_eleven (a 4) (carry a 5) (carry a (L - 4)) (carry a (L - 5))
        (ha.2.2.1 4 (by omega)) (cb 5 (by omega))
        (cb (L - 4) (by omega)) (cb (L - 5) (by omega))
        low5 back4 (by omega)
    exact ⟨a2, c3, b2, b3, a3, c4, fifth⟩

theorem two_incoming_three_zero_nine_five_four
    (L M N : Nat) (a r u : Nat → Nat)
    (ha : Admissible L a) (hr : Admissible M r)
    (hAr : nextWidth a L = M) (hRu : nextWidth r M = N)
    (mapAr : ∀ i, i < M → nextColumns a L i = r i)
    (mapRu : ∀ i, i < N → nextColumns r M i = u i)
    (hN : 6 ≤ N)
    (u0 : u 0 = 3) (u1 : u 1 = 0) (u2 : u 2 = 9)
    (u3 : u 3 = 5) (u4 : u 4 = 4) :
    carry r M = 0 ∧ M = N ∧ carry a L = 1 ∧ L + 1 = M ∧
      Forced11922Ports M r ∧ Growing1018Ports L a := by
  have crBound := carry_bounded r M hr.2.2.1 M (by omega)
  have cr0 : carry r M = 0 := by
    by_contra hn
    have cr1 : carry r M = 1 := by omega
    have width : M + 1 = N := by simpa [nextWidth, hn] using hRu
    exact growing_three_zero_impossible M r u hr (by omega) cr1
      (fun i hi => mapRu i (by omega)) u0 u1
  have widthR : M = N := by simpa [nextWidth, cr0] using hRu
  have rows := ng_prefix_30954 M r u hr (by omega) cr0
    (fun i hi => mapRu i (by omega)) u0 u1 u2 u3 u4
  have caBound := carry_bounded a L ha.2.2.1 L (by omega)
  have ca1 : carry a L = 1 := by
    by_cases hz : carry a L = 0
    · exact False.elim (nongrowing_head_one_impossible L a ha hz
        ((mapAr 0 (by omega)).trans rows.1))
    · omega
  have widthA : L + 1 = M := by simpa [nextWidth, ca1] using hAr
  have rowCases : (r 2 = 4 ∧ r 3 = 2 ∧ r 4 = 12) ∨
      (r 2 = 9 ∧ r 3 = 2 ∧ r 4 = 2) := by
    rcases rows.2.2.2.2.2.2 with
      ⟨r2, _l3, _b3, r3, _l4, _b4, r4, _l5, _b5⟩ |
      ⟨r2, _l3, _b3, r3, _l4, _b4, r4, _l5, _b5⟩
    · exact Or.inl ⟨r2, r3, r4⟩
    · exact Or.inr ⟨r2, r3, r4⟩
  have older := growing_prefix_11922_ports L a r ha (by omega) ca1
    (fun i hi => mapAr i (by omega)) rows.1 rows.2.1 rowCases
  refine ⟨cr0, widthR, ca1, widthA, ?_, older.2⟩
  have selected := older.1
  rcases rows with ⟨r0, r1, l1, b1, l2, b2, branches⟩
  rcases branches with
    ⟨r2, l3, b3, r3, l4, b4, r4, l5, b5⟩ |
    ⟨r2, l3, b3, r3, l4, b4, r4, l5, b5⟩
  · omega
  · exact ⟨r0, r1, r2, r3, r4, l1, l2, l3, l4, l5, b1, b2, b3, b4, b5⟩

#print axioms Forced11922Ports
#print axioms Growing1018Ports
#print axioms retained_ng_maps_force_30954_tail
#print axioms two_incoming_three_zero_nine_five_four
end Direct196Nongrowth.TwoEntrySeventeenBackwardCore
