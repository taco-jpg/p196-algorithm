import P196.Direct196Nongrowth.TwoEntryPrefix30951Obstruction
import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineCore

/-! SOURCE_ONLY_UNCOMPILED. SAME physical contraction after q3=1.
The old prefix obstruction and complete-family sources remain unchanged. -/
namespace Direct196Nongrowth.TwoEntryOneNextContractionCore
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryUniformNineBandCore
open Direct196Nongrowth.TwoEntryCoupledNineBandCore
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
set_option autoImplicit false
set_option Elab.async false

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

private theorem cell_one_both (x lo bi : Nat) (h : Cell x 1 1 1 lo bi) :
    x = 10 ∧ lo = 1 ∧ bi = 0 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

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

private theorem actual_back (L : Nat) (a : Nat → Nat) (i : Nat)
    (ha : Admissible L a) (hi : i < L) :
    carry a (L - i) = (a i + carry a (L - (i + 1))) / 10 := by
  have tr := folded_carry_transition a L i hi ha.2.2.2.1
  have index : L - 1 - i = L - (i + 1) := by omega
  rw [index] at tr
  exact tr.2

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

private theorem cell_seven_one_zero (x lo bi : Nat)
    (h : Cell x 7 1 0 lo bi) : x = 3 ∧ lo = 0 ∧ bi = 0 := by
  rcases h with ⟨hx, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

private theorem cell_nine_domain (y b bi : Nat)
    (h : Cell 9 y 0 b 0 bi) (dom : y = 4 ∨ y = 9 ∨ y = 14) :
    y = 9 ∧ b = 1 ∧ bi = 1 := by
  rcases h with ⟨_hx, _hl, hb, _hlo, hbi, _low, back, eq⟩
  rcases dom with h4 | h9 | h14 <;> omega

private theorem cell_nine_zero_one (y bi : Nat)
    (h : Cell 9 y 0 1 0 bi) : y = 9 ∧ bi = 1 := by
  rcases h with ⟨_hx, _hl, _hb, _hlo, hbi, _low, back, eq⟩
  omega

private theorem growing_after_one (x y lo b bi : Nat)
    (hx : x ≤ 18) (hl : lo ≤ 1) (hb : b ≤ 1) (hbi : bi ≤ 1)
    (low : lo = x / 10) (back : b = (x + bi) / 10)
    (eq : y + 10 * lo = x + 1 + b) :
    y ≤ 11 ∧
      (y = 9 →
        (x = 8 ∧ lo = 0 ∧ b = 0) ∨
        (x = 17 ∧ lo = 1 ∧ b = 1)) := by
  constructor
  · omega
  · intro hy
    by_cases hsmall : x < 10
    · apply Or.inl
      omega
    · apply Or.inr
      omega

private theorem cell_upper_eleven_high_output (x y lo bi : Nat)
    (h : Cell x y 0 1 lo bi) (hx : x ≤ 11) (hy : 9 ≤ y) :
    x = 9 ∧ y = 9 ∧ lo = 0 ∧ bi = 1 := by
  rcases h with ⟨_hx18, _hl, _hh, hlo, hbi, low, back, eq⟩
  omega

theorem retained_ng_maps_force_30951_tail_seven
    (L : Nat) (u v q : Nat → Nat)
    (hu : Admissible L u) (hv : Admissible L v)
    (cu : carry u L = 0) (cv : carry v L = 0)
    (uv : ∀ i, i < L → nextColumns u L i = v i)
    (vq : ∀ i, i < L → nextColumns v L i = q i)
    (hL : 5 ≤ L)
    (ul : carry u 3 = 0) (ub : carry u (L - 3) = 0)
    (vl : carry v 3 = 1) (vb : carry v (L - 3) = 1)
    (q3 : q 3 = 1) (q4 : q 4 = 7) :
    v 3 = 10 ∧ carry v 4 = 1 ∧ carry v (L - 4) = 0 ∧
    v 4 = 3 ∧ u 3 = 5 ∧ carry u 4 = 0 ∧
    carry u (L - 4) = 0 ∧ u 4 = 1 := by
  have cv3 := actual_ng_cell L v 3 hv cv (by omega)
  have cv4 := actual_ng_cell L v 4 hv cv (by omega)
  have cu3 := actual_ng_cell L u 3 hu cu (by omega)
  have cu4 := actual_ng_cell L u 4 hu cu (by omega)
  rw [vq 3 (by omega), q3] at cv3
  change Cell (v 3) 1 (carry v 3) (carry v (L - 3)) (carry v 4) (carry v (L - 4)) at cv3
  rw [vl, vb] at cv3
  obtain ⟨v3, vl4, vb4⟩ := cell_one_both (v 3) (carry v 4) (carry v (L - 4)) cv3
  rw [vq 4 (by omega), q4] at cv4
  change Cell (v 4) 7 (carry v 4) (carry v (L - 4)) (carry v 5) (carry v (L - 5)) at cv4
  rw [vl4, vb4] at cv4
  have v4 := cell_seven_one_zero (v 4) (carry v 5) (carry v (L - 5)) cv4
  rw [uv 3 (by omega), v3] at cu3
  change Cell (u 3) 10 (carry u 3) (carry u (L - 3)) (carry u 4) (carry u (L - 4)) at cu3
  rw [ul, ub] at cu3
  obtain ⟨u3, ul4, ub4⟩ := cell_even 5 (u 3) (carry u 4) (carry u (L - 4)) cu3
  rw [uv 4 (by omega), v4.1] at cu4
  change Cell (u 4) 3 (carry u 4) (carry u (L - 4)) (carry u 5) (carry u (L - 5)) at cu4
  rw [ul4, ub4] at cu4
  have u4 := cell_three (u 4) (carry u 5) (carry u (L - 5)) cu4
  exact ⟨v3, vl4, vb4, v4.1, u3, ul4, ub4, u4.1⟩

/-- The same retained nine state at3 propagates once when q3=1.
The only physical next coefficients are8 and17; their actual cuts remain
correlated. No absolute clock or actual-orbit assumption is used here. -/
theorem one_at_retained_nine
    (W P : Nat) (q h p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hW : 5 ≤ W)
    (q0 : q 0 = 12) (q1 : q 1 = 1) (q2 : q 2 = 17)
    (qb1 : carry q (W - 1) = 0) (qb2 : carry q (W - 2) = 1)
    (start : CoupledNineAt P h p g 3) (q3 : q 3 = 1) :
    GrowingCoupledNineAt W P q h p g 3 ∧
    GrowingCoupledNineAt W P q h p g 4 ∧
    h 3 = 9 ∧ h 4 = 9 ∧ p 3 = 9 ∧ p 4 = 9 ∧
    g 3 = 9 ∧ g 4 = 9 ∧ carry q 4 = 0 ∧ carry q (W - 3) = 0 ∧
    ((q 4 = 8 ∧ carry q 5 = 0 ∧ carry q (W - 4) = 0) ∨
     (q 4 = 17 ∧ carry q 5 = 1 ∧ carry q (W - 4) = 1)) := by
  have width := ctx.1
  have aq := ctx.2.1
  have endq := ctx.2.2.1
  have qmap := ctx.2.2.2.1
  have old := ctx.2.2.2.2
  rcases old with ⟨ah, ap, ag, endh, endp, endg, hp, pg, guard⟩
  have same : SameCoupledContext P h p g :=
    ⟨ah, ap, ag, endh, endp, endg, hp, pg, guard⟩
  have cbq := carry_bounded q W aq.2.2.1
  have cbh := carry_bounded h P ah.2.2.1
  have cbp := carry_bounded p P ap.2.2.1
  have lowq : carry q 1 = 1 ∧ carry q 2 = 0 ∧
      carry q 3 = 1 ∧ carry q 4 = 0 := by
    simp only [carry, q0, q1, q2, q3]
    decide
  rcases lowq with ⟨lq1, lq2, lq3, lq4⟩
  have backq3 := actual_back W q 3 aq (by omega)
  have bq4bound := cbq (W - 4) (by omega)
  have bq3 : carry q (W - 3) = 0 := by
    rw [q3] at backq3
    omega
  have eq0 := next_column_overflow_outer q W (by omega) endq
  rw [qmap 0 (by omega), q0, lq1] at eq0
  have h0 : h 0 = 3 := by omega
  have eq1 := actual_growing_eq W q 1 aq endq (by omega) (by omega)
  rw [qmap 1 (by omega)] at eq1
  change h 1 + 10 * (carry q 2 + carry q W) =
    q 1 + q 0 + carry q 1 + carry q (W - 1) at eq1
  rw [q1, q0, lq1, lq2, endq, qb1] at eq1
  have h1 : h 1 = 4 := by omega
  have eq2 := actual_growing_eq W q 2 aq endq (by omega) (by omega)
  rw [qmap 2 (by omega)] at eq2
  change h 2 + 10 * (carry q 3 + carry q (W - 1)) =
    q 2 + q 1 + carry q 2 + carry q (W - 2) at eq2
  rw [q2, q1, lq2, lq3, qb1, qb2] at eq2
  have h2 : h 2 = 9 := by omega
  have eq3 := actual_growing_eq W q 3 aq endq (by omega) (by omega)
  rw [qmap 3 (by omega)] at eq3
  change h 3 + 10 * (carry q 4 + carry q (W - 2)) =
    q 3 + q 2 + carry q 3 + carry q (W - 3) at eq3
  rw [q3, q2, lq3, lq4, qb2, bq3] at eq3
  have h3 : h 3 = 9 := by omega
  have lowh : carry h 1 = 0 ∧ carry h 2 = 0 ∧
      carry h 3 = 0 ∧ carry h 4 = 0 := by
    simp only [carry, h0, h1, h2, h3]
    decide
  rcases lowh with ⟨lh1, lh2, lh3, lh4⟩
  have ep0 := next_column_no_overflow h P 0 (by omega) ah.2.2.2.1 endh
  rw [hp 0 (by omega), h0] at ep0
  change p 0 + 10 * (carry h 1 + carry h P) =
    6 + 0 + carry h (P - 1) at ep0
  rw [lh1, endh] at ep0
  have p0bound : p 0 ≤ 9 := by
    have hb := cbh (P - 1) (by omega)
    omega
  have ep1 := next_column_no_overflow h P 1 (by omega) ah.2.2.2.1 endh
  rw [hp 1 (by omega), h1] at ep1
  have idxH1 : P - 1 - 1 = P - 2 := by omega
  rw [idxH1, lh1, lh2] at ep1
  have p1bound : p 1 ≤ 9 := by
    have hb := cbh (P - 2) (by omega)
    omega
  have lp1 : carry p 1 = 0 := by
    change (p 0 + 0) / 10 = 0
    omega
  have lp2 : carry p 2 = 0 := by
    change (p 1 + carry p 1) / 10 = 0
    rw [lp1]
    omega
  have hc3 := actual_ng_cell P h 3 ah endh (by omega)
  rw [hp 3 (by omega), h3] at hc3
  change Cell 9 (p 3) (carry h 3) (carry h (P - 3))
    (carry h 4) (carry h (P - 4)) at hc3
  rw [lh3, lh4] at hc3
  obtain ⟨p3, bh3, bh4⟩ :=
    cell_nine_domain (p 3) (carry h (P - 3)) (carry h (P - 4))
      hc3 start.2.2.2.1
  have backh2 := actual_back P h 2 ah (by omega)
  rw [h2, bh3] at backh2
  have bh2 : carry h (P - 2) = 1 := by omega
  have hc2 := actual_ng_cell P h 2 ah endh (by omega)
  rw [hp 2 (by omega), h2] at hc2
  change Cell 9 (p 2) (carry h 2) (carry h (P - 2))
    (carry h 3) (carry h (P - 3)) at hc2
  rw [lh2, lh3, bh2] at hc2
  obtain ⟨p2, _bh3⟩ := cell_nine_zero_one (p 2) (carry h (P - 3)) hc2
  have lp3 : carry p 3 = 0 := by
    change (p 2 + carry p 2) / 10 = 0
    rw [p2, lp2]
    decide
  have lp4 : carry p 4 = 0 := by
    change (p 3 + carry p 3) / 10 = 0
    rw [p3, lp3]
    decide
  have pc3 := actual_ng_cell P p 3 ap endp (by omega)
  rw [pg 3 (by omega), p3, start.1.1] at pc3
  change Cell 9 9 (carry p 3) (carry p (P - 3))
    (carry p 4) (carry p (P - 4)) at pc3
  rw [lp3, lp4] at pc3
  obtain ⟨_g3, _bp3, bp4⟩ :=
    cell_nine_domain 9 (carry p (P - 3)) (carry p (P - 4)) pc3
      (Or.inr (Or.inl rfl))
  have g3 : g 3 = 9 := start.1.1
  have eq4 := actual_growing_eq W q 4 aq endq (by omega) (by omega)
  rw [qmap 4 (by omega)] at eq4
  change h 4 + 10 * (carry q 5 + carry q (W - 3)) =
    q 4 + q 3 + carry q 4 + carry q (W - 4) at eq4
  rw [bq3, q3, lq4] at eq4
  have lq5 : carry q 5 = q 4 / 10 := by
    change (q 4 + carry q 4) / 10 = q 4 / 10
    rw [lq4]
    rfl
  have backq4 := actual_back W q 4 aq (by omega)
  have qstep := growing_after_one (q 4) (h 4) (carry q 5)
    (carry q (W - 4)) (carry q (W - 5))
    (aq.2.2.1 4 (by omega)) (cbq 5 (by omega))
    (cbq (W - 4) (by omega)) (cbq (W - 5) (by omega))
    lq5 backq4 (by omega)
  have backp4 := actual_back P p 4 ap (by omega)
  rw [bp4] at backp4
  have p4lower : 9 ≤ p 4 := by
    have hb := cbp (P - 5) (by omega)
    omega
  have hc4 := actual_ng_cell P h 4 ah endh (by omega)
  rw [hp 4 (by omega)] at hc4
  change Cell (h 4) (p 4) (carry h 4) (carry h (P - 4))
    (carry h 5) (carry h (P - 5)) at hc4
  rw [lh4, bh4] at hc4
  obtain ⟨h4, p4, _lh5, _bh5⟩ :=
    cell_upper_eleven_high_output (h 4) (p 4) (carry h 5)
      (carry h (P - 5)) hc4 qstep.1 p4lower
  have lp5 : carry p 5 = 0 := by
    change (p 4 + carry p 4) / 10 = 0
    rw [p4, lp4]
    decide
  have pc4 := actual_ng_cell P p 4 ap endp (by omega)
  rw [pg 4 (by omega), p4] at pc4
  change Cell 9 (g 4) (carry p 4) (carry p (P - 4))
    (carry p 5) (carry p (P - 5)) at pc4
  rw [lp4, lp5, bp4] at pc4
  obtain ⟨g4, _bp5⟩ := cell_nine_zero_one (g 4) (carry p (P - 5)) pc4
  have band4 : NineBandAt P g 4 :=
    (nine_band_step_iff P g 3 ag endg guard (by omega) start.1).1.mpr g4
  have full3 := growing_nine_at W P q h p g 3 ctx (by omega) (by omega) start
  have full4 := growing_nine_at W P q h p g 4 ctx (by omega) (by omega)
    (nine_coupled_at P h p g 4 same (by omega) band4)
  exact ⟨full3, full4, h3, h4, p3, p4, g3, g4, lq4, bq3, qstep.2 h4⟩

#print axioms retained_ng_maps_force_30951_tail_seven
#print axioms one_at_retained_nine
end Direct196Nongrowth.TwoEntryOneNextContractionCore
