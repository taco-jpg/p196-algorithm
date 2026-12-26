import P196.ResidualFivePastPrefix

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
A fourth inverse boundary for the complete residual-five fiber.

Both possible source widths are retained. The equal-width branch forces
the correlated prefix 2,13,11. The shorter, overflowing branch forces
14 followed by two actual coefficient/carry alternatives. These are
necessary conditions on genuine ordinary reverse-and-add predecessors.
They do not assert that every locally permitted alternative has a full
digit realization, arbitrary-depth ancestry, or entry from 196.

This source is pending independent review and strict verification.
-/

namespace P196.ResidualFiveFourthPastBoundary

open Agent101 DecimalDigits FoldedDecimal Lychrel196
open P196.ResidualFivePastPrefix

/-- The two actual source-width alternatives, including the low and
reverse carries attached to the same coefficient word. -/
def FourthPastBoundary (r : Nat) (q : Nat → Nat) (L : Nat) : Prop :=
  (L = 2 * r + 3 ∧ carry q L = 0 ∧
    q 0 = 2 ∧ q 1 = 13 ∧ q 2 = 11 ∧
    carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
    carry q (L - 1) = 1 ∧ carry q (L - 2) = 1 ∧ carry q (L - 3) = 1) ∨
  (L + 1 = 2 * r + 3 ∧ carry q L = 1 ∧ q 0 = 14 ∧ carry q 1 = 1 ∧
    ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
      (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
    ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
      (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)))

private theorem quotient_zero_bound (a b : Nat)
    (h : (a + b) / 10 = 0) : a ≤ 9 := by
  omega

private theorem small_quotient (a : Nat) (ha : a ≤ 9) :
    a / 10 = 0 := by
  omega

private theorem half_five (a b : Nat) (hb : b ≤ 1)
    (he : 5 = 2 * a + b) : a = 2 ∧ b = 1 := by
  omega

private theorem seven_same_width (a lo hi : Nat)
    (hlo : lo ≤ 1) (hhi : hi ≤ 1)
    (hhigh : 1 = (a + hi) / 10)
    (he : 7 + 10 * (lo + 1) = 2 * a + hi) :
    a = 13 ∧ lo = 1 ∧ hi = 1 := by
  have hl : lo = 0 ∨ lo = 1 := by omega
  have hh : hi = 0 ∨ hi = 1 := by omega
  rcases hl with rfl | rfl <;> rcases hh with rfl | rfl <;> omega

private theorem four_same_width (a lo hi : Nat)
    (hlo : lo ≤ 1) (hhi : hi ≤ 1)
    (hhigh : 1 = (a + hi) / 10)
    (he : 4 + 10 * (lo + 1) = 2 * a + 1 + hi) :
    a = 11 ∧ lo = 1 ∧ hi = 1 := by
  have hl : lo = 0 ∨ lo = 1 := by omega
  have hh : hi = 0 ∨ hi = 1 := by omega
  rcases hl with rfl | rfl <;> rcases hh with rfl | rfl <;> omega

private theorem overflow_outer_five (a c : Nat) (hc : c ≤ 1)
    (he : 5 + 10 * c = a + 1) :
    (a = 4 ∧ c = 0) ∨ (a = 14 ∧ c = 1) := by
  omega

/-- The reverse carry is tied to the actual next inner carry. -/
private theorem two_or_eleven (a lo hi back : Nat)
    (hlo : lo ≤ 1) (hhi : hi ≤ 1) (hback : back ≤ 1)
    (he : 2 + 10 * lo = a + hi)
    (hphysical : hi = (a + back) / 10) :
    (a = 2 ∧ lo = 0 ∧ hi = 0) ∨
      (a = 11 ∧ lo = 1 ∧ hi = 1) := by
  have hl : lo = 0 ∨ lo = 1 := by omega
  have hh : hi = 0 ∨ hi = 1 := by omega
  rcases hl with rfl | rfl <;> rcases hh with rfl | rfl <;> omega

private theorem overflow_seven_balance (a lo hi : Nat)
    (he : 7 + 10 * (lo + 1) = a + 14 + 1 + hi) :
    2 + 10 * lo = a + hi := by
  omega

private theorem overflow_four_balance
    (a previous lo hi previousLow previousHigh : Nat)
    (hprevious :
      (previous = 2 ∧ previousLow = 0 ∧ previousHigh = 0) ∨
      (previous = 11 ∧ previousLow = 1 ∧ previousHigh = 1))
    (he : 4 + 10 * (lo + previousHigh) =
      a + previous + previousLow + hi) :
    2 + 10 * lo = a + hi := by
  rcases hprevious with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

private theorem step_positive (p : Nat) (hp : 0 < p) :
    0 < step p := by
  unfold step
  omega

private theorem no_overflow_five_seven_four
    (q : Nat → Nat) (L : Nat) (hL : 2 < L)
    (ha : Admissible L q) (hc : carry q L = 0)
    (hn0 : nextColumns q L 0 = 5)
    (hn1 : nextColumns q L 1 = 7)
    (hn2 : nextColumns q L 2 = 4) :
    q 0 = 2 ∧ q 1 = 13 ∧ q 2 = 11 ∧
      carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
      carry q (L - 1) = 1 ∧ carry q (L - 2) = 1 ∧
      carry q (L - 3) = 1 := by
  have hb := carry_bounded q L ha.2.2.1
  have hback0 : 0 = (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_zero, hc] using
      (folded_carry_transition q L 0 (by omega) ha.2.2.2.1).2
  have hsmall := quotient_zero_bound _ _ hback0.symm
  have hc0 : carry q 0 = 0 := rfl
  have hc1 : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    simpa only [Nat.add_zero] using small_quotient (q 0) hsmall
  have he0 := next_column_no_overflow q L 0 (by omega) ha.2.2.2.1 hc
  have he0' : 5 = 2 * q 0 + carry q (L - 1) := by
    simpa only [hn0, hc1, Nat.sub_zero, hc, hc0,
      Nat.zero_add, Nat.add_zero, Nat.mul_zero] using he0
  obtain ⟨hq0, ht1⟩ :=
    half_five _ _ (hb (L - 1) (by omega)) he0'
  have hback1 : 1 = (q 1 + carry q (L - 2)) / 10 := by
    simpa only [ht1, show L - 1 - 1 = L - 2 by omega] using
      (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  have he1' : 7 + 10 * (carry q 2 + 1) =
      2 * q 1 + carry q (L - 2) := by
    simpa only [hn1, ht1, hc1,
      show L - 1 - 1 = L - 2 by omega, Nat.add_zero] using he1
  obtain ⟨hq1, hc2, ht2⟩ :=
    seven_same_width (q 1) (carry q 2) (carry q (L - 2))
      (hb 2 (by omega)) (hb (L - 2) (by omega)) hback1 he1'
  have hback2 : 1 = (q 2 + carry q (L - 3)) / 10 := by
    simpa only [ht2, show L - 1 - 2 = L - 3 by omega] using
      (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hc
  have he2' : 4 + 10 * (carry q 3 + 1) =
      2 * q 2 + 1 + carry q (L - 3) := by
    simpa only [hn2, ht2, hc2,
      show L - 1 - 2 = L - 3 by omega] using he2
  obtain ⟨hq2, hc3, ht3⟩ :=
    four_same_width (q 2) (carry q 3) (carry q (L - 3))
      (hb 3 (by omega)) (hb (L - 3) (by omega)) hback2 he2'
  exact ⟨hq0, hq1, hq2, hc1, hc2, hc3, ht1, ht2, ht3⟩

private theorem overflow_five_seven_four
    (q : Nat → Nat) (L : Nat) (hL : 2 < L)
    (ha : Admissible L q) (hc : carry q L = 1)
    (hn0 : nextColumns q L 0 = 5)
    (hn1 : nextColumns q L 1 = 7)
    (hn2 : nextColumns q L 2 = 4) :
    q 0 = 14 ∧ carry q 1 = 1 ∧
      ((q 1 = 2 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
        (q 1 = 11 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) ∧
      ((q 2 = 2 ∧ carry q 3 = 0 ∧ carry q (L - 2) = 0) ∨
        (q 2 = 11 ∧ carry q 3 = 1 ∧ carry q (L - 2) = 1)) := by
  have hb := carry_bounded q L ha.2.2.1
  have he0 := next_column_overflow_outer q L (by omega) hc
  rw [hn0] at he0
  have houter : q 0 = 14 ∧ carry q 1 = 1 := by
    rcases overflow_outer_five (q 0) (carry q 1)
        (hb 1 (by omega)) he0 with h4 | h14
    · have hsmall : q 0 ≤ 8 := by rw [h4.1]; decide
      have hz := NormalizationBridge.outer_small_no_overflow q L ha hsmall
      rw [hc] at hz
      exact False.elim (Nat.one_ne_zero hz)
    · exact h14
  have hback1 : carry q (L - 1) =
      (q 1 + carry q (L - 2)) / 10 := by
    simpa only [show L - 1 - 1 = L - 2 by omega] using
      (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have he1 := next_column_overflow_interior q L 1 (by omega) (by omega)
    ha.2.2.2.1 hc
  have he1' : 7 + 10 * (carry q 2 + 1) =
      q 1 + 14 + 1 + carry q (L - 1) := by
    simpa only [hn1, show L - 1 + 1 = L by omega,
      hc, houter.1, houter.2] using he1
  have hchoice1 := two_or_eleven (q 1) (carry q 2)
    (carry q (L - 1)) (carry q (L - 2))
    (hb 2 (by omega)) (hb (L - 1) (by omega)) (hb (L - 2) (by omega))
    (overflow_seven_balance _ _ _ he1') hback1
  have hback2 : carry q (L - 2) =
      (q 2 + carry q (L - 3)) / 10 := by
    simpa only [show L - 1 - 2 = L - 3 by omega] using
      (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have he2 := next_column_overflow_interior q L 2 (by omega) (by omega)
    ha.2.2.2.1 hc
  have he2' : 4 + 10 * (carry q 3 + carry q (L - 1)) =
      q 2 + q 1 + carry q 2 + carry q (L - 2) := by
    simpa only [hn2, show L - 2 + 1 = L - 1 by omega] using he2
  have hbalance := overflow_four_balance (q 2) (q 1) (carry q 3)
    (carry q (L - 2)) (carry q 2) (carry q (L - 1)) hchoice1 he2'
  have hchoice2 := two_or_eleven (q 2) (carry q 3)
    (carry q (L - 2)) (carry q (L - 3))
    (hb 3 (by omega)) (hb (L - 2) (by omega)) (hb (L - 3) (by omega))
    hbalance hback2
  exact ⟨houter.1, houter.2, hchoice1, hchoice2⟩

/-- Four genuine predecessor edges force one of two correlated boundary
states. Equal width yields 2,13,11 and terminal carry zero; the shorter
source has terminal carry one, outer coefficient14, and actual2/11
choices at the next two positions. No choice is asserted realizable. -/
theorem canonical_fourth_predecessor_boundary
    (r p L : Nat) (d : Nat → Nat)
    (hp : Canonical p d L)
    (h : step (step (step (step p))) ∈ Agent103.ResidualFiveFibers.fiber r) :
    2 ≤ r ∧ FourthPastBoundary r (columnSum d L) L := by
  let q := columnSum d L
  have ha := NormalizationBridge.canonical_admissible p d L hp
  rcases actual_overflow_cases d L hp.2.1 with hc | hc
  · change carry q L = 0 at hc
    let e := output q
    have he : Canonical (step p) e L :=
      canonical_next_no_overflow p d L hp hc
    obtain ⟨hr, hL, _hterminal, hn0, hn1, hn2,
        _hlow1, _hlow2, _hlow3, _hhigh1, _hhigh2, _hhigh3⟩ :=
      canonical_third_predecessor_boundary r (step p) L e he h
    have hn0' : nextColumns q L 0 = 5 := by
      simpa only [nextColumns, hc, if_true, e] using hn0
    have hn1' : nextColumns q L 1 = 7 := by
      simpa only [nextColumns, hc, if_true, e] using hn1
    have hn2' : nextColumns q L 2 = 4 := by
      simpa only [nextColumns, hc, if_true, e] using hn2
    obtain ⟨hq0, hq1, hq2, hc1, hc2, hc3, ht1, ht2, ht3⟩ :=
      no_overflow_five_seven_four q L (by omega) ha hc hn0' hn1' hn2'
    exact ⟨hr, Or.inl
      ⟨hL, hc, hq0, hq1, hq2, hc1, hc2, hc3, ht1, ht2, ht3⟩⟩
  · change carry q L = 1 at hc
    let e := extended q L
    have he : Canonical (step p) e (L + 1) :=
      canonical_next_overflow p d L hp hc
    obtain ⟨hr, hL, _hterminal, hn0, hn1, hn2,
        _hlow1, _hlow2, _hlow3, _hhigh1, _hhigh2, _hhigh3⟩ :=
      canonical_third_predecessor_boundary r (step p) (L + 1) e he h
    have hn0' : nextColumns q L 0 = 5 := by
      simpa only [nextColumns, hc, Nat.one_ne_zero, if_false, e] using hn0
    have hn1' : nextColumns q L 1 = 7 := by
      simpa only [nextColumns, hc, Nat.one_ne_zero, if_false, e] using hn1
    have hn2' : nextColumns q L 2 = 4 := by
      simpa only [nextColumns, hc, Nat.one_ne_zero, if_false, e] using hn2
    obtain ⟨hq0, hc1, hchoice1, hchoice2⟩ :=
      overflow_five_seven_four q L (by omega) ha hc hn0' hn1' hn2'
    exact ⟨hr, Or.inr ⟨hL, hc, hq0, hc1, hchoice1, hchoice2⟩⟩

/-- The boundary concerns the same five ordinary canonical states.
The final three width changes remain exactly0,1,0; the first edge keeps
both alternatives and all coefficient/carry correlations. -/
theorem positive_fourth_predecessor_clock
    (r p : Nat) (hp : 0 < p)
    (h : step (step (step (step p))) ∈ Agent103.ResidualFiveFibers.fiber r) :
    2 ≤ r ∧ ∃ (L : Nat) (d0 d1 d2 d3 d4 : Nat → Nat),
      Canonical p d0 L ∧
      Canonical (step p) d1 (2 * r + 3) ∧
      Canonical (step (step p)) d2 (2 * r + 3) ∧
      Canonical (step (step (step p))) d3 (2 * r + 4) ∧
      Canonical (step (step (step (step p)))) d4 (2 * r + 4) ∧
      FourthPastBoundary r (columnSum d0 L) L ∧
      carry (columnSum d1 (2 * r + 3)) (2 * r + 3) = 0 ∧
      carry (columnSum d2 (2 * r + 3)) (2 * r + 3) = 1 ∧
      carry (columnSum d3 (2 * r + 4)) (2 * r + 4) = 0 ∧
      columnSum d1 (2 * r + 3) 0 = 5 ∧
      columnSum d1 (2 * r + 3) 1 = 7 ∧
      columnSum d1 (2 * r + 3) 2 = 4 ∧
      columnSum d2 (2 * r + 3) 0 = 10 ∧
      columnSum d2 (2 * r + 3) 1 = 14 ∧
      columnSum d2 (2 * r + 3) 2 = 9 ∧
      columnSum d3 (2 * r + 4) 0 = 1 ∧
      columnSum d3 (2 * r + 4) 1 = 6 ∧
      columnSum d3 (2 * r + 4) 2 = 4 := by
  obtain ⟨d0, L, h0⟩ := canonical_exists p hp
  obtain ⟨hr, hboundary⟩ :=
    canonical_fourth_predecessor_boundary r p L d0 h0 h
  obtain ⟨_hr, d1, d2, d3, d4, h1, h2, h3, h4, hc1, hc2, hc3,
      ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd1, hd2⟩ :=
    positive_third_predecessor_clock r (step p) (step_positive p hp) h
  exact ⟨hr, L, d0, d1, d2, d3, d4, h0, h1, h2, h3, h4, hboundary,
    hc1, hc2, hc3, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd1, hd2⟩

#print axioms canonical_fourth_predecessor_boundary
#print axioms positive_fourth_predecessor_clock

end P196.ResidualFiveFourthPastBoundary
