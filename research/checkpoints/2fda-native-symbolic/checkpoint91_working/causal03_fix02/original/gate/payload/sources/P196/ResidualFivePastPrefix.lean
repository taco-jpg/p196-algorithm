import P196.ResidualFiveSecondPredecessorBoundary

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-!
A correlated inverse boundary for the complete residual-five fiber.

The earlier two-predecessor boundary retains coefficients 5 and 14.
The actual next residual pair eliminates 5 for every positive parameter;
the zero-parameter center parity eliminates it there as well. Every
three-step positive history therefore has the same first three pair
coefficients and the same actual width changes. No digit realization,
source width, independent carry, or first-hit assumption is added.

This is a necessary all-parameter restriction, not a residual-five
exclusion or an entry theorem for the orbit of 196. It is outside the
frozen causal-leaves verification cut.
-/

namespace P196.ResidualFivePastPrefix

open Agent101 DecimalDigits FoldedDecimal Lychrel196
open Agent105WidthSupport9df76b
open P196.ResidualFiveSecondPredecessorBoundary

private theorem canonical_fiber_profile
    (r n W : Nat) (d : Nat → Nat)
    (hc : Canonical n d W)
    (h : n ∈ Agent103.ResidualFiveFibers.fiber r) :
    W = 2 * r + 4 ∧
      ∀ i, i < W →
        columnSum d W i = Agent103.ResidualFive.fiveSourceDigit r i := by
  obtain ⟨ds, hds, hprofile, hvalue⟩ :=
    (mem_numericFiber_digits (Agent103.ResidualFiveFibers.half r) none n).mp h
  have hlen : ds.length = 2 * r + 4 := by
    have hh := congrArg List.length hprofile
    simpa only [length_digitPairSums,
      Agent103.ResidualFiveFibers.profile_length] using hh
  have hcan : Canonical n (digitFn ds) (2 * r + 4) := by
    simpa only [hvalue, hlen] using (canonicalDigits_iff ds).mp hds
  have hW := canonical_width_unique hc hcan
  subst W
  have heq := canonical_digits_unique hc hcan
  refine ⟨rfl, ?_⟩
  intro i hi
  have hp := congrArg (fun xs : List Nat => digitFn xs i) hprofile
  change digitFn (digitPairSums ds) i =
    digitFn (coefficientWord (Agent103.ResidualFiveFibers.half r) none) i at hp
  rw [digitFn_digitPairSums ds i (by omega)] at hp
  calc
    columnSum d (2 * r + 4) i =
        columnSum (digitFn ds) (2 * r + 4) i := by
      simp only [columnSum, reflected]
      rw [heq i hi, heq (2 * r + 4 - 1 - i) (by omega)]
    _ = digitFn (coefficientWord (Agent103.ResidualFiveFibers.half r) none) i := by
      simpa only [hlen] using hp
    _ = Agent103.ResidualFive.fiveSourceDigit r i :=
      Agent103.ResidualFiveFibers.profile_digit r i hi

private theorem quotient_zero_bound (a b : Nat)
    (h : (a + b) / 10 = 0) : a ≤ 9 := by
  omega

private theorem small_quotient (a : Nat) (ha : a ≤ 9) :
    a / 10 = 0 := by
  omega

private theorem six_plus_bit_quotient (b : Nat) (hb : b ≤ 1) :
    (6 + b) / 10 = 0 := by
  omega

private theorem half_ten (a b : Nat) (hb : b ≤ 1)
    (he : 10 = 2 * a + b) : a = 5 ∧ b = 0 := by
  omega

private theorem half_fourteen (a b : Nat) (hb : b ≤ 1)
    (he : 14 = 2 * a + b) : a = 7 ∧ b = 0 := by
  omega

private theorem half_nine (a b : Nat) (hb : b ≤ 1)
    (he : 9 = 2 * a + b) : a = 4 ∧ b = 1 := by
  omega

private theorem next_second_six (a b c : Nat)
    (h : (a = 5 ∧ b = 0 ∧ c = 0) ∨
      (a = 14 ∧ b = 1 ∧ c = 1))
    (x : Nat) (he : x + 10 * (b + 1) = a + 10 + 1 + c) :
    x = 6 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

private theorem five_cannot_emit_four (a b : Nat) (hb : b ≤ 1) :
    (a % 10) + (5 + b) % 10 ≠ 4 := by
  have hb0 : b = 0 ∨ b = 1 := by omega
  rcases hb0 with rfl | rfl <;> omega

private theorem fourteen_emits_four (a b : Nat)
    (ha : a ≤ 18) (hb : b ≤ 1)
    (he : 4 = (a + 1) % 10 + (14 + b) % 10) :
    a = 9 ∧ b = 0 := by
  have hb0 : b = 0 ∨ b = 1 := by omega
  rcases hb0 with rfl | rfl <;> omega

private theorem zero_nine_carry (b : Nat) (hb : b ≤ 1)
    (he : (9 + b) / 10 = 0) : b = 0 := by
  omega

private theorem overflow_outer_ten (a b : Nat)
    (ha : a ≤ 18) (_hb : b ≤ 1)
    (he : 10 + 10 * b = a + 1) : a = 9 ∧ b = 0 := by
  omega

private theorem overflow_fourteen_impossible (a c : Nat)
    (ha : a ≤ 18) (he : 14 + 10 * (c + 1) = a + 9 + 1)
    (hc : c = a / 10) : False := by
  omega

/-- The actual no-overflow image with outer pairs 2,12,9 forces the
predecessor's third pair 4 and its correlated reverse carry 1. -/
private theorem one_six_next_four
    (q : Nat → Nat) (L : Nat) (hL : 3 < L)
    (ha : Admissible L q) (hq0 : q 0 = 1) (hq1 : q 1 = 6)
    (hn1 : nextColumns q L 1 = 12)
    (hn2 : nextColumns q L 2 = 9) :
    q 2 = 4 ∧ carry q (L - 3) = 1 := by
  have hb := carry_bounded q L ha.2.2.1
  have hz := NormalizationBridge.outer_small_no_overflow q L ha (by omega)
  have hc1 : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    rw [hq0]
  have hc2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hc1]
  have hb1 : carry q (L - 1) = (q 1 + carry q (L - 2)) / 10 := by
    simpa only [Nat.sub_sub] using
      (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have ht1 : carry q (L - 1) = 0 := by
    rw [hq1] at hb1
    exact hb1.trans (six_plus_bit_quotient _ (hb (L - 2) (by omega)))
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hz
  have ht2 : carry q (L - 2) = 0 := by
    rw [hn1, hc2, ht1, hq1, hc1] at he1
    simp only [Nat.sub_sub] at he1
    change 12 = 12 + carry q (L - 2) at he1
    omega
  have hb2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have hsmall : q 2 ≤ 9 := by
    have hh : (q 2 + carry q (L - 3)) / 10 = 0 := by
      simpa only [show L - 1 - 2 = L - 3 by omega, ht2] using hb2.symm
    exact quotient_zero_bound _ _ hh
  have hc3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hc2, Nat.add_zero]
    exact small_quotient _ hsmall
  have he2 := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hz
  have he : 9 = 2 * q 2 + carry q (L - 3) := by
    simpa only [hn2, hc3, ht2, hq1, hc2,
      show L - 1 - 2 = L - 3 by omega,
      Nat.zero_add, Nat.add_zero, Nat.mul_zero] using he2
  exact half_nine _ _ (hb (L - 3) (by omega)) he

private theorem overflow_next_one_six
    (q : Nat → Nat) (L : Nat) (hL : 2 < L)
    (ha : Admissible L q)
    (hc : carry q L = 1) (hq0 : q 0 = 10) (hc1 : carry q 1 = 1)
    (hchoice :
      (q 1 = 5 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
      (q 1 = 14 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1)) :
    nextColumns q L 0 = 1 ∧ nextColumns q L 1 = 6 := by
  have h0 := next_column_overflow_outer q L (by omega) hc
  have h1 := next_column_overflow_interior q L 1 (by omega) (by omega)
    ha.2.2.2.1 hc
  have hn0 : nextColumns q L 0 = 1 := by
    rw [hc1, hq0] at h0
    omega
  have hn1 : nextColumns q L 1 = 6 := by
    have he : nextColumns q L 1 + 10 * (carry q 2 + 1) =
        q 1 + 10 + 1 + carry q (L - 1) := by
      simpa only [show L - 1 + 1 = L by omega, hc, hq0, hc1] using h1
    exact next_second_six _ _ _ hchoice _ he
  exact ⟨hn0, hn1⟩

private theorem second_next_third
    (r p L : Nat) (d : Nat → Nat) (hr : 0 < r)
    (hp : Canonical p d L)
    (h : step (step p) ∈ Agent103.ResidualFiveFibers.fiber r)
    (hL : L = 2 * r + 3)
    (hc : carry (columnSum d L) L = 1)
    (hq0 : columnSum d L 0 = 10)
    (hc1 : carry (columnSum d L) 1 = 1)
    (hchoice :
      (columnSum d L 1 = 5 ∧ carry (columnSum d L) 2 = 0 ∧
        carry (columnSum d L) (L - 1) = 0) ∨
      (columnSum d L 1 = 14 ∧ carry (columnSum d L) 2 = 1 ∧
        carry (columnSum d L) (L - 1) = 1)) :
    nextColumns (columnSum d L) L 2 = 4 := by
  let q := columnSum d L
  let e := extended q L
  let a := columnSum e (L + 1)
  have hq := NormalizationBridge.canonical_admissible p d L hp
  have he : Canonical (step p) e (L + 1) :=
    canonical_next_overflow p d L hp hc
  have ha := NormalizationBridge.canonical_admissible (step p) e (L + 1) he
  have hc' : carry q L = 1 := hc
  have hnext : ∀ i, nextColumns q L i = a i := by
    intro i
    simp only [nextColumns, hc', Nat.one_ne_zero, if_false, a, e]
  obtain ⟨ha0, ha1⟩ := overflow_next_one_six q L (by omega) hq
    hc hq0 hc1 hchoice
  rw [hnext 0] at ha0
  rw [hnext 1] at ha1
  have haz := NormalizationBridge.outer_small_no_overflow a (L + 1) ha (by omega)
  have he2 : Canonical (step (step p)) (output a) (L + 1) :=
    canonical_next_no_overflow (step p) e (L + 1) he haz
  obtain ⟨_, hprofile⟩ := canonical_fiber_profile r (step (step p))
    (L + 1) (output a) he2 h
  have hn1 : nextColumns a (L + 1) 1 = 12 := by
    have hh := hprofile 1 (by omega)
    simpa only [nextColumns, haz, if_true,
      Agent103.ResidualFive.fiveSourceDigit_one] using hh
  have hn2 : nextColumns a (L + 1) 2 = 9 := by
    have hh := hprofile 2 (by omega)
    rw [Agent103.ResidualFive.fiveSourceDigit_mid r 2 (by omega) (by omega)] at hh
    simpa only [nextColumns, haz, if_true] using hh
  have hf := one_six_next_four a (L + 1) (by omega) ha ha0 ha1 hn1 hn2
  exact (hnext 2).trans hf.1

/-- The previously retained coefficient-5 alternative is impossible for
the complete fiber. At r=0 it is the odd center; at r>0 it conflicts with
the same actual next third pair. Both source-width cases are inherited
from the original all-width boundary. -/
theorem canonical_second_predecessor_fourteen
    (r p L : Nat) (d : Nat → Nat)
    (hp : Canonical p d L)
    (h : step (step p) ∈ Agent103.ResidualFiveFibers.fiber r) :
    L = 2 * r + 3 ∧
      carry (columnSum d L) L = 1 ∧
      columnSum d L 0 = 10 ∧ carry (columnSum d L) 1 = 1 ∧
      columnSum d L 1 = 14 ∧ carry (columnSum d L) 2 = 1 ∧
      carry (columnSum d L) (L - 1) = 1 ∧
      (0 < r → columnSum d L 2 = 9 ∧
        carry (columnSum d L) 3 = 1 ∧
        carry (columnSum d L) (L - 2) = 0 ∧
        carry (columnSum d L) (L - 3) = 0) := by
  obtain ⟨hL, hc, hq0, hc1, hchoice⟩ :=
    canonical_second_predecessor_boundary r p L d hp h
  let q := columnSum d L
  change carry q L = 1 at hc
  change q 0 = 10 at hq0
  change carry q 1 = 1 at hc1
  change (q 1 = 5 ∧ carry q 2 = 0 ∧ carry q (L - 1) = 0) ∨
    (q 1 = 14 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1) at hchoice
  have ha := NormalizationBridge.canonical_admissible p d L hp
  have hb := carry_bounded q L ha.2.2.1
  have hfour : 0 < r → nextColumns q L 2 = 4 := by
    intro hr
    exact second_next_third r p L d hr hp h hL hc hq0 hc1 hchoice
  have hhigh : q 1 = 14 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1 := by
    rcases hchoice with ⟨h5, hlo, hhi⟩ | h14
    · by_cases hr : r = 0
      · have hcenter := ha.2.2.2.2 1 (by omega) (by omega)
        change q 1 % 2 = 0 at hcenter
        rw [h5] at hcenter
        omega
      · have hrpos : 0 < r := by omega
        have hnext := hfour hrpos
        have hs : q (L - 2) = q 1 := by
          simpa only [Nat.sub_sub] using (ha.2.2.2.1 1 (by omega)).symm
        have he := folded_emission_overflow q L 2 (by omega) hc
        have he' : 4 = q 2 % 10 + (5 + carry q (L - 2)) % 10 := by
          simpa only [hnext, hlo, extended, show L - 2 < L by omega,
            if_true, output, hs, h5, Nat.add_zero] using he
        exact False.elim ((five_cannot_emit_four (q 2) (carry q (L - 2))
          (hb (L - 2) (by omega))) he'.symm)
    · exact h14
  refine ⟨hL, hc, hq0, hc1, hhigh.1, hhigh.2.1, hhigh.2.2, ?_⟩
  intro hr
  have hs : q (L - 2) = q 1 := by
    simpa only [Nat.sub_sub] using (ha.2.2.2.1 1 (by omega)).symm
  have he := folded_emission_overflow q L 2 (by omega) hc
  have he' : 4 = (q 2 + 1) % 10 + (14 + carry q (L - 2)) % 10 := by
    simpa only [hfour hr, hhigh.2.1, extended, show L - 2 < L by omega,
      if_true, output, hs, hhigh.1] using he
  obtain ⟨hq2, ht2⟩ := fourteen_emits_four (q 2) (carry q (L - 2))
    (ha.2.2.1 2 (by omega)) (hb (L - 2) (by omega)) he'
  have hc3 : carry q 3 = 1 := by
    change (q 2 + carry q 2) / 10 = 1
    rw [hq2, hhigh.2.1]
  have hback := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have hback' : (9 + carry q (L - 3)) / 10 = 0 := by
    simpa only [hq2, ht2, show L - 1 - 2 = L - 3 by omega] using hback.symm
  exact ⟨hq2, hc3, ht2,
    zero_nine_carry _ (hb (L - 3) (by omega)) hback'⟩

private theorem no_overflow_ten_fourteen
    (q : Nat → Nat) (L : Nat) (hL : 1 < L)
    (ha : Admissible L q) (hc : carry q L = 0)
    (hn0 : nextColumns q L 0 = 10)
    (hn1 : nextColumns q L 1 = 14) :
    q 0 = 5 ∧ q 1 = 7 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧
      carry q (L - 1) = 0 ∧ carry q (L - 2) = 0 := by
  have hb := carry_bounded q L ha.2.2.1
  have hback0 := (folded_carry_transition q L 0 (by omega) ha.2.2.2.1).2
  have hsmall0 : q 0 ≤ 9 := by
    have hh : (q 0 + carry q (L - 1)) / 10 = 0 := by
      simpa only [Nat.sub_zero, hc] using hback0.symm
    exact quotient_zero_bound _ _ hh
  have hc1 : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    rw [Nat.add_zero]
    exact small_quotient _ hsmall0
  have he0 := next_column_no_overflow q L 0 (by omega) ha.2.2.2.1 hc
  have he0' : 10 = 2 * q 0 + carry q (L - 1) := by
    change nextColumns q L 0 + 10 * (carry q 1 + carry q L) =
      2 * q 0 + carry q 0 + carry q (L - 1) at he0
    simpa only [hn0, hc1, hc, show carry q 0 = 0 by rfl,
      Nat.zero_add, Nat.add_zero, Nat.mul_zero] using he0
  obtain ⟨hq0, ht1⟩ := half_ten _ _ (hb (L - 1) (by omega)) he0'
  have hback1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
  have hsmall1 : q 1 ≤ 9 := by
    have hh : (q 1 + carry q (L - 2)) / 10 = 0 := by
      simpa only [Nat.sub_sub, ht1] using hback1.symm
    exact quotient_zero_bound _ _ hh
  have hc2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hc1, Nat.add_zero]
    exact small_quotient _ hsmall1
  have he1 := next_column_no_overflow q L 1 (by omega) ha.2.2.2.1 hc
  have he1' : 14 = 2 * q 1 + carry q (L - 2) := by
    simpa only [hn1, hc2, ht1, hc1, Nat.sub_sub,
      Nat.zero_add, Nat.add_zero, Nat.mul_zero] using he1
  obtain ⟨hq1, ht2⟩ := half_fourteen _ _ (hb (L - 2) (by omega)) he1'
  exact ⟨hq0, hq1, hc1, hc2, ht1, ht2⟩

private theorem no_overflow_third_nine
    (q : Nat → Nat) (L : Nat) (hL : 2 < L)
    (ha : Admissible L q) (hc : carry q L = 0)
    (hc2 : carry q 2 = 0) (ht2 : carry q (L - 2) = 0)
    (hn2 : nextColumns q L 2 = 9) :
    q 2 = 4 ∧ carry q 3 = 0 ∧ carry q (L - 3) = 1 := by
  have hb := carry_bounded q L ha.2.2.1
  have hback := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
  have hsmall : q 2 ≤ 9 := by
    have hh : (q 2 + carry q (L - 3)) / 10 = 0 := by
      simpa only [show L - 1 - 2 = L - 3 by omega, ht2] using hback.symm
    exact quotient_zero_bound _ _ hh
  have hc3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hc2, Nat.add_zero]
    exact small_quotient _ hsmall
  have he := next_column_no_overflow q L 2 (by omega) ha.2.2.2.1 hc
  have he' : 9 = 2 * q 2 + carry q (L - 3) := by
    simpa only [hn2, hc3, ht2, hc2,
      show L - 1 - 2 = L - 3 by omega,
      Nat.zero_add, Nat.add_zero, Nat.mul_zero] using he
  obtain ⟨hq2, ht3⟩ := half_nine _ _ (hb (L - 3) (by omega)) he'
  exact ⟨hq2, hc3, ht3⟩

private theorem overflow_ten_fourteen_false
    (q : Nat → Nat) (L : Nat) (hL : 1 < L)
    (ha : Admissible L q) (hc : carry q L = 1)
    (hn0 : nextColumns q L 0 = 10)
    (hn1 : nextColumns q L 1 = 14) : False := by
  have hb := carry_bounded q L ha.2.2.1
  have he0 := next_column_overflow_outer q L (by omega) hc
  rw [hn0] at he0
  obtain ⟨hq0, hc1⟩ := overflow_outer_ten (q 0) (carry q 1)
    (ha.2.2.1 0 (by omega)) (hb 1 (by omega)) he0
  have hback0 := (folded_carry_transition q L 0 (by omega) ha.2.2.2.1).2
  have ht1 : carry q (L - 1) = 1 := by
    have hh : (9 + carry q (L - 1)) / 10 = 1 := by
      simpa only [Nat.sub_zero, hq0, hc] using hback0.symm
    have hbit := hb (L - 1) (by omega)
    omega
  have he1 := next_column_overflow_interior q L 1 (by omega) (by omega)
    ha.2.2.2.1 hc
  have he1' : 14 + 10 * (carry q 2 + 1) = q 1 + 9 + 1 := by
    simpa only [hn1, show L - 1 + 1 = L by omega, hc, hq0,
      hc1, ht1, Nat.add_zero] using he1
  have hc2 : carry q 2 = q 1 / 10 := by
    change (q 1 + carry q 1) / 10 = q 1 / 10
    rw [hc1, Nat.add_zero]
  exact overflow_fourteen_impossible _ _ (ha.2.2.1 1 (by omega)) he1' hc2

/-- Three genuine ordinary predecessor edges into the residual-five fiber
force the no-overflow/overflow/no-overflow clock 0,1,0. In particular the
third predecessor has width 2*r+3 and the correlated prefix 5,7,4.
The exceptional r=0 center and r=1 carry collision are included. -/
theorem canonical_third_predecessor_boundary
    (r p L : Nat) (d : Nat → Nat)
    (hp : Canonical p d L)
    (h : step (step (step p)) ∈ Agent103.ResidualFiveFibers.fiber r) :
    2 ≤ r ∧ L = 2 * r + 3 ∧
      carry (columnSum d L) L = 0 ∧
      columnSum d L 0 = 5 ∧ columnSum d L 1 = 7 ∧ columnSum d L 2 = 4 ∧
      carry (columnSum d L) 1 = 0 ∧ carry (columnSum d L) 2 = 0 ∧
      carry (columnSum d L) 3 = 0 ∧
      carry (columnSum d L) (L - 1) = 0 ∧
      carry (columnSum d L) (L - 2) = 0 ∧
      carry (columnSum d L) (L - 3) = 1 := by
  let q := columnSum d L
  have ha := NormalizationBridge.canonical_admissible p d L hp
  rcases actual_overflow_cases d L hp.2.1 with hc | hc
  · change carry q L = 0 at hc
    let e := output q
    have he : Canonical (step p) e L := canonical_next_no_overflow p d L hp hc
    obtain ⟨hL, _hterminal, hn0, _hlow1, hn1, _hlow2, _hhigh1, hn2⟩ :=
      canonical_second_predecessor_fourteen r (step p) L e he h
    have hn0' : nextColumns q L 0 = 10 := by
      simpa only [nextColumns, hc, if_true, e] using hn0
    have hn1' : nextColumns q L 1 = 14 := by
      simpa only [nextColumns, hc, if_true, e] using hn1
    obtain ⟨hq0, hq1, hc1, hc2, ht1, ht2⟩ :=
      no_overflow_ten_fourteen q L (by omega) ha hc hn0' hn1'
    have hr : 0 < r := by
      by_cases hz : r = 0
      · have hcenter := ha.2.2.2.2 1 (by omega) (by omega)
        change q 1 % 2 = 0 at hcenter
        rw [hq1] at hcenter
        omega
      · omega
    have hn2' : nextColumns q L 2 = 9 := by
      simpa only [nextColumns, hc, if_true, e] using (hn2 hr).1
    obtain ⟨hq2, hc3, ht3⟩ :=
      no_overflow_third_nine q L (by omega) ha hc hc2 ht2 hn2'
    have hr2 : 2 ≤ r := by
      by_cases hh : 2 ≤ r
      · exact hh
      · have hL5 : L = 5 := by omega
        have hbad : carry q 2 = 1 := by simpa only [hL5] using ht3
        omega
    exact ⟨hr2, hL, hc, hq0, hq1, hq2, hc1, hc2, hc3, ht1, ht2, ht3⟩
  · change carry q L = 1 at hc
    let e := extended q L
    have he : Canonical (step p) e (L + 1) :=
      canonical_next_overflow p d L hp hc
    obtain ⟨hL, _hterminal, hn0, _hlow1, hn1, _hlow2, _hhigh1, _hn2⟩ :=
      canonical_second_predecessor_fourteen r (step p) (L + 1) e he h
    have hn0' : nextColumns q L 0 = 10 := by
      simpa only [nextColumns, hc, Nat.one_ne_zero, if_false, e] using hn0
    have hn1' : nextColumns q L 1 = 14 := by
      simpa only [nextColumns, hc, Nat.one_ne_zero, if_false, e] using hn1
    exact False.elim (overflow_ten_fourteen_false q L (by omega) ha hc hn0' hn1')


/-- Every ordinary positive source three steps before the fiber supplies
four actual canonical states. The entire 0,1,0 overflow clock is forced,
with both odd-to-even width change and correlated prefix tuples retained. -/
theorem positive_third_predecessor_clock (r p : Nat) (hp : 0 < p)
    (h : step (step (step p)) ∈ Agent103.ResidualFiveFibers.fiber r) :
    2 ≤ r ∧ ∃ d0 d1 d2 d3 : Nat → Nat,
      Canonical p d0 (2 * r + 3) ∧
      Canonical (step p) d1 (2 * r + 3) ∧
      Canonical (step (step p)) d2 (2 * r + 4) ∧
      Canonical (step (step (step p))) d3 (2 * r + 4) ∧
      carry (columnSum d0 (2 * r + 3)) (2 * r + 3) = 0 ∧
      carry (columnSum d1 (2 * r + 3)) (2 * r + 3) = 1 ∧
      carry (columnSum d2 (2 * r + 4)) (2 * r + 4) = 0 ∧
      columnSum d0 (2 * r + 3) 0 = 5 ∧
      columnSum d0 (2 * r + 3) 1 = 7 ∧
      columnSum d0 (2 * r + 3) 2 = 4 ∧
      columnSum d1 (2 * r + 3) 0 = 10 ∧
      columnSum d1 (2 * r + 3) 1 = 14 ∧
      columnSum d1 (2 * r + 3) 2 = 9 ∧
      columnSum d2 (2 * r + 4) 0 = 1 ∧
      columnSum d2 (2 * r + 4) 1 = 6 ∧
      columnSum d2 (2 * r + 4) 2 = 4 := by
  obtain ⟨d0, L, h0⟩ := canonical_exists p hp
  obtain ⟨hr, hL, hc0, ha0, ha1, ha2, _hlo1, _hlo2, _hlo3,
      _hhi1, _hhi2, _hhi3⟩ :=
    canonical_third_predecessor_boundary r p L d0 h0 h
  subst L
  let L := 2 * r + 3
  let q0 := columnSum d0 L
  let d1 := output q0
  have h1 : Canonical (step p) d1 L :=
    canonical_next_no_overflow p d0 L h0 hc0
  obtain ⟨_hW, hc1, hb0, hbLow, hb1, hbLow2, hbHigh, hb2⟩ :=
    canonical_second_predecessor_fourteen r (step p) L d1 h1 h
  let q1 := columnSum d1 L
  let d2 := extended q1 L
  have h2 : Canonical (step (step p)) d2 (L + 1) :=
    canonical_next_overflow (step p) d1 L h1 hc1
  have hq1 := NormalizationBridge.canonical_admissible (step p) d1 L h1
  have hchoice :
      (q1 1 = 5 ∧ carry q1 2 = 0 ∧ carry q1 (L - 1) = 0) ∨
      (q1 1 = 14 ∧ carry q1 2 = 1 ∧ carry q1 (L - 1) = 1) :=
    Or.inr ⟨hb1, hbLow2, hbHigh⟩
  obtain ⟨hd20, hd21⟩ := overflow_next_one_six q1 L (by dsimp [L]; omega)
    hq1 hc1 hb0 hbLow hchoice
  have hnext : ∀ i, nextColumns q1 L i = columnSum d2 (L + 1) i := by
    intro i
    have hc1' : carry q1 L = 1 := hc1
    simp only [nextColumns, hc1', Nat.one_ne_zero, if_false, d2]
  rw [hnext 0] at hd20
  rw [hnext 1] at hd21
  have hd22 : columnSum d2 (L + 1) 2 = 4 := by
    have hh := second_next_third r (step p) L d1 (by omega) h1 h rfl
      hc1 hb0 hbLow hchoice
    rw [hnext 2] at hh
    exact hh
  have had2 := NormalizationBridge.canonical_admissible
    (step (step p)) d2 (L + 1) h2
  have hc2 : carry (columnSum d2 (L + 1)) (L + 1) = 0 :=
    NormalizationBridge.outer_small_no_overflow _ _ had2 (by omega)
  let d3 := output (columnSum d2 (L + 1))
  have h3 : Canonical (step (step (step p))) d3 (L + 1) :=
    canonical_next_no_overflow (step (step p)) d2 (L + 1) h2 hc2
  have hL1 : L + 1 = 2 * r + 4 := by dsimp [L] <;> omega
  refine ⟨hr, d0, d1, d2, d3, h0, h1, ?_, ?_, hc0, hc1, ?_,
    ha0, ha1, ha2, hb0, hb1, (hb2 (by omega)).1, ?_, ?_, ?_⟩
  · simpa only [hL1] using h2
  · simpa only [hL1] using h3
  · simpa only [hL1] using hc2
  · simpa only [hL1] using hd20
  · simpa only [hL1] using hd21
  · simpa only [hL1] using hd22

#print axioms canonical_second_predecessor_fourteen
#print axioms canonical_third_predecessor_boundary
#print axioms positive_third_predecessor_clock

end P196.ResidualFivePastPrefix
