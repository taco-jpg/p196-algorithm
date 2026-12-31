import P196.Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

/-!
SOURCE_ONLY_UNCOMPILED. Exact further ancestry of the surviving12/1/17 row.
Both physical width modes are checked at each of two fixed incoming edges.
The resulting6/0/18 and3/0/9 words are present in the ORIGINAL FwdW3 object.
No mode exclusion for the earlier head13 problem follows from membership.
The whole prior3/4/9 ancestry and every original carry correlation are retained.
-/
namespace Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

set_option autoImplicit false
set_option Elab.async false

def SixZeroEighteenPorts (q : Nat → Nat) (K H : Nat) : Prop :=
  H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 6 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 1 ∧
  q 2 = 18 ∧ carry q 3 = 1 ∧ carry q (K - 3) = 1

def ThreeZeroNinePorts (q : Nat → Nat) (K H : Nat) : Prop :=
  H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 3 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 0 ∧
  q 1 = 0 ∧ carry q 2 = 0 ∧ carry q (K - 2) = 0 ∧
  q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (K - 3) = 0

def TwelveOneSeventeenDigits (d : Nat → Nat) (H : Nat) : Prop :=
  d 0 = 6 ∧ d 1 = 0 ∧ d 2 = 8 ∧
  d (H - 1) = 6 ∧ d (H - 2) = 1 ∧ d (H - 3) = 9

def SixZeroEighteenDigits (d : Nat → Nat) (H : Nat) : Prop :=
  d 0 = 3 ∧ d 1 = 0 ∧ d 2 = 9 ∧
  d (H - 1) = 3 ∧ d (H - 2) = 0 ∧ d (H - 3) = 9

def Actual12117Ancestry (tau H : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 tau) d H ∧
  wordPrefix (columnSum d H) 3 = [12,1,17] ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    SixZeroEighteenPorts (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    TwelveOneSeventeenDigits d H ∧
    ∃ v J, Canonical (orbit 196 (tau - 2)) v J ∧
      step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) ∧
      SameIncomingDigits v w J K ∧
      ThreeZeroNinePorts (columnSum v J) J K ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v J) 3) ∧
      SixZeroEighteenDigits w K

def Actual349FurtherAncestry (tau H : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 tau) d H ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    Surviving349 (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    Output349Digits d H ∧ Actual12117Ancestry (tau - 1) K w

private theorem ng_even (n x l b : Nat)
    (hb : b ≤ 1)
    (hlo : l = x / 10) (hhi : 0 = (x + b) / 10)
    (heq : 2 * n + 10 * l = 2 * x + b) :
    x = n ∧ l = 0 ∧ b = 0 := by
  omega

private theorem ng_one (x l b : Nat)
    (hb : b ≤ 1)
    (hlo : l = x / 10) (hhi : 0 = (x + b) / 10)
    (heq : 1 + 10 * l = 2 * x + b) :
    x = 0 ∧ l = 0 ∧ b = 1 := by
  omega

private theorem ng_seventeen_after_one (x l b : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (hlo : l = x / 10) (hhi : 1 = (x + b) / 10)
    (heq : 17 + 10 * (l + 1) = 2 * x + b) :
    x = 18 ∧ l = 1 ∧ b = 1 := by
  omega

private theorem growing_twelve_impossible (x l : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1)
    (hlo : l = x / 10) (heq : 12 + 10 * l = x + 1) : False := by
  omega

private theorem growing_six_outer (x l b : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (hlo : l = x / 10) (hhi : 1 = (x + b) / 10)
    (heq : 6 + 10 * l = x + 1) :
    x = 15 ∧ l = 1 := by
  omega

private theorem growing_six_zero_impossible (x l b : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (hlo : l = (x + 1) / 10)
    (heq : 10 * (l + 1) = x + 16 + b) : False := by
  omega

/-- Complete incoming cases for12/1/17: only the nongrowing6/0/18 map survives.
All three low and reflected carry transitions are the SAME physical ones. -/
theorem incoming_12117_ports
    (a b K H : Nat) (w d : Nat → Nat)
    (hw : Canonical a w K) (hd : Canonical b d H) (hstep : step a = b)
    (hK : 3 ≤ K)
    (h0 : columnSum d H 0 = 12)
    (h1 : columnSum d H 1 = 1)
    (h2 : columnSum d H 2 = 17) :
    SameIncomingDigits w d K H ∧ SixZeroEighteenPorts (columnSum w K) K H := by
  let q := columnSum w K
  have hm := canonical_step_digits a b K H w d hw hd hstep
  have hq := columnSum_bounded w K hw.2.1
  have hs : ∀ i, i < K → q i = q (K - 1 - i) := columnSum_symmetric w K
  have c1 : carry q 1 ≤ 1 := hm.carry_bounds 1 (by omega)
  have _c2 : carry q 2 ≤ 1 := hm.carry_bounds 2 (by omega)
  have c3 : carry q 3 ≤ 1 := hm.carry_bounds 3 (by omega)
  have b1 : carry q (K - 1) ≤ 1 := hm.carry_bounds (K - 1) (by omega)
  have b2 : carry q (K - 2) ≤ 1 := hm.carry_bounds (K - 2) (by omega)
  have b3 : carry q (K - 3) ≤ 1 := hm.carry_bounds (K - 3) (by omega)
  have q0 : q 0 ≤ 18 := hq 0 (by omega)
  have _q1 : q 1 ≤ 18 := hq 1 (by omega)
  have q2 : q 2 ≤ 18 := hq 2 (by omega)
  have ct0 := folded_carry_transition q K 0 (by omega) hs
  have ct1 := folded_carry_transition q K 1 (by omega) hs
  have ct2 := folded_carry_transition q K 2 (by omega) hs
  have idx1 : K - 1 - 1 = K - 2 := by omega
  have idx2 : K - 1 - 2 = K - 3 := by omega
  have low0 : carry q 1 = q 0 / 10 := rfl
  have high0 : carry q K = (q 0 + carry q (K - 1)) / 10 := by
    simpa only [Nat.sub_zero] using ct0.2
  have low1 : carry q 2 = (q 1 + carry q 1) / 10 := ct1.1
  have high1 : carry q (K - 1) = (q 1 + carry q (K - 2)) / 10 := by
    simpa only [idx1] using ct1.2
  have low2 : carry q 3 = (q 2 + carry q 2) / 10 := ct2.1
  have high2 : carry q (K - 2) = (q 2 + carry q (K - 3)) / 10 := by
    simpa only [idx2] using ct2.2
  have digits := hm.digits
  rcases digits with ⟨hc, hH, _hdigits⟩ | ⟨hc, hH, _hdigits⟩
  · change carry q K = 0 at hc
    have e0 := next_column_no_overflow q K 0 (by omega) hs hc
    have e1 := next_column_no_overflow q K 1 (by omega) hs hc
    have e2 := next_column_no_overflow q K 2 (by omega) hs hc
    rw [hm.columns 0 (by omega), h0] at e0
    rw [hm.columns 1 (by omega), h1] at e1
    rw [hm.columns 2 (by omega), h2] at e2
    change 12 + 10 * (carry q 1 + carry q K) =
      2 * q 0 + 0 + carry q (K - 1) at e0
    rw [idx1] at e1
    rw [idx2] at e2
    change 1 + 10 * (carry q 2 + carry q (K - 1)) =
      2 * q 1 + carry q 1 + carry q (K - 2) at e1
    change 17 + 10 * (carry q 3 + carry q (K - 2)) =
      2 * q 2 + carry q 2 + carry q (K - 3) at e2
    have n0 := ng_even 6 (q 0) (carry q 1) (carry q (K - 1)) b1
      low0 (by simpa only [hc] using high0) (by omega)
    rcases n0 with ⟨n00, n01, n0b⟩
    have n1 := ng_one (q 1) (carry q 2) (carry q (K - 2)) b2
      (by simpa only [n01, Nat.add_zero] using low1)
      (by simpa only [n0b] using high1) (by omega)
    rcases n1 with ⟨n10, n11, n1b⟩
    have n2 := ng_seventeen_after_one (q 2) (carry q 3) (carry q (K - 3)) q2 c3 b3
      (by simpa only [n11, Nat.add_zero] using low2)
      (by simpa only [n1b] using high2) (by omega)
    rcases n2 with ⟨n20, n21, n2b⟩
    exact ⟨hm, hH, rfl, hc, n00, n01, n0b, n10, n11, n1b, n20, n21, n2b⟩
  · change carry q K = 1 at hc
    have e0 := next_column_overflow_outer q K (by omega) hc
    rw [hm.columns 0 (by omega), h0] at e0
    exact False.elim (growing_twelve_impossible (q 0) (carry q 1) q0 c1 low0 e0)

/-- One further bounded step:6/0/18 has only the nongrowing3/0/9 predecessor.
The second lookup below is retained as compatibility, not a cycle theorem. -/
theorem incoming_6018_ports
    (a b K H : Nat) (w d : Nat → Nat)
    (hw : Canonical a w K) (hd : Canonical b d H) (hstep : step a = b)
    (hK : 3 ≤ K)
    (h0 : columnSum d H 0 = 6)
    (h1 : columnSum d H 1 = 0)
    (h2 : columnSum d H 2 = 18) :
    SameIncomingDigits w d K H ∧ ThreeZeroNinePorts (columnSum w K) K H := by
  let q := columnSum w K
  have hm := canonical_step_digits a b K H w d hw hd hstep
  have hq := columnSum_bounded w K hw.2.1
  have hs : ∀ i, i < K → q i = q (K - 1 - i) := columnSum_symmetric w K
  have c1 : carry q 1 ≤ 1 := hm.carry_bounds 1 (by omega)
  have c2 : carry q 2 ≤ 1 := hm.carry_bounds 2 (by omega)
  have _c3 : carry q 3 ≤ 1 := hm.carry_bounds 3 (by omega)
  have b1 : carry q (K - 1) ≤ 1 := hm.carry_bounds (K - 1) (by omega)
  have b2 : carry q (K - 2) ≤ 1 := hm.carry_bounds (K - 2) (by omega)
  have b3 : carry q (K - 3) ≤ 1 := hm.carry_bounds (K - 3) (by omega)
  have q0 : q 0 ≤ 18 := hq 0 (by omega)
  have q1 : q 1 ≤ 18 := hq 1 (by omega)
  have _q2 : q 2 ≤ 18 := hq 2 (by omega)
  have ct0 := folded_carry_transition q K 0 (by omega) hs
  have ct1 := folded_carry_transition q K 1 (by omega) hs
  have ct2 := folded_carry_transition q K 2 (by omega) hs
  have idx1 : K - 1 - 1 = K - 2 := by omega
  have idx2 : K - 1 - 2 = K - 3 := by omega
  have low0 : carry q 1 = q 0 / 10 := rfl
  have high0 : carry q K = (q 0 + carry q (K - 1)) / 10 := by
    simpa only [Nat.sub_zero] using ct0.2
  have low1 : carry q 2 = (q 1 + carry q 1) / 10 := ct1.1
  have high1 : carry q (K - 1) = (q 1 + carry q (K - 2)) / 10 := by
    simpa only [idx1] using ct1.2
  have low2 : carry q 3 = (q 2 + carry q 2) / 10 := ct2.1
  have high2 : carry q (K - 2) = (q 2 + carry q (K - 3)) / 10 := by
    simpa only [idx2] using ct2.2
  have digits := hm.digits
  rcases digits with ⟨hc, hH, _hdigits⟩ | ⟨hc, hH, _hdigits⟩
  · change carry q K = 0 at hc
    have e0 := next_column_no_overflow q K 0 (by omega) hs hc
    have e1 := next_column_no_overflow q K 1 (by omega) hs hc
    have e2 := next_column_no_overflow q K 2 (by omega) hs hc
    rw [hm.columns 0 (by omega), h0] at e0
    rw [hm.columns 1 (by omega), h1] at e1
    rw [hm.columns 2 (by omega), h2] at e2
    change 6 + 10 * (carry q 1 + carry q K) =
      2 * q 0 + 0 + carry q (K - 1) at e0
    rw [idx1] at e1
    rw [idx2] at e2
    change 0 + 10 * (carry q 2 + carry q (K - 1)) =
      2 * q 1 + carry q 1 + carry q (K - 2) at e1
    change 18 + 10 * (carry q 3 + carry q (K - 2)) =
      2 * q 2 + carry q 2 + carry q (K - 3) at e2
    have n0 := ng_even 3 (q 0) (carry q 1) (carry q (K - 1)) b1
      low0 (by simpa only [hc] using high0) (by omega)
    rcases n0 with ⟨n00, n01, n0b⟩
    have n1 := ng_even 0 (q 1) (carry q 2) (carry q (K - 2)) b2
      (by simpa only [n01, Nat.add_zero] using low1)
      (by simpa only [n0b] using high1) (by omega)
    rcases n1 with ⟨n10, n11, n1b⟩
    have n2 := ng_even 9 (q 2) (carry q 3) (carry q (K - 3)) b3
      (by simpa only [n11, Nat.add_zero] using low2)
      (by simpa only [n1b] using high2) (by omega)
    rcases n2 with ⟨n20, n21, n2b⟩
    exact ⟨hm, hH, rfl, hc, n00, n01, n0b, n10, n11, n1b, n20, n21, n2b⟩
  · change carry q K = 1 at hc
    have e0 := next_column_overflow_outer q K (by omega) hc
    have e1 := next_column_overflow_interior q K 1 (by decide) (by omega) hs hc
    rw [hm.columns 0 (by omega), h0] at e0
    rw [hm.columns 1 (by omega), h1] at e1
    have upper1 : K - 1 + 1 = K := by omega
    rw [upper1] at e1
    change 0 + 10 * (carry q 2 + carry q K) =
      q 1 + q 0 + carry q 1 + carry q (K - 1) at e1
    have g0 := growing_six_outer (q 0) (carry q 1) (carry q (K - 1)) q0 c1 b1
      low0 (by simpa only [hc] using high0) e0
    rcases g0 with ⟨g00, g01⟩
    exact False.elim (growing_six_zero_impossible (q 1) (carry q 2) (carry q (K - 1))
      q1 c2 b1 (by simpa only [g01] using low1) (by omega))

/-- Both necessary words occur in the original lookup object.
This says neither actual occurrence nor closure under any further predecessor. -/
theorem retained_further_words :
    Agent124.Forward.Mem Agent124.FwdW3.fset [6,0,18] ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset [3,0,9] := by
  decide +kernel

/-- Exact output allocation forced by the retained SAME nongrowing carries. -/
theorem output_12117_digits
    (K H : Nat) (w d : Nat → Nat) (hK : 3 ≤ K)
    (hm : SameIncomingDigits w d K H)
    (hS : SixZeroEighteenPorts (columnSum w K) K H) :
    TwelveOneSeventeenDigits d H := by
  let q := columnSum w K
  rcases hS with ⟨hH, hz, hend, q0, c1, b1, q1, c2, b2, q2, _c3, b3⟩
  subst H
  have digits := hm.digits
  rcases digits with ⟨_hc, _hW, out⟩ | ⟨hc1, _hW, _out⟩
  · have d0 := out 0 (by omega)
    have d1 := out 1 (by omega)
    have d2 := out 2 (by omega)
    change (q 0 + carry q 0) % 10 = d 0 at d0
    change (q 1 + carry q 1) % 10 = d 1 at d1
    change (q 2 + carry q 2) % 10 = d 2 at d2
    rw [q0, hz] at d0
    rw [q1, c1] at d1
    rw [q2, c2] at d2
    have sym0 : q (K - 1) = q 0 := by
      have hs := columnSum_symmetric w K 0 (by omega)
      simpa only [Nat.sub_zero] using hs.symm
    have sym1 : q (K - 2) = q 1 := by
      have hs := columnSum_symmetric w K 1 (by omega)
      have idx : K - 1 - 1 = K - 2 := by omega
      simpa only [idx] using hs.symm
    have sym2 : q (K - 3) = q 2 := by
      have hs := columnSum_symmetric w K 2 (by omega)
      have idx : K - 1 - 2 = K - 3 := by omega
      simpa only [idx] using hs.symm
    have high0 := out (K - 1) (by omega)
    have high1 := out (K - 2) (by omega)
    have high2 := out (K - 3) (by omega)
    change (q (K - 1) + carry q (K - 1)) % 10 = d (K - 1) at high0
    change (q (K - 2) + carry q (K - 2)) % 10 = d (K - 2) at high1
    change (q (K - 3) + carry q (K - 3)) % 10 = d (K - 3) at high2
    rw [sym0, q0, b1] at high0
    rw [sym1, q1, b2] at high1
    rw [sym2, q2, b3] at high2
    change d 0 = 6 ∧ d 1 = 0 ∧ d 2 = 8 ∧
      d (K - 1) = 6 ∧ d (K - 2) = 1 ∧ d (K - 3) = 9
    exact ⟨d0.symm, d1.symm, d2.symm, high0.symm, high1.symm, high2.symm⟩
  · have hend' : carry q K = 0 := hend
    have hc1' : carry q K = 1 := hc1
    omega

/-- Exact output allocation forced by the retained SAME nongrowing carries. -/
theorem output_6018_digits
    (K H : Nat) (w d : Nat → Nat) (hK : 3 ≤ K)
    (hm : SameIncomingDigits w d K H)
    (hS : ThreeZeroNinePorts (columnSum w K) K H) :
    SixZeroEighteenDigits d H := by
  let q := columnSum w K
  rcases hS with ⟨hH, hz, hend, q0, c1, b1, q1, c2, b2, q2, _c3, b3⟩
  subst H
  have digits := hm.digits
  rcases digits with ⟨_hc, _hW, out⟩ | ⟨hc1, _hW, _out⟩
  · have d0 := out 0 (by omega)
    have d1 := out 1 (by omega)
    have d2 := out 2 (by omega)
    change (q 0 + carry q 0) % 10 = d 0 at d0
    change (q 1 + carry q 1) % 10 = d 1 at d1
    change (q 2 + carry q 2) % 10 = d 2 at d2
    rw [q0, hz] at d0
    rw [q1, c1] at d1
    rw [q2, c2] at d2
    have sym0 : q (K - 1) = q 0 := by
      have hs := columnSum_symmetric w K 0 (by omega)
      simpa only [Nat.sub_zero] using hs.symm
    have sym1 : q (K - 2) = q 1 := by
      have hs := columnSum_symmetric w K 1 (by omega)
      have idx : K - 1 - 1 = K - 2 := by omega
      simpa only [idx] using hs.symm
    have sym2 : q (K - 3) = q 2 := by
      have hs := columnSum_symmetric w K 2 (by omega)
      have idx : K - 1 - 2 = K - 3 := by omega
      simpa only [idx] using hs.symm
    have high0 := out (K - 1) (by omega)
    have high1 := out (K - 2) (by omega)
    have high2 := out (K - 3) (by omega)
    change (q (K - 1) + carry q (K - 1)) % 10 = d (K - 1) at high0
    change (q (K - 2) + carry q (K - 2)) % 10 = d (K - 2) at high1
    change (q (K - 3) + carry q (K - 3)) % 10 = d (K - 3) at high2
    rw [sym0, q0, b1] at high0
    rw [sym1, q1, b2] at high1
    rw [sym2, q2, b3] at high2
    change d 0 = 3 ∧ d 1 = 0 ∧ d 2 = 9 ∧
      d (K - 1) = 3 ∧ d (K - 2) = 0 ∧ d (K - 3) = 9
    exact ⟨d0.symm, d1.symm, d2.symm, high0.symm, high1.symm, high2.symm⟩
  · have hend' : carry q K = 0 := hend
    have hc1' : carry q K = 1 := hc1
    omega

/-- Literal private actual-prefix transport from the frozen d00f source. -/
private theorem actual_prefix_mem (t H : Nat) (d : Nat → Nat)
    (ht : 100 ≤ t) (hcan : Canonical (orbit 196 t) d H) :
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum d H) 3) := by
  have htime : 100 + (t - 100) = t := by omega
  have horbit := LychrelCertificates.orbit_add 196 100 (t - 100)
  rw [htime, Agent124.Forward.orbit196_100] at horbit
  obtain ⟨e, he, hrep⟩ := OverflowCarryNormalization.iterPairs_representation
    Agent124.Forward.N100 Agent124.Forward.d100 Agent124.Forward.q100
    47 (t - 100) Agent124.Forward.canonical100 (fun _ _ => rfl)
  have hd' : Canonical (orbit Agent124.Forward.N100 (t - 100)) d H := by
    rw [← horbit]
    exact hcan
  obtain ⟨hwidth, hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique he hd'
  have h47 := Agent124.Forward.iterPairs_width_ge
    Agent124.Forward.q100 47 (t - 100)
  have hH3 : 3 ≤ H := by omega
  have hcols (i : Nat) (hi : i < H) :
      columnSum d H i =
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 i := by
    have hi' : i <
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).1 := by
      rw [hwidth]
      exact hi
    have hj' :
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).1 - 1 - i <
        (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).1 := by
      omega
    have h := hrep i hi'
    unfold columnSum reflected at h
    rw [hdigits i hi', hdigits _ hj', hwidth] at h
    exact h
  have ha : Admissible 47 Agent124.Forward.q100 :=
    NormalizationBridge.canonical_admissible
      Agent124.Forward.N100 Agent124.Forward.d100 47 Agent124.Forward.canonical100
  have hm := Agent124.Forward.invariant
    (by decide : 0 < 3) (by decide : 3 ≤ 32) Agent124.FwdW3.closed
    Agent124.Forward.q100 47 ha (by decide) Agent124.FwdW3.init (t - 100)
  change Agent124.Forward.Mem Agent124.FwdW3.fset
    [(OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 0,
     (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 1,
     (OverflowCarryNormalization.iterPairs Agent124.Forward.q100 47 (t - 100)).2 2] at hm
  rw [← hcols 0 (by omega), ← hcols 1 (by omega), ← hcols 2 (by omega)] at hm
  exact hm


private theorem actual_room (tau H : Nat) (d : Nat → Nat)
    (ht : 100 ≤ tau) (hcan : Canonical (orbit 196 tau) d H) : 3 ≤ H := by
  obtain ⟨e, K, he, hlower, _hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds tau
  have sameWidth : K = H :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique he hcan).1
  omega

/-- Two exact earlier rows at derived clocks, with original FwdW3 membership.
No membership or new age is a caller premise. The finite words survive. -/
theorem actual_12117_ancestry
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17]) :
    Actual12117Ancestry tau H d := by
  obtain ⟨w, K, hw, _hwidth, _hcolumns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns tau H d (by omega) hcan
  have hK : 3 ≤ K := actual_room (tau - 1) K w (by omega) hw
  have htime : tau - 1 + 1 = tau := by omega
  have hstep : step (orbit 196 (tau - 1)) = orbit 196 tau := by
    change orbit 196 (tau - 1 + 1) = orbit 196 tau
    rw [htime]
  have hvalues : columnSum d H 0 = 12 ∧
      columnSum d H 1 = 1 ∧ columnSum d H 2 = 17 := by
    change [columnSum d H 0, columnSum d H 1, columnSum d H 2] = [12,1,17] at hprefix
    simpa using hprefix
  have maps := incoming_12117_ports (orbit 196 (tau - 1)) (orbit 196 tau)
    K H w d hw hcan hstep hK hvalues.1 hvalues.2.1 hvalues.2.2
  have membership := actual_prefix_mem (tau - 1) K w (by omega) hw
  have outputDigits := output_12117_digits K H w d hK maps.1 maps.2
  obtain ⟨v, J, hv0, _hwidth2, _hcolumns2⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns (tau - 1) K w (by omega) hw
  have priorIndex : tau - 1 - 1 = tau - 2 := by omega
  have hv : Canonical (orbit 196 (tau - 2)) v J := by
    simpa only [priorIndex] using hv0
  have hJ : 3 ≤ J := actual_room (tau - 2) J v (by omega) hv
  have earlierTime : tau - 2 + 1 = tau - 1 := by omega
  have earlierStep : step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) := by
    change orbit 196 (tau - 2 + 1) = orbit 196 (tau - 1)
    rw [earlierTime]
  have ports := maps.2
  rcases ports with ⟨_sameWidth, _zero, _end, w0, _c1, _b1, w1, _c2, _b2, w2, _c3, _b3⟩
  have earlierMaps := incoming_6018_ports (orbit 196 (tau - 2)) (orbit 196 (tau - 1))
    J K v w hv hw earlierStep hJ w0 w1 w2
  have earlierMembership := actual_prefix_mem (tau - 2) J v (by omega) hv
  have earlierDigits := output_6018_digits J K v w hJ earlierMaps.1 earlierMaps.2
  exact ⟨hcan, hprefix, w, K, hw, hstep, maps.1, maps.2, membership, outputDigits,
    v, J, hv, earlierStep, earlierMaps.1, earlierMaps.2, earlierMembership, earlierDigits⟩

/-- Preserve every prior conjunct and the SAME actual12/1/17 witness.
The previously unresolved inner bit remains its actual carry, not a new parameter. -/
theorem same_349_further
    (tau H : Nat) (d : Nat → Nat)
    (ht : 106 ≤ tau) (hOld : Actual349Ancestry tau H d) :
    Actual349Ancestry tau H d ∧ Actual349FurtherAncestry tau H d := by
  refine ⟨hOld, ?_⟩
  obtain ⟨hcan, w, K, hw, hstep, hm, hRetained, hmem, hdigits⟩ := hOld
  have ports := hRetained
  rcases ports with ⟨_hH, _hz, _hc, w0, _c1, w1, _c2, _b1, w2, _c3, _b2, _inner⟩
  have prefix : wordPrefix (columnSum w K) 3 = [12,1,17] := by
    change [columnSum w K 0, columnSum w K 1, columnSum w K 2] = [12,1,17]
    rw [w0, w1, w2]
  have further := actual_12117_ancestry (tau - 1) K w (by omega) hw prefix
  exact ⟨hcan, w, K, hw, hstep, hm, hRetained, hmem, hdigits, further⟩

/-- General late actual3/4/9 consequence, returning the complete old result first. -/
theorem actual_349_further
    (tau H : Nat) (d : Nat → Nat)
    (ht : 106 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [3,4,9]) :
    Actual349Ancestry tau H d ∧ Actual349FurtherAncestry tau H d := by
  exact same_349_further tau H d ht (actual_349_ancestry tau H d ht hcan hprefix)

#print axioms SixZeroEighteenPorts
#print axioms ThreeZeroNinePorts
#print axioms TwelveOneSeventeenDigits
#print axioms SixZeroEighteenDigits
#print axioms Actual12117Ancestry
#print axioms Actual349FurtherAncestry
#print axioms incoming_12117_ports
#print axioms incoming_6018_ports
#print axioms retained_further_words
#print axioms output_12117_digits
#print axioms output_6018_digits
#print axioms actual_12117_ancestry
#print axioms same_349_further
#print axioms actual_349_further

end Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
