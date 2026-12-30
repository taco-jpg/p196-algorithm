import P196.Agent124ForwardInvariant.A124W3Final
import P196.Direct196Nongrowth.KFourUnitFourPreviousImageCore
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
SOURCE_ONLY_UNCOMPILED. Complete genuine predecessor cases for a canonical
output with paired prefix3/4/9. Both width modes are derived first.
The original FwdW3 object is then applied at the SAME earlier actual clock;
no caller membership premise, classifier generation or finite survey is added.

The forced growing edge is the EXTRA predecessor into the oldest row.
It does not exclude either of the two oldest-to-next modes in the original
head13 record. The last inner reflected carry remains the actual bit0 or1.
-/
namespace Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore

set_option autoImplicit false
set_option Elab.async false

def Nongrowing349 (q : Nat → Nat) (K H : Nat) : Prop :=
  H = K ∧ carry q 0 = 0 ∧ carry q K = 0 ∧
  q 0 = 1 ∧ carry q 1 = 0 ∧ carry q (K - 1) = 1 ∧
  q 1 = 12 ∧ carry q 2 = 1 ∧ carry q (K - 2) = 0 ∧
  ((q 2 = 4 ∧ carry q 3 = 0 ∧ carry q (K - 3) = 0) ∨
    (q 2 = 9 ∧ carry q 3 = 1 ∧ carry q (K - 3) = 0))

def Growing349 (q : Nat → Nat) (K H : Nat) : Prop :=
  H = K + 1 ∧ carry q 0 = 0 ∧ carry q K = 1 ∧ q 0 = 12 ∧ carry q 1 = 1 ∧
  ((q 1 = 1 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0) ∨
    (q 1 = 10 ∧ carry q 2 = 1 ∧ carry q (K - 1) = 1)) ∧
  ((q 2 = 8 ∧ carry q 3 = 0 ∧ carry q (K - 2) = 0) ∨
    (q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1)) ∧
  (carry q (K - 3) = 0 ∨ carry q (K - 3) = 1)

def Surviving349 (q : Nat → Nat) (K H : Nat) : Prop :=
  H = K + 1 ∧ carry q 0 = 0 ∧ carry q K = 1 ∧
  q 0 = 12 ∧ carry q 1 = 1 ∧
  q 1 = 1 ∧ carry q 2 = 0 ∧ carry q (K - 1) = 0 ∧
  q 2 = 17 ∧ carry q 3 = 1 ∧ carry q (K - 2) = 1 ∧
  (carry q (K - 3) = 0 ∨ carry q (K - 3) = 1)

def Output349Digits (d : Nat → Nat) (H : Nat) : Prop :=
  d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 7 ∧
  d (H - 1) = 1 ∧ d (H - 2) = 2 ∧ d (H - 3) = 2

def Actual349Ancestry (tau H : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 tau) d H ∧
  ∃ w K, Canonical (orbit 196 (tau - 1)) w K ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits w d K H ∧
    Surviving349 (columnSum w K) K H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum w K) 3) ∧
    Output349Digits d H

private theorem ng_first (x l b : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (hcell : l = x / 10) (heq : 3 + 10 * l = 2 * x + b) :
    x = 1 ∧ l = 0 ∧ b = 1 := by
  omega

private theorem ng_second (x l b : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (hlo : l = x / 10) (hhi : 1 = (x + b) / 10)
    (heq : 4 + 10 * (l + 1) = 2 * x + b) :
    x = 12 ∧ l = 1 ∧ b = 0 := by
  omega

private theorem ng_third (x l b : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (hlo : l = (x + 1) / 10) (hhi : 0 = (x + b) / 10)
    (heq : 9 + 10 * l = 2 * x + 1 + b) :
    (x = 4 ∧ l = 0 ∧ b = 0) ∨ (x = 9 ∧ l = 1 ∧ b = 0) := by
  omega

private theorem g_first (x l b : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1)
    (hlo : l = x / 10) (hhi : 1 = (x + b) / 10)
    (heq : 3 + 10 * l = x + 1) :
    x = 12 ∧ l = 1 := by
  omega

private theorem g_second (x l b c : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hlo : l = (x + 1) / 10) (hhi : b = (x + c) / 10)
    (heq : 4 + 10 * (l + 1) = x + 13 + b) :
    (x = 1 ∧ l = 0 ∧ b = 0) ∨ (x = 10 ∧ l = 1 ∧ b = 1) := by
  omega

private theorem g_third (x l b u v : Nat)
    (hx : x ≤ 18) (hl : l ≤ 1) (hb : b ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1)
    (hlo : l = (x + u) / 10) (hhi : b = (x + v) / 10)
    (heq : 9 + 10 * l = x + 1 + b) :
    (x = 8 ∧ l = 0 ∧ b = 0) ∨ (x = 17 ∧ l = 1 ∧ b = 1) := by
  omega

/-- Both complete incoming modes are derived from the SAME physical map.
The inner reflected cut is retained, never selected independently. -/
theorem incoming_349_cases
    (a b K H : Nat) (w d : Nat → Nat)
    (hw : Canonical a w K) (hd : Canonical b d H) (hstep : step a = b)
    (hK : 3 ≤ K)
    (h0 : columnSum d H 0 = 3)
    (h1 : columnSum d H 1 = 4)
    (h2 : columnSum d H 2 = 9) :
    SameIncomingDigits w d K H ∧
      (Nongrowing349 (columnSum w K) K H ∨ Growing349 (columnSum w K) K H) := by
  let q := columnSum w K
  have hm := canonical_step_digits a b K H w d hw hd hstep
  have hq := columnSum_bounded w K hw.2.1
  have hs : ∀ i, i < K → q i = q (K - 1 - i) := columnSum_symmetric w K
  have c1 : carry q 1 ≤ 1 := hm.carry_bounds 1 (by omega)
  have c2 : carry q 2 ≤ 1 := hm.carry_bounds 2 (by omega)
  have c3 : carry q 3 ≤ 1 := hm.carry_bounds 3 (by omega)
  have b1 : carry q (K - 1) ≤ 1 := hm.carry_bounds (K - 1) (by omega)
  have b2 : carry q (K - 2) ≤ 1 := hm.carry_bounds (K - 2) (by omega)
  have b3 : carry q (K - 3) ≤ 1 := hm.carry_bounds (K - 3) (by omega)
  have q0 : q 0 ≤ 18 := hq 0 (by omega)
  have q1 : q 1 ≤ 18 := hq 1 (by omega)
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
    change 3 + 10 * (carry q 1 + carry q K) =
      2 * q 0 + 0 + carry q (K - 1) at e0
    rw [idx1] at e1
    rw [idx2] at e2
    change 4 + 10 * (carry q 2 + carry q (K - 1)) =
      2 * q 1 + carry q 1 + carry q (K - 2) at e1
    change 9 + 10 * (carry q 3 + carry q (K - 2)) =
      2 * q 2 + carry q 2 + carry q (K - 3) at e2
    have n0 := ng_first (q 0) (carry q 1) (carry q (K - 1)) q0 c1 b1
      low0 (by omega)
    rcases n0 with ⟨n00, n01, n0b⟩
    have n1 := ng_second (q 1) (carry q 2) (carry q (K - 2)) q1 c2 b2
      (by simpa only [n01, Nat.add_zero] using low1)
      (by simpa only [n0b] using high1) (by omega)
    rcases n1 with ⟨n10, n11, n1b⟩
    have n2 := ng_third (q 2) (carry q 3) (carry q (K - 3)) q2 c3 b3
      (by simpa only [n11] using low2)
      (by simpa only [n1b] using high2) (by omega)
    exact ⟨hm, Or.inl ⟨hH, rfl, hc, n00, n01, n0b, n10, n11, n1b, n2⟩⟩
  · change carry q K = 1 at hc
    have e0 := next_column_overflow_outer q K (by omega) hc
    have e1 := next_column_overflow_interior q K 1 (by decide) (by omega) hs hc
    have e2 := next_column_overflow_interior q K 2 (by decide) (by omega) hs hc
    rw [hm.columns 0 (by omega), h0] at e0
    rw [hm.columns 1 (by omega), h1] at e1
    rw [hm.columns 2 (by omega), h2] at e2
    have upper1 : K - 1 + 1 = K := by omega
    have upper2 : K - 2 + 1 = K - 1 := by omega
    rw [upper1] at e1
    rw [upper2] at e2
    change 4 + 10 * (carry q 2 + carry q K) =
      q 1 + q 0 + carry q 1 + carry q (K - 1) at e1
    change 9 + 10 * (carry q 3 + carry q (K - 1)) =
      q 2 + q 1 + carry q 2 + carry q (K - 2) at e2
    have g0 := g_first (q 0) (carry q 1) (carry q (K - 1)) q0 c1 b1
      low0 (by simpa only [hc] using high0) e0
    rcases g0 with ⟨g00, g01⟩
    have g1 := g_second (q 1) (carry q 2) (carry q (K - 1)) (carry q (K - 2))
      q1 c2 b1 b2 (by simpa only [g01] using low1) high1 (by omega)
    have equation2 : 9 + 10 * carry q 3 = q 2 + 1 + carry q (K - 2) := by
      rcases g1 with ⟨g11, g12, g13⟩ | ⟨g11, g12, g13⟩ <;> omega
    have g2 := g_third (q 2) (carry q 3) (carry q (K - 2)) (carry q 2) (carry q (K - 3))
      q2 c3 b2 c2 b3 low2 high2 equation2
    have inner : carry q (K - 3) = 0 ∨ carry q (K - 3) = 1 := by omega
    exact ⟨hm, Or.inr ⟨hH, rfl, hc, g00, g01, g1, g2, inner⟩⟩

/-- Exact absent words in the existing original lookup. No new finite set is built. -/
theorem excluded_predecessor_words :
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [1,12,4] ∧
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [1,12,9] ∧
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [12,1,8] ∧
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [12,10,8] ∧
    ¬ Agent124.Forward.Mem Agent124.FwdW3.fset [12,10,17] := by
  decide +kernel

/-- This membership is compatibility only, not actual occurrence. -/
theorem retained_predecessor_word :
    Agent124.Forward.Mem Agent124.FwdW3.fset [12,1,17] := by
  decide +kernel

/-- Original-table membership removes exactly five derived alternatives.
In particular12/1/8 is treated explicitly, not omitted. -/
theorem forward_cases_force_growing
    (q : Nat → Nat) (K H : Nat)
    (hcases : Nongrowing349 q K H ∨ Growing349 q K H)
    (hmem : Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix q 3)) :
    Surviving349 q K H := by
  have hnone := excluded_predecessor_words
  rcases hnone with ⟨no124, no129, no1218, no12108, no121017⟩
  rcases hcases with hn | hg
  · rcases hn with ⟨_hH, _zero, _end, h0, _c1, _b1, h1, _c2, _b2, h2⟩
    rcases h2 with ⟨h2, _c3, _b3⟩ | ⟨h2, _c3, _b3⟩
    · have word : wordPrefix q 3 = [1,12,4] := by
        change [q 0, q 1, q 2] = [1,12,4]
        rw [h0, h1, h2]
      rw [word] at hmem
      exact False.elim (no124 hmem)
    · have word : wordPrefix q 3 = [1,12,9] := by
        change [q 0, q 1, q 2] = [1,12,9]
        rw [h0, h1, h2]
      rw [word] at hmem
      exact False.elim (no129 hmem)
  · rcases hg with ⟨hH, hz, hc, h0, c1, h1cases, h2cases, inner⟩
    rcases h1cases with ⟨h1, c2, b1⟩ | ⟨h1, c2, b1⟩
    · rcases h2cases with ⟨h2, c3, b2⟩ | ⟨h2, c3, b2⟩
      · have word : wordPrefix q 3 = [12,1,8] := by
          change [q 0, q 1, q 2] = [12,1,8]
          rw [h0, h1, h2]
        rw [word] at hmem
        exact False.elim (no1218 hmem)
      · exact ⟨hH, hz, hc, h0, c1, h1, c2, b1, h2, c3, b2, inner⟩
    · rcases h2cases with ⟨h2, c3, b2⟩ | ⟨h2, c3, b2⟩
      · have word : wordPrefix q 3 = [12,10,8] := by
          change [q 0, q 1, q 2] = [12,10,8]
          rw [h0, h1, h2]
        rw [word] at hmem
        exact False.elim (no12108 hmem)
      · have word : wordPrefix q 3 = [12,10,17] := by
          change [q 0, q 1, q 2] = [12,10,17]
          rw [h0, h1, h2]
        rw [word] at hmem
        exact False.elim (no121017 hmem)

/-- The retained carry correlations determine the low and reflected output digits. -/
theorem surviving_output_digits
    (K H : Nat) (w d : Nat → Nat) (hK : 3 ≤ K)
    (hm : SameIncomingDigits w d K H)
    (hS : Surviving349 (columnSum w K) K H) :
    Output349Digits d H := by
  let q := columnSum w K
  rcases hS with ⟨hH, hz, hend, q0, c1, q1, c2, b1, q2, _c3, b2, _inner⟩
  subst H
  have digits := hm.digits
  rcases digits with ⟨hc0, _hW, _out⟩ | ⟨_hc, _hW, out⟩
  · have hend' : carry q K = 1 := hend
    have hc0' : carry q K = 0 := hc0
    omega
  · have hout (i : Nat) (hi : i < K) : output q i = d i := by
      have h := out i (by omega)
      simpa only [extended, hi, if_true] using h
    have d0 := hout 0 (by omega)
    have d1 := hout 1 (by omega)
    have d2 := hout 2 (by omega)
    change (q 0 + carry q 0) % 10 = d 0 at d0
    change (q 1 + carry q 1) % 10 = d 1 at d1
    change (q 2 + carry q 2) % 10 = d 2 at d2
    rw [q0, hz] at d0
    rw [q1, c1] at d1
    rw [q2, c2] at d2
    have last := out K (by omega)
    have last' : carry q K = d K := by
      simpa only [extended, Nat.lt_irrefl, if_false] using last
    rw [hend] at last'
    have sym0 : q (K - 1) = q 0 := by
      have hs := columnSum_symmetric w K 0 (by omega)
      simpa only [Nat.sub_zero] using hs.symm
    have sym1 : q (K - 2) = q 1 := by
      have hs := columnSum_symmetric w K 1 (by omega)
      have idx : K - 1 - 1 = K - 2 := by omega
      simpa only [idx] using hs.symm
    have high0 := hout (K - 1) (by omega)
    have high1 := hout (K - 2) (by omega)
    change (q (K - 1) + carry q (K - 1)) % 10 = d (K - 1) at high0
    change (q (K - 2) + carry q (K - 2)) % 10 = d (K - 2) at high1
    rw [sym0, q0, b1] at high0
    rw [sym1, q1, b2] at high1
    change d 0 = 2 ∧ d 1 = 2 ∧ d 2 = 7 ∧
      d K = 1 ∧ d (K - 1) = 2 ∧ d (K - 2) = 2
    exact ⟨d0.symm, d1.symm, d2.symm, last'.symm, high0.symm, high1.symm⟩

/-- Literal actual-prefix transport retained from the frozen b834 source. -/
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


/-- General actual ancestry: all hypotheses are actual clock/canonical/prefix facts.
Original-table membership is derived at the SAME predecessor time. -/
theorem actual_349_ancestry
    (tau H : Nat) (d : Nat → Nat)
    (ht : 106 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [3,4,9]) :
    Actual349Ancestry tau H d := by
  obtain ⟨w, K, hw, _hwidth, _hcolumns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns tau H d (by omega) hcan
  obtain ⟨w', K', hw', hlower, _hupper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (tau - 1)
  have len := SevenColumnKernel.PalindromeBridge.canonical_unique hw' hw
  have sameWidth : K' = K := len.1
  have hK : 3 ≤ K := by omega
  have htime : tau - 1 + 1 = tau := by omega
  have hstep : step (orbit 196 (tau - 1)) = orbit 196 tau := by
    change orbit 196 (tau - 1 + 1) = orbit 196 tau
    rw [htime]
  have hvalues : columnSum d H 0 = 3 ∧
      columnSum d H 1 = 4 ∧ columnSum d H 2 = 9 := by
    change [columnSum d H 0, columnSum d H 1, columnSum d H 2] = [3,4,9] at hprefix
    simpa using hprefix
  have maps := incoming_349_cases (orbit 196 (tau - 1)) (orbit 196 tau)
    K H w d hw hcan hstep hK hvalues.1 hvalues.2.1 hvalues.2.2
  have membership := actual_prefix_mem (tau - 1) K w (by omega) hw
  have retained := forward_cases_force_growing (columnSum w K) K H maps.2 membership
  have outputDigits := surviving_output_digits K H w d hK maps.1 retained
  exact ⟨hcan, w, K, hw, hstep, maps.1, retained, membership, outputDigits⟩

/-- The original7 clock derives the required age. The prefix premise stays
inside a conditional on the SAME oldest witness, never a new caller input. -/
theorem original_seven_oldest_349
    (t H : Nat) (h : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 (t - 4)) h H) :
    wordPrefix (columnSum h H) 3 = [3,4,9] →
      Actual349Ancestry (t - 4) H h := by
  intro hprefix
  exact actual_349_ancestry (t - 4) H h (by omega) hcan hprefix

#print axioms Nongrowing349
#print axioms Growing349
#print axioms Surviving349
#print axioms Output349Digits
#print axioms Actual349Ancestry
#print axioms incoming_349_cases
#print axioms excluded_predecessor_words
#print axioms retained_predecessor_word
#print axioms forward_cases_force_growing
#print axioms surviving_output_digits
#print axioms actual_349_ancestry
#print axioms original_seven_oldest_349

end Direct196Nongrowth.TwoEntryActualThreeFourNineAncestry
