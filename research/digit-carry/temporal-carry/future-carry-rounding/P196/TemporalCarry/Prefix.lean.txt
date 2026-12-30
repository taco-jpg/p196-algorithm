import P196.TemporalCarry.Forward

namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge LychrelCertificates

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

/-!
Prefix precision independent of source width. At each step we see the
growth flag and at most p further carry bits measured from the units end.
The input width fixes the place of the first retained decimal digit.
-/

private def pad (d : Nat → Nat) (p i : Nat) : Nat :=
  if p ≤ i then d (i-p) else 0

/-- A p-place view in the scale of the current input width. In a
growing row read c₁,...,c_p. In a flat row read c₀,...,c_(p-1).
Pad on the right with zeros beyond the physical row. -/
def probe (q : Nat → Nat) (L p : Nat) : Nat :=
  value (fun i => pad (reflected (carry q) (nextWidth q L)) p (L+i)) p

theorem probe_congr (q r : Nat → Nat) (L p : Nat)
    (hg : carry q L = carry r L)
    (hb : ∀ i, i ≤ L → i ≤ p → carry q i = carry r i) :
    probe q L p = probe r L p := by
  unfold probe
  apply value_congr
  intro i hi
  simp only [pad, reflected, nextWidth, hg]
  split
  · apply hb <;> split <;> omega
  · rfl

private theorem pad_value (d : Nat → Nat) (p L : Nat) :
    value (pad d p) (p+L) = 10^p * value d L := by
  induction L with
  | zero =>
    have hv : ∀ j, j ≤ p → value (pad d p) j = 0 := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        rw [value, ih (by omega), pad, if_neg (by omega)]
        simp
    simp [hv p (by omega), value]
  | succ L ih =>
    rw [← Nat.add_assoc, value, ih, value, Nat.mul_add, pad, if_pos (by omega),
      Nat.add_sub_cancel_left, Nat.pow_add]
    ac_rfl

private theorem cut_value (d : Nat → Nat) (L p : Nat) :
    value d (L+p) = value d L + 10^L * value (fun i => d (L+i)) p := by
  induction p with
  | zero => simp [value]
  | succ p ih =>
    rw [← Nat.add_assoc, value, ih, value, Nat.pow_add, Nat.mul_add]
    ac_rfl

private theorem binary_bound (d : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → d i ≤ 1) : 9 * value d L < 10^L := by
  induction L with
  | zero => simp [value]
  | succ L ih =>
    have hs := ih (fun i hi => h i (by omega))
    have hm := Nat.mul_le_mul_right (10^L) (h L (by omega))
    rw [value, Nat.pow_succ]
    omega

/-- The actual decimal remainder contains only zeroes and ones. -/
theorem probe_bound (q : Nat → Nat) (L p : Nat) (ha : Admissible L q) :
    10^L * probe q L p ≤ 10^p * code q L ∧
    9*(10^p * code q L) < 9*(10^L * probe q L p) + 10^L := by
  let d := reflected (carry q) (nextWidth q L)
  have hc : code q L = value d L := by
    unfold code d nextWidth
    split
    · rfl
    · rw [value]
      simp [reflected, carry]
  have hb : 9 * value (pad d p) L < 10^L := by
    apply binary_bound
    intro i hi
    unfold pad
    split
    · unfold d reflected
      apply carry_bounded q L ha.2.2.1
      unfold nextWidth
      split <;> omega
    · omega
  have he : 10^p * code q L = value (pad d p) L + 10^L * probe q L p := by
    rw [hc, ← pad_value, Nat.add_comm p L, cut_value]
    rfl
  omega

/-- The initial exponent is zero and is incremented precisely on a rise.
A reader only needs rates and probes to update this accumulator. -/
def partialTotal (q : Nat → Nat) (L p : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => rate q L t * partialTotal q L p t +
      10^(rises q L t) * probe (iterPairs q L t).2 (iterPairs q L t).1 p

private theorem accumulate (u v s w b z r f : Nat)
    (h : u ≤ v ∧ 9*v+s ≤ 9*u+w)
    (hb : b ≤ z ∧ 9*z < 9*b+s) (hs : r+s = f*s) :
    f*u+b ≤ f*v+z ∧ 9*(f*v+z)+r ≤ 9*(f*u+b)+f*w := by
  have h1 := Nat.mul_le_mul_left f h.1
  have h2 := Nat.mul_le_mul_left f h.2
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm f 9 v, Nat.mul_left_comm f 9 u] at h2
  omega

theorem partial_bound (q : Nat → Nat) (L p N : Nat) (ha : Admissible L q) :
    10^L * partialTotal q L p N ≤ 10^p * total q L N ∧
    9*(10^p * total q L N) + 10^(iterPairs q L N).1 ≤
      9*(10^L * partialTotal q L p N) + 10^L * weight q L N := by
  induction N with
  | zero => simp [partialTotal, total, weight, iterPairs]
  | succ t ih =>
    have hs : 10^(iterPairs q L (t+1)).1 + 10^(iterPairs q L t).1 =
        rate q L t * 10^(iterPairs q L t).1 := by
      simp only [iterPairs, nextWidth, rate, factor]
      split
      · omega
      · rw [Nat.pow_succ]
        omega
    have hh := accumulate _ _ _ _ _ _ _ _ ih
      (probe_bound _ _ p (CarryHistory.iterPairs_admissible q L t ha)) hs
    have ha' : 10^L * partialTotal q L p (t+1) =
        rate q L t * (10^L * partialTotal q L p t) +
        10^(iterPairs q L t).1 * probe (iterPairs q L t).2 (iterPairs q L t).1 p := by
      rw [partialTotal, Nat.mul_add, Nat.mul_left_comm (10^L) (rate q L t),
        (count_partition q L t).2, Nat.pow_add, Nat.mul_assoc]
    rw [ha', total, Nat.mul_add (10^p), Nat.mul_left_comm (10^p) (rate q L t),
      weight, Nat.mul_left_comm (10^L) (rate q L t) (weight q L t)]
    exact hh

/-- Different widths need no alignment. Equal observed sequences give
equal partial totals, weights and rise counts. -/
theorem partial_congr (q r : Nat → Nat) (L M p N : Nat)
    (hr : ∀ t, t < N → rate q L t = rate r M t)
    (hp : ∀ t, t < N →
      probe (iterPairs q L t).2 (iterPairs q L t).1 p =
      probe (iterPairs r M t).2 (iterPairs r M t).1 p) :
    partialTotal q L p N = partialTotal r M p N ∧ weight q L N = weight r M N ∧
    rises q L N = rises r M N := by
  induction N with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨h1,h2,h3⟩ := ih (fun i hi => hr i (by omega)) (fun i hi => hp i (by omega))
    have hf := hr t (by omega)
    rw [partialTotal, partialTotal, weight, weight, rises, rises, h1, h2, h3, hf,
      hp t (by omega)]
    unfold rate factor at hf
    split <;> split <;> simp_all

/-- The normalized successor is in a fixed interval of length 12.
The number of observations depends on the desired precision p alone. -/
theorem step_band (n : Nat) (d : Nat → Nat) (L p N : Nat)
    (hc : Canonical n d L) (hlen : 6*p+4 ≤ N) :
    99*(10^L * partialTotal (columnSum d L) L p N) <
      weight (columnSum d L) L N * (10^p * step n) ∧
    weight (columnSum d L) L N * (10^p * step n) <
      99*(10^L * partialTotal (columnSum d L) L p N) +
        12*(10^L * weight (columnSum d L) L N) := by
  have hp := partial_bound _ _ p N (canonical_admissible n d L hc)
  have hr := scaled_remainder n d L N p hc hlen
  have hn : 0 < n := hc.2.2.2 ▸ value_positive d L hc.1 hc.2.2.1
  have hz := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 10) : 0 < 10^p)
    (orbit_positive n hn (N+1))
  have he := congrArg (fun x => 10^p * x) (telescope n d L N hc)
  dsimp only at he
  rw [Nat.mul_add, Nat.mul_left_comm (10^p) 99,
    Nat.mul_left_comm (10^p) (weight _ _ N)] at he
  have hs : 99*(10^p * total (columnSum d L) L N) ≤
      99*(10^L * partialTotal (columnSum d L) L p N) +
        11*(10^L * weight (columnSum d L) L N) := by
    have hu := Nat.mul_le_mul_left 11 hp.2
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc 11 9, ← Nat.mul_assoc 11 9] at hu
    exact Nat.le_trans (Nat.le_add_right _ _) hu
  omega

/-- An obstruction involving only the partial total, its weight and
the initial probe. The final integer and the source width cancel. -/
private theorem growth_guard (D A W P H : Nat)
    (hb : 99*(D*A) < W*(11*H) ∧ W*(11*H) < 99*(D*A)+12*(D*W))
    (hp : D*P ≤ H ∧ 9*H < 9*(D*P)+D) :
    11*P*W < 99*A+12*W ∧ 81*A < (9*P+1)*W := by
  have hw : 0 < W := by
    cases W with
    | zero => simp at hb
    | succ w => omega
  have hb1 := hb.1
  have hb2 := hb.2
  rw [Nat.mul_left_comm W 11] at hb1 hb2
  have h1 := Nat.mul_le_mul_left W hp.1
  have h2 := Nat.mul_lt_mul_of_pos_left hp.2 hw
  rw [Nat.mul_add, Nat.mul_left_comm W 9 H, Nat.mul_left_comm W 9 (D*P)] at h2
  constructor
  · apply Nat.lt_of_mul_lt_mul_left (a:=D)
    rw [Nat.mul_add, Nat.mul_left_comm D 99, Nat.mul_left_comm D 12,
      Nat.mul_comm (11*P) W, Nat.mul_left_comm D W, Nat.mul_left_comm D 11,
      Nat.mul_left_comm W 11]
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=D)
    rw [Nat.mul_left_comm D 81, Nat.mul_comm (9*P+1) W, Nat.mul_left_comm D W,
      Nat.mul_add D, Nat.mul_left_comm D 9, Nat.mul_one, Nat.mul_add W,
      Nat.mul_left_comm W 9]
    omega

theorem growing_prefix_guard (n : Nat) (d : Nat → Nat) (L p N : Nat)
    (hc : Canonical n d L) (hlen : 6*p+4 ≤ N)
    (hg : carry (columnSum d L) L = 1) (hpal : Palindrome (step n)) :
    11 * probe (columnSum d L) L p * weight (columnSum d L) L N <
      99 * partialTotal (columnSum d L) L p N + 12 * weight (columnSum d L) L N ∧
    81 * partialTotal (columnSum d L) L p N <
      (9 * probe (columnSum d L) L p + 1) * weight (columnSum d L) L N := by
  have he := two_step n d L hc
  change step n + reverse10 (step n) + _ = _ at he
  rw [show reverse10 (step n) = step n from hpal, factor, hg, if_neg (by decide)] at he
  have hv : step n = 11 * code (columnSum d L) L := by omega
  have hb := step_band n d L p N hc hlen
  rw [hv, Nat.mul_left_comm (10^p) 11] at hb
  exact growth_guard _ _ _ _ _ hb (probe_bound _ _ _ (canonical_admissible n d L hc))

end P196.TemporalCarry
