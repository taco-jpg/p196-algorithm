import P196.TemporalCarry.Window

namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge LychrelCertificates

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

/-!
A single weighted carry total and its weight recover the exact first
successor. The input word is not needed by the arithmetic readout.
All time bounds count ordinary additions starting at the source.
-/

private theorem pair_value_bound (q : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → q i ≤ 18) : value q L < 2 * 10^L := by
  induction L with
  | zero => simp [value]
  | succ L ih =>
    have hs := ih (fun i hi => h i (by omega))
    have he := Nat.mul_le_mul_right (10^L) (h L (by omega))
    rw [value, Nat.pow_succ]
    omega

private theorem six_block (k : Nat) :
    2 * 10^(k + 3*k) ≤ 2^(3*k+1) * 11^(3*k) := by
  have h := Nat.pow_le_pow_left (show 10 * 10^3 ≤ 2^3 * 11^3 by decide) k
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h
  rw [Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2^(3*k)), Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

/-- Relative to a decimal place gained, a rise pays a factor 11/10.
Replacing one rise by a stay can only improve the estimate. -/
private theorem product_bound (u v k : Nat) (hu : 3*k+1 ≤ u)
    (hs : 6*k+1 ≤ u+v) : 2 * 10^(k+v) ≤ 2^u * 11^v := by
  rcases Nat.le_total (3*k) v with hv | hv
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hv
    rw [hr, ← Nat.add_assoc, Nat.pow_add 10, ← Nat.mul_assoc, Nat.pow_add 11]
    calc
      _ ≤ (2^(3*k+1) * 11^(3*k)) * 11^r :=
        Nat.mul_le_mul (six_block k) (Nat.pow_le_pow_left (by decide) r)
      _ ≤ _ := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu)
  · obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hv
    have hp : 3*k+1+r ≤ u := by omega
    have hi : 11^r ≤ 10^r * 2^r := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by decide) r
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 11) : 0 < 11^r)
    calc
      _ ≤ 2 * 10^(k+v) * (10^r * 2^r) := Nat.mul_le_mul_left _ hi
      _ = 2 * 10^(k+3*k) * 2^r := by
        rw [hr, ← Nat.add_assoc k v r, Nat.pow_add 10 (k+v) r]
        ac_rfl
      _ ≤ 2^(3*k+1) * 11^(3*k) * 2^r := Nat.mul_le_mul_right _ (six_block k)
      _ = 2^(3*k+1+r) * (11^v * 11^r) := by
        rw [Nat.pow_add 2 (3*k+1) r, ← Nat.pow_add 11 v r, ← hr]
        ac_rfl
      _ ≤ _ := by
        rw [Nat.mul_assoc (2^u)]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hp)

/-- At least one decimal place of relative precision per six further
observations after the initial allowance, independently of the width. -/
theorem scaled_remainder (n : Nat) (d : Nat → Nat) (L N k : Nat)
    (hc : Canonical n d L) (hlen : 6*k+4 ≤ N) :
    10^k * orbit n (N+1) < 10^L * weight (columnSum d L) L N := by
  let q := columnSum d L
  have ha := canonical_admissible n d L hc
  have hp := count_partition q L N
  have hw := width_upper_bound q L N ha
  change 2*(iterPairs q L N).1 ≤ 2*L+N+3 at hw
  have hb := product_bound (stays q L N) (rises q L N) k (by omega) (by omega)
  obtain ⟨e,he,_⟩ := iterPairs_representation n d q L N hc (fun _ _ => rfl)
  have hd := (canonical_admissible _ _ _ he).2.2.1
  have ht : orbit n (N+1) < 2 * 10^(L + rises q L N) := by
    change step (orbit n N) < _
    rw [step_eq_word_value _ e (columnSum e _) _ he (fun _ _ => rfl), ← hp.2]
    exact pair_value_bound _ _ hd
  rw [weight_formula]
  calc
    _ < 10^k * (2 * 10^(L + rises q L N)) :=
      Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos (by decide))
    _ = 10^L * (2 * 10^(k + rises q L N)) := by
      rw [Nat.pow_add, Nat.pow_add]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hb

/-- Read the successor from just the two aggregate integers. -/
def recover (T W : Nat) : Nat := 99*T / W + 1

private theorem recover_aux (T W x y : Nat) (h : y + 99*T = W*x)
    (hp : 0 < y) (hy : y < W) : recover T W = x := by
  cases x with
  | zero => rw [Nat.mul_zero] at h; omega
  | succ a =>
    rw [Nat.mul_comm W, Nat.succ_mul a W] at h
    unfold recover
    have hh : 99*T / W = a :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul a W]; omega)
    rw [hh]

theorem recover_step (n : Nat) (d : Nat → Nat) (L N : Nat)
    (hc : Canonical n d L) (hlen : 6*L+4 ≤ N) :
    recover (total (columnSum d L) L N) (weight (columnSum d L) L N) = step n := by
  have hn : 0 < n := hc.2.2.2 ▸ value_positive d L hc.1 hc.2.2.1
  exact recover_aux _ _ _ _ (telescope n d L N hc) (orbit_positive n hn (N+1))
    (Nat.lt_of_mul_lt_mul_left (scaled_remainder n d L N L hc hlen))

/-- Equal readouts at different horizons of two equal-width sources
are equivalent to equality of their entire physical pair-sum words. -/
theorem recover_eq_iff_pairs (n m : Nat) (d e : Nat → Nat) (L N M : Nat)
    (hn : Canonical n d L) (hm : Canonical m e L)
    (hN : 6*L+4 ≤ N) (hM : 6*L+4 ≤ M) :
    recover (total (columnSum d L) L N) (weight (columnSum d L) L N) =
      recover (total (columnSum e L) L M) (weight (columnSum e L) L M) ↔
    ∀ i, i < L → columnSum d L i = columnSum e L i := by
  rw [recover_step n d L N hn hN, recover_step m e L M hm hM]
  exact ReverseAddInverse.same_width_step_eq_iff_pair_sums n m d e L hn hm

/-- A stable-width row requires zero code. For a growing row the
single interval compares the leading observation against the total. -/
def hitTest (g R T W : Nat) : Prop :=
  if g = 0 then R = 0 else 99*T < 11*R*W ∧ 11*R*W ≤ 99*T + W

private theorem cell_iff (x y R T W : Nat) (h : y + 99*T = W*x)
    (hp : 0 < y) (hy : y < W) :
    (99*T < 11*R*W ∧ 11*R*W ≤ 99*T + W) ↔ x = 11*R := by
  rw [Nat.mul_comm W x] at h
  constructor
  · intro hc
    rcases Nat.lt_trichotomy x (11*R) with hlt | rfl | hgt
    · have he := Nat.mul_le_mul_right W hlt
      rw [Nat.succ_mul] at he
      omega
    · rfl
    · have he := Nat.mul_le_mul_right W hgt
      rw [Nat.succ_mul] at he
      omega
  · rintro rfl
    omega

/-- At every positive source, the test uses the first physical carry
scalar and bit, and two aggregate numbers from the forward record. -/
theorem step_palindrome_iff_test (n : Nat) (d : Nat → Nat) (L N : Nat)
    (hc : Canonical n d L) (hlen : 6*L+4 ≤ N) :
    Palindrome (step n) ↔
      hitTest (carry (columnSum d L) L) (code (columnSum d L) L)
        (total (columnSum d L) L N) (weight (columnSum d L) L N) := by
  have hn : 0 < n := hc.2.2.2 ▸ value_positive d L hc.1 hc.2.2.1
  have hi := cell_iff _ _ (code (columnSum d L) L) _ _ (telescope n d L N hc)
    (orbit_positive n hn (N+1))
    (Nat.lt_of_mul_lt_mul_left (scaled_remainder n d L N L hc hlen))
  have hr := two_step n d L hc
  change step n + reverse10 (step n) + _ = _ at hr
  unfold factor at hr
  unfold Palindrome hitTest
  split <;> rename_i h
  · rw [if_pos h] at hr
    omega
  · rw [if_neg h] at hr
    rw [hi]
    omega

/-- Arbitrary source clock on the ordinary 196 orbit. -/
theorem palindrome196_iff_test (s N : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical (orbit 196 s) d L) (hlen : 6*L+4 ≤ N) :
    Palindrome (orbit 196 (s+1)) ↔
      hitTest (carry (columnSum d L) L) (code (columnSum d L) L)
        (total (columnSum d L) L N) (weight (columnSum d L) L N) :=
  step_palindrome_iff_test _ d L N hc hlen

end P196.TemporalCarry
