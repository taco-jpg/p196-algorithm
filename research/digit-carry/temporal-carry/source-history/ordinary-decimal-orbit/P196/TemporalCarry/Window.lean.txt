import P196.TemporalCarry.Row

/-!
Arbitrary finite physical histories. For each step we keep just a multiplier
and the residue of a single carry numeral. No equality of widths between
different histories, or knowledge of either starting integer, is required.
-/
namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def rate (q : Nat → Nat) (L t : Nat) : Nat :=
  factor (iterPairs q L t).2 (iterPairs q L t).1

def signal (q : Nat → Nat) (L t : Nat) : Nat :=
  code (iterPairs q L t).2 (iterPairs q L t).1

def stays (q : Nat → Nat) (L N : Nat) : Nat :=
  CarryHistory.noOverflowCount (fun t => (iterPairs q L t).2)
    (fun t => (iterPairs q L t).1) N

def rises (q : Nat → Nat) (L : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => rises q L t + if carry (iterPairs q L t).2 (iterPairs q L t).1 = 0
                          then 0 else 1

def weight (q : Nat → Nat) (L : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => rate q L t * weight q L t

def total (q : Nat → Nat) (L : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => rate q L t * total q L t + signal q L t

/-- The oldest carry scalar is multiplied by all subsequent multipliers.
The final scalar is included with coefficient one. -/
theorem telescope (n : Nat) (d : Nat → Nat) (L N : Nat) (hc : Canonical n d L) :
    orbit n (N+1) + 99 * total (columnSum d L) L N =
      weight (columnSum d L) L N * step n := by
  let q := columnSum d L
  induction N with
  | zero => simp [orbit, total, weight]
  | succ t ih =>
    have h : orbit n (t+2) + 99 * signal q L t = rate q L t * orbit n (t+1) :=
      orbit_row n d q L t hc (fun _ _ => rfl)
    change orbit n (t+2) + 99 * (rate q L t * total q L t + signal q L t) =
      rate q L t * weight q L t * step n
    change orbit n (t+1) + 99 * total q L t = weight q L t * step n at ih
    rw [Nat.mul_assoc (rate q L t) (weight q L t), ← ih, Nat.mul_add, Nat.mul_add,
      Nat.mul_left_comm 99 (rate q L t)]
    omega

theorem count_partition (q : Nat → Nat) (L N : Nat) :
    stays q L N + rises q L N = N ∧ (iterPairs q L N).1 = L + rises q L N := by
  have he : stays q L N + rises q L N = N := by
    induction N with
    | zero => rfl
    | succ t ih =>
      unfold stays at ih ⊢
      simp only [CarryHistory.noOverflowCount,rises]
      split <;> omega
  have hw := width_count_identity q L N
  unfold stays at he
  exact ⟨he, by omega⟩

theorem weight_formula (q : Nat → Nat) (L N : Nat) :
    weight q L N = 2 ^ stays q L N * 11 ^ rises q L N := by
  induction N with
  | zero => rfl
  | succ t ih =>
    rw [weight,ih]
    unfold stays
    simp only [rate, factor, CarryHistory.noOverflowCount, rises]
    split <;> simp only [Nat.add_zero,Nat.pow_succ] <;> ac_rfl

/-- These are bounds on the number of observations, independent of width.
The inequalities allow 2a+2 observations for 2^a and 4b+1 for 11^b. -/
theorem weight_dvd (q : Nat → Nat) (L N a b : Nat) (ha : Admissible L q)
    (ht : 2*a + 2 ≤ N ∨ a = 0) (hu : 4*b + 1 ≤ N ∨ b = 0) :
    2^a * 11^b ∣ weight q L N := by
  have hp := count_partition q L N
  have hl := width_lower_bound q L N ha
  have hr := width_upper_bound q L N ha
  have havoid : a ≤ stays q L N ∧ b ≤ rises q L N := by omega
  rw [weight_formula]
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 havoid.1) (Nat.pow_dvd_pow 11 havoid.2)

def sample (M : Nat) (q : Nat → Nat) (L t : Nat) : Nat × Nat :=
  (rate q L t, signal q L t % M)

/-- A rolling arithmetic calculation using only the finite observations. -/
def fold (M : Nat) (s : Nat → Nat × Nat) : Nat → Nat
  | 0 => 0
  | t+1 => ((s t).1 * fold M s t + (s t).2) % M

def decode (M : Nat) (s : Nat → Nat × Nat) (N : Nat) : Nat :=
  (M - (99 * fold M s N) % M) % M

theorem fold_eq (M : Nat) (q : Nat → Nat) (L N : Nat) :
    fold M (sample M q L) N = total q L N % M := by
  induction N with
  | zero => simp [fold, total]
  | succ t ih =>
    rw [fold, ih, total]
    change (rate q L t * (total q L t % M) + signal q L t % M) % M = _
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]

private theorem mod_complement (x y M : Nat) (h : M ∣ x + y) :
    x % M = (M - y % M) % M := by
  have hh := Nat.mod_add_mod_eq (a:=x) (b:=y) (c:=M)
  rw [Nat.mod_eq_zero_of_dvd h] at hh
  split at hh
  · have hx : x % M = 0 := by omega
    have hy : y % M = 0 := by omega
    rw [hx,hy,Nat.sub_zero,Nat.mod_self]
  · have hx : M - y % M = x % M := by omega
    rw [hx,Nat.mod_mod]

theorem decode_of_weight (n : Nat) (d : Nat → Nat) (L N M : Nat)
    (hc : Canonical n d L) (hw : M ∣ weight (columnSum d L) L N) :
    orbit n (N+1) % M = decode M (sample M (columnSum d L) L) N := by
  have hd : M ∣ orbit n (N+1) + 99 * total (columnSum d L) L N := by
    rw [telescope n d L N hc]
    exact Nat.dvd_mul_right_of_dvd hw _
  unfold decode
  rw [fold_eq, Nat.mul_mod_mod]
  exact mod_complement _ _ _ hd

theorem decode_mixed (n : Nat) (d : Nat → Nat) (L N a b : Nat)
    (hc : Canonical n d L) (h2 : 2*a + 2 ≤ N ∨ a = 0)
    (h11 : 4*b + 1 ≤ N ∨ b = 0) :
    orbit n (N+1) % (2^a * 11^b) =
      decode (2^a * 11^b) (sample (2^a * 11^b) (columnSum d L) L) N := by
  apply decode_of_weight n d L N _ hc
  exact weight_dvd _ L N a b (canonical_admissible n d L hc) h2 h11

/-- Any contiguous window of the original decimal 196 trajectory.
For k ≥ 1, N = 4k+1 suffices. The final readout needs no starting value. -/
theorem decode196 (s N k : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical (orbit 196 s) d L) (hlen : 4*k+1 ≤ N) :
    orbit 196 (s+(N+1)) % (22^k) =
      decode (22^k) (sample (22^k) (columnSum d L) L) N := by
  rw [LychrelCertificates.orbit_add, show 22^k = 2^k * 11^k from Nat.mul_pow 2 11 k]
  exact decode_mixed _ d L N k k hc (by omega) (by omega)

end P196.TemporalCarry
