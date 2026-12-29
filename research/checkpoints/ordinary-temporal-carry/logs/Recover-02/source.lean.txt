import P196.TemporalCarry.Mask

/-!
A deterministic decoder for the entire terminal mask. It tests just one
divisibility at each new place. No search over masks or prior digit splits
is required. The decoder is sound on hits and total on arbitrary inputs.
-/
namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-- Determine the next coefficient by asking whether zero already works. -/
def chooseCell (r i p : Nat) : Nat :=
  if (p + 99*r) % 2^(i+1) = 0 then 0 else 11

/-- Ordinary unnormalized value of the first i selected coefficients. -/
def partialValue (r : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let p := partialValue r i
    p + chooseCell r i p * 10^i

def cell (r i : Nat) : Nat := chooseCell r i (partialValue r i)

/-- Reflect the lower half, including the middle for odd widths. -/
def recover (L r i : Nat) : Nat := cell r (min i (L-1-i))

private theorem pow_five_odd (i : Nat) : 5^i % 2 = 1 := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega

private theorem eleven_nonzero (i : Nat) : ¬ 2^(i+1) ∣ 11 * 10^i := by
  intro h
  rw [Nat.pow_succ, show 10^i = 2^i * 5^i from Nat.mul_pow 2 5 i,
    Nat.mul_left_comm 11 (2^i)] at h
  have hd := Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 2)) h
  have he := pow_five_odd i
  omega

private theorem truncate (q : Nat → Nat) (L j r : Nat) (hj : j ≤ L)
    (he : 2^j ∣ value q L + 99*r) : 2^j ∣ value q j + 99*r := by
  induction L with
  | zero => have hz : j = 0 := by omega
            subst j
            exact he
  | succ L ih =>
    by_cases h : j = L+1
    · subst j
      exact he
    have hl : j ≤ L := by omega
    have hp : 2^j ∣ 10^L := by
      rw [show 10^L = 2^L * 5^L from Nat.mul_pow 2 5 L]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 hl) _
    rw [value,Nat.add_right_comm] at he
    exact ih hl ((Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd hp (q L))).mpr he)

theorem fits_divisibility (f : Nat → Nat) (L k r : Nat) (hf : Fits L k r f) :
    2^k ∣ value f L + 99*r := by
  apply Nat.dvd_of_mod_eq_zero
  have hb : (99*r) % (2^k) ≤ 2^k := Nat.le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.add_mod, hf.2, Nat.mod_add_mod, Nat.sub_add_cancel hb, Nat.mod_self]

private theorem chosen (f : Nat → Nat) (L k r i : Nat)
    (hf : Fits L k r f) (hi : i < k) (hl : i < L) :
    chooseCell r i (value f i) = f i := by
  have hd := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show i+1 ≤ k by omega))
    (fits_divisibility f L k r hf)
  have hx := truncate f L (i+1) r hl hd
  rw [value,Nat.add_right_comm] at hx
  unfold chooseCell
  rcases hf.1.1 i hl with h | h
  · simp only [h,Nat.zero_mul,Nat.add_zero] at hx
    rw [if_pos (Nat.mod_eq_zero_of_dvd hx),h]
  · rw [h] at hx ⊢
    apply if_neg
    intro hm
    exact eleven_nonzero i ((Nat.dvd_add_iff_right (Nat.dvd_of_mod_eq_zero hm)).mpr hx)

/-- Internal state agrees with the true unnormalized prefix at every
available precision. -/
theorem partial_correct (f : Nat → Nat) (L k r i : Nat) (hf : Fits L k r f)
    (hi : i ≤ k) (hl : i ≤ L) : partialValue r i = value f i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [partialValue, ih (by omega) (by omega), value,
      chosen f L k r i hf (by omega) (by omega)]

/-- Each cell is recovered from the key alone. -/
theorem recover_correct (f : Nat → Nat) (L k r : Nat)
    (hf : Fits L k r f) (hw : L ≤ 2*k) :
    ∀ i, i < L → recover L r i = f i := by
  intro i hi
  let j := min i (L-1-i)
  have hj : j < k := by dsimp [j]; omega
  have hl : j < L := by dsimp [j]; omega
  have hs : f j = f i := by
    by_cases hb : i ≤ L-1-i
    · simp [j,Nat.min_eq_left hb]
    · simpa only [j,Nat.min_eq_right (show L-1-i ≤ i by omega)] using (hf.1.2 i hi).symm
  change chooseCell r j (partialValue r j) = f i
  rw [partial_correct f L k r j hf (by omega) (by omega),chosen f L k r j hf hj hl,hs]

/-- The k-bit state is formed from the N previous additions. The final
addition and its carries are not read by the algorithm. -/
theorem growing_recover (n W L N k : Nat) (d e : Nat → Nat)
    (hc : Canonical n d W) (ht : Canonical (orbit n N) e L)
    (hN : 2*k+2 ≤ N) (hw : L ≤ 2*k)
    (ho : carry (columnSum e L) L = 1) (hp : Palindrome (orbit n (N+1))) :
    let a := recover L (key k (columnSum d W) W N)
    (∀ i, i < L → a i = columnSum e L i) ∧ value a L = orbit n (N+1) := by
  have ha := recover_correct _ _ _ _ (growing_fits n W L N k d e hc ht hN ho hp) hw
  exact ⟨ha,(step_eq_word_value _ e _ _ ht (fun i hi => (ha i hi).symm)).symm⟩

end P196.TemporalCarry
