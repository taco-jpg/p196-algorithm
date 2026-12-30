import P196.Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore

/-!
An exact interval balance for the SAME earlier-row equations.
The two potentials retain every actual forward/reflected carry and width.
The endpoint error is bounded independently of the number of columns.
This is not a decreasing rank or an order theorem.
SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourEarlierHighCore
open Direct196Nongrowth.KFourUnitFourZeroThirdFirstResetCore

set_option autoImplicit false
set_option Elab.async false

def forwardPotential (S Q Z Y : Nat → Nat) (i : Nat) : Nat :=
  8 * (carry S i + carry S (i - 1)) +
    4 * carry Q i + 2 * carry Z i + carry Y i

def backwardPotential (S P Q Z Y : Nat → Nat) (K i : Nat) : Nat :=
  8 * (backCarry S K i + backCarry S K (i - 1)) +
    4 * (backCarry P K i + backCarry P K (i - 1)) +
    4 * backCarry Q K (i - 1) +
    2 * backCarry Z (K + 1) i + backCarry Y (K + 1) i

def intervalSum (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => intervalSum f a n + f (a + n)

/-- The literal weighted equation, with its two shift directions exposed. -/
theorem compressed_balance
    (S P Q Z Y A : Nat → Nat) (K i : Nat)
    (h : EarlierBandEquation S P Q Z Y A K i) :
    A i + 10 * (forwardPotential S Q Z Y (i + 1) +
      backwardPotential S P Q Z Y K i) =
      16 * (S i + S (i - 1)) + forwardPotential S Q Z Y i +
        backwardPotential S P Q Z Y K (i + 1) := by
  have ix : i + 1 - 1 = i := by omega
  unfold EarlierBandEquation at h
  simp only [forwardPotential, backwardPotential, ix]
  omega

/-- Every summand is a genuine binary carry on its original row width. -/
theorem potentials_bounded
    (S P Q Z Y A : Nat → Nat) (K i : Nat)
    (hS : Admissible K S) (hRows : FourStepRows P Q Z Y A K)
    (hi : i ≤ K) :
    forwardPotential S Q Z Y i ≤ 23 ∧
      backwardPotential S P Q Z Y K i ≤ 31 := by
  have cs := carry_bounded S K hS.2.2.1
  have cp := carry_bounded P K hRows.p_admissible.2.2.1
  have cq := carry_bounded Q K hRows.w_admissible.2.2.1
  have cz := carry_bounded Z (K + 1) hRows.z_admissible.2.2.1
  have cy := carry_bounded Y (K + 1) hRows.y_admissible.2.2.1
  have s0 := cs i hi
  have sp := cs (i - 1) (by omega)
  have sb0 := cs (K - i) (by omega)
  have sbp := cs (K - (i - 1)) (by omega)
  have pb0 := cp (K - i) (by omega)
  have pbp := cp (K - (i - 1)) (by omega)
  have q0 := cq i hi
  have qbp := cq (K - (i - 1)) (by omega)
  have z0 := cz i (by omega)
  have zb0 := cz (K + 1 - i) (by omega)
  have y0 := cy i (by omega)
  have yb0 := cy (K + 1 - i) (by omega)
  simp only [forwardPotential, backwardPotential, backCarry]
  constructor <;> omega

/-- Summing consecutive cells preserves an exact endpoint correction.
No sign or monotonicity of a carry difference is assumed. -/
theorem telescoping_balance
    (S P Q Z Y A : Nat → Nat) (K a n : Nat)
    (h : ∀ r, r < n → EarlierBandEquation S P Q Z Y A K (a + r)) :
    intervalSum A a n +
        9 * intervalSum (fun i =>
          forwardPotential S Q Z Y i + backwardPotential S P Q Z Y K i) a n +
        10 * forwardPotential S Q Z Y (a + n) +
        backwardPotential S P Q Z Y K a =
      intervalSum (fun i => 16 * (S i + S (i - 1))) a n +
        10 * forwardPotential S Q Z Y a +
        backwardPotential S P Q Z Y K (a + n) := by
  revert h
  induction n with
  | zero =>
      intro _h
      simp only [intervalSum, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
  | succ n ih =>
      intro h
      have hp := ih (by
        intro r hr
        exact h r (by omega))
      have hc := compressed_balance S P Q Z Y A K (a + n) (h n (by omega))
      have ix : a + (n + 1) = a + n + 1 := by omega
      simp only [intervalSum, ix]
      omega

def PostResetBalance (S P Q Z Y A : Nat → Nat) (K n : Nat) : Prop :=
  let F := forwardPotential S Q Z Y
  let B := backwardPotential S P Q Z Y K
  let mass := intervalSum A 4 n + 9 * intervalSum (fun i => F i + B i) 4 n
  let source := intervalSum (fun i => 16 * (S i + S (i - 1))) 4 n
  mass + 10 * F (4 + n) + B 4 = source + 10 * F 4 + B (4 + n) ∧
    mass ≤ source + 181 ∧ source ≤ mass + 181

def NineBandConstraint (S P Q Z Y : Nat → Nat) (K n : Nat) : Prop :=
  let F := forwardPotential S Q Z Y
  let B := backwardPotential S P Q Z Y K
  let mass := 9 * (n + intervalSum (fun i => F i + B i) 4 n)
  let source := intervalSum (fun i => 16 * (S i + S (i - 1))) 4 n
  mass ≤ source + 181 ∧ source ≤ mass + 181

private theorem reset_forward_bounds
    (S P Q Z Y A : Nat → Nat) (K : Nat)
    (hRows : FourStepRows P Q Z Y A K) (hK : 4 ≤ K)
    (h3 : carry S 3 = 1) (h4 : carry S 4 = 0) :
    8 ≤ forwardPotential S Q Z Y 4 ∧
      forwardPotential S Q Z Y 4 ≤ 15 := by
  have cq := carry_bounded Q K hRows.w_admissible.2.2.1
  have cz := carry_bounded Z (K + 1) hRows.z_admissible.2.2.1
  have cy := carry_bounded Y (K + 1) hRows.y_admissible.2.2.1
  have q4 := cq 4 hK
  have z4 := cz 4 (by omega)
  have y4 := cy 4 (by omega)
  simp only [forwardPotential, Nat.reduceSub, h3, h4]
  constructor <;> omega

/-- The proved reset at3 gives F(4) in8..15. Consequently the
two-sided interval error is at most181, uniformly in the interval length.
Both reflected reset orientations remain unrestricted. -/
theorem post_reset_interval_balance
    (S P Q Z Y A : Nat → Nat) (K n : Nat)
    (hS : Admissible K S) (hRows : FourStepRows P Q Z Y A K)
    (h3 : carry S 3 = 1) (h4 : carry S 4 = 0)
    (hEnd : 4 + n ≤ K)
    (h : ∀ r, r < n → EarlierBandEquation S P Q Z Y A K (4 + r)) :
    PostResetBalance S P Q Z Y A K n := by
  have ht := telescoping_balance S P Q Z Y A K 4 n h
  have hs := potentials_bounded S P Q Z Y A K 4 hS hRows (by omega)
  have he := potentials_bounded S P Q Z Y A K (4 + n) hS hRows hEnd
  have hf := reset_forward_bounds S P Q Z Y A K hRows (by omega) h3 h4
  refine ⟨ht, ?_, ?_⟩
  · omega
  · omega

private theorem interval_sum_nine (A : Nat → Nat) (a n : Nat)
    (h : ∀ r, r < n → A (a + r) = 9) :
    intervalSum A a n = 9 * n := by
  revert h
  induction n with
  | zero =>
      intro _h
      rfl
  | succ n ih =>
      intro h
      have hp := ih (by
        intro r hr
        exact h r (by omega))
      have hn := h n (by omega)
      simp only [intervalSum, hp, hn, Nat.mul_succ]

/-- This specialization applies only to intervals strictly before the
retained departure. The departure coefficient itself is not replaced by9. -/
theorem post_reset_nine_band
    (S P Q Z Y A : Nat → Nat) (K n : Nat)
    (h : PostResetBalance S P Q Z Y A K n)
    (hNine : ∀ r, r < n → A (4 + r) = 9) :
    NineBandConstraint S P Q Z Y K n := by
  have hs := interval_sum_nine A 4 n hNine
  rcases h with ⟨_hExact, hlo, hhi⟩
  rw [hs] at hlo hhi
  constructor <;> omega

#print axioms forwardPotential
#print axioms backwardPotential
#print axioms intervalSum
#print axioms compressed_balance
#print axioms potentials_bounded
#print axioms telescoping_balance
#print axioms PostResetBalance
#print axioms NineBandConstraint
#print axioms post_reset_interval_balance
#print axioms post_reset_nine_band

end Direct196Nongrowth.KFourUnitFourZeroThirdBandBalanceCore
