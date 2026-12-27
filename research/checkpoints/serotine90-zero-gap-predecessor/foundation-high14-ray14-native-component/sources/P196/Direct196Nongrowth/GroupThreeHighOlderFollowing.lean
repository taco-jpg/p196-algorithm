import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. SAME older C/B/F nongrowing maps and the retained high exit correlation imply positive F8 for F7=14/16, and F8<=16 for F7=17. These exclude four pairs not excluded by the prior forward-only first9 calculation. All older-row hypotheses remain explicit; no actual196 caller is silently strengthened. Imports only the existing Foundation.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GroupThreeHighOlderFollowing

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem back_step (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    backCarry q L i = (q i + backCarry q L (i + 1)) / 10 := by
  have he := (folded_carry_transition q L i hi ha.2.2.2.1).2
  have hind : L - (i + 1) = L - 1 - i := by omega
  simpa only [backCarry, hind] using he

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he

theorem high_exit_older_following_bounds
    (c b f : Nat → Nat) (N : Nat)
    (hc : Admissible N c) (hb : Admissible N b) (hRoom : 9 ≤ N)
    (hCZero : carry c N = 0) (hBZero : carry b N = 0)
    (hCB : nextColumns c N 8 = b 8)
    (hBF : nextColumns b N 8 = f 8)
    (hCLow : carry c 8 = 0) (hBLow : carry b 8 = 1)
    (hExit : f 7 = 14 + 2 * backCarry c N 8 + backCarry b N 8) :
    ((f 7 = 14 ∨ f 7 = 16) → 1 ≤ f 8) ∧
    (f 7 = 17 → f 8 ≤ 16) := by
  have hC8Bound : c 8 ≤ 18 := hc.2.2.1 8 (by omega)
  have hB8Bound : b 8 ≤ 18 := hb.2.2.1 8 (by omega)
  have hCBit8 := back_bit c N 8 hc
  have hCBit9 := back_bit c N 9 hc
  have hBBit8 := back_bit b N 8 hb
  have hBBit9 := back_bit b N 9 hb
  have hCBack8 : backCarry c N 8 = (c 8 + backCarry c N 9) / 10 :=
    back_step c N 8 hc (by omega)
  have hBBack8 : backCarry b N 8 = (b 8 + backCarry b N 9) / 10 :=
    back_step b N 8 hb (by omega)
  have hCLow9 : carry c 9 = c 8 / 10 := by
    change (c 8 + carry c 8) / 10 = c 8 / 10
    rw [hCLow,Nat.add_zero]
  have hBLow9 : carry b 9 = (b 8 + 1) / 10 := by
    change (b 8 + carry b 8) / 10 = (b 8 + 1) / 10
    rw [hBLow]
  have hCBalance := nongrowing_balance c N 8 hc (by omega) hCZero
  rw [hCB] at hCBalance
  change b 8 + 10 * (carry c 9 + backCarry c N 8) =
    2 * c 8 + carry c 8 + backCarry c N 9 at hCBalance
  have hBBalance := nongrowing_balance b N 8 hb (by omega) hBZero
  rw [hBF] at hBBalance
  change f 8 + 10 * (carry b 9 + backCarry b N 8) =
    2 * b 8 + carry b 8 + backCarry b N 9 at hBBalance
  constructor
  · intro hEven
    have hBBackZero : backCarry b N 8 = 0 := by
      rcases hEven with hFourteen | hSixteen <;> omega
    omega
  · intro hSeventeen
    have hCBackOne : backCarry c N 8 = 1 := by omega
    have hBBackOne : backCarry b N 8 = 1 := by omega
    have hBUpper : b 8 ≤ 17 := by omega
    omega

#print axioms high_exit_older_following_bounds
end P196.Direct196Nongrowth.GroupThreeHighOlderFollowing
