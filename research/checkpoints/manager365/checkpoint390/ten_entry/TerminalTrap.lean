import P196.Foundation

/-!
SOURCE_ONLY_UNCOMPILED.
Terminal physical obstruction for the ten-entry prefix investigation.
This file does not yet supply the three-column prefix implication or attach
the obstruction to the original count-one first-interior witness.
-/
namespace Direct196Nongrowth.TenEntryPrefixTerminalTrap

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

/-- A small growing delay bounds the next coefficient by11. A flat row
with both current carries1 then emits at most4, contradicting the next
row's actual reflected carry1. The coefficient9 case remains included. -/
theorem scalar_small_delay_trap
    (a low delay v vInside x xInside : Nat)
    (small : delay ≤ 2)
    (emitted : v = (a + low) % 10 + delay)
    (vBit : vInside ≤ 1) (vReflect : (v + vInside) / 10 = 1)
    (flatOutput : x = (v + 1) % 10 + (v + vInside) % 10)
    (xBit : xInside ≤ 1) (xReflect : (x + xInside) / 10 = 1) :
    False := by
  have remainder := Nat.mod_lt (a + low) (by decide : 0 < 10)
  omega

/-- Original full physical maps at the same index. No finite-width model,
new orbit occurrence, center convention, or alternate carry is introduced. -/
theorem physical_small_delay_trap
    (U V X : Nat → Nat) (N K i : Nat)
    (uAd : Admissible N U) (vAd : Admissible K V) (xAd : Admissible K X)
    (width : N + 1 = K)
    (growing : carry U N = 1) (flat : carry V K = 0)
    (uv : ∀ j, j < K → nextColumns U N j = V j)
    (vx : ∀ j, j < K → nextColumns V K j = X j)
    (room : i < N)
    (small : extended U N (N - i) ≤ 2)
    (vLow : carry V i = 1)
    (vHigh : carry V (K - i) = 1)
    (xHigh : carry X (K - i) = 1) :
    False := by
  have inside : i < K := by omega
  have ve := folded_emission_overflow U N i room growing
  rw [uv i inside] at ve
  have xe := folded_emission_no_overflow V K i inside vAd.2.2.2.1 flat
  rw [vx i inside, vLow] at xe
  have vq := (folded_carry_transition V K i inside vAd.2.2.2.1).2
  have xq := (folded_carry_transition X K i inside xAd.2.2.2.1).2
  rw [vHigh] at vq
  rw [xHigh] at xq
  have vb := carry_bounded V K vAd.2.2.1 (K - 1 - i) (by omega)
  have xb := carry_bounded X K xAd.2.2.1 (K - 1 - i) (by omega)
  exact scalar_small_delay_trap (U i) (carry U i) (extended U N (N - i))
    (V i) (carry V (K - 1 - i)) (X i) (carry X (K - 1 - i))
    small ve vb vq.symm xe xb xq.symm

#print axioms scalar_small_delay_trap
#print axioms physical_small_delay_trap

end Direct196Nongrowth.TenEntryPrefixTerminalTrap
