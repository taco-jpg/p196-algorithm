import P196.FoldedCarryTransducer.Definitions
import Mathlib.Tactic

/-! Scalar proof draft, not compiled in this execution environment.
The global physical interpretation is in README.md. -/
namespace Opp9NormalizedCenterReturn

theorem first_two_flat_gate (a b : Nat)
    (ha : a ≤ 10) (hb : b ≤ 1)
    (carry : (a+b)/10 = 1)
    (nextHigh : 9 ≤ a%10 + (a+b)%10) :
    a = 9 ∧ b = 1 ∧ a%10 + (a+b)%10 = 9 := by
  omega

theorem forced_terminal_second_pair :
    (18+1 : Nat)%10 + (14+1 : Nat)%10 = 14 := by decide

theorem forced_terminal_head :
    2*(5 : Nat) + (14/10) = 11 := by decide

theorem three_flat_head_bits (a b c : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (h : 2*(2*(2*1+a)+b)+c = 14) :
    a = 1 ∧ b = 1 ∧ c = 0 := by omega

-- Exact numeric central addition certificate, reversals explicitly written
-- in padded width. These are not alternate global reverse-add definitions.
theorem central_arithmetic :
    (8438+8348 : Nat)-10000 = 6786 ∧
    99999-6786 = 93213 ∧
    93213+31239-100000 = 24452 ∧
    99999-24452 = 75547 ∧
    75547+74557-100000 = 50104 ∧
    (50104/10)%1000 = 10 ∧
    999-10 = 989 ∧
    989+989-1000 = 978 ∧
    978+879-1000 = 857 ∧
    9999-857 = 9142 ∧
    9142+2419-10000 = 1561 ∧
    9999-1561 = 8438 := by decide

end Opp9NormalizedCenterReturn
