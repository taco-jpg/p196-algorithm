import P196.Direct196Overflow.AZeroLowGThirdNineRoot

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroLowGThirdNine
open Direct196Overflow.AZeroLowGThirdNineRoot
open Direct196Overflow.AZeroAbsorbingHigh
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (_ht : ∀ c, c < 3 → ∀ r, r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (_he : ∀ c, c < 3 → ∀ r, r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (_hp : ThirdPorts (s 0)) (_hH : (s 0 6).high = 0)
    (_hG : a 0 7 = 9)
    (_hbinary : ∀ c, c < 2 → a c 10 = 0 ∨ a c 10 = 11),
    HighTrapped (s 2 6) (s 2 7) ∨
      (NineSurvivor (s 2) ∧ RootCoupled (s 2)) :=
  @Direct196Overflow.AZeroLowGThirdNineRoot.third_ports_low_H_nine_root_cases

#print axioms Direct196Overflow.AZeroLowGThirdNineRoot.third_ports_low_H_nine_root_cases

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hp : NineSurvivor s) (_hr : RootCoupled s)
    (_hb : a 10 = 0 ∨ a 10 = 11),
    (s 1).high = (s 1).low ∧ (t 1).low = (s 1).low ∧
    a 1 = 6+(s 6).high+9*(s 1).low ∧
    SynchronizedUpper (6+(s 6).high) t ∧
    (t 6).delay.toNat+(t 6).low = 4+(t 6).high :=
  @Direct196Overflow.AZeroLowGThirdNineRoot.nine_survivor_root_synchronized_balances

#print axioms Direct196Overflow.AZeroLowGThirdNineRoot.nine_survivor_root_synchronized_balances
