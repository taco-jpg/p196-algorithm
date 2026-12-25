import P196.Direct196Overflow.AZeroLowGThirdNine

open Agent107.FoldedTransducer
open Direct196Overflow.AZeroLowGControlContinuation
open Direct196Overflow.AZeroAbsorbingHigh
open Direct196Overflow.AZeroLowGThirdNine
set_option autoImplicit false
set_option Elab.async false

example : ∀ (s : Nat → Nat → State) (a : Nat → Nat → Nat)
    (_ht : ∀ c, c < 3 → ∀ r, 1 ≤ r → r < 10 →
      Transition (s c r) (a c r) (s (c+1) r))
    (_he : ∀ c, c < 3 → ∀ r, 1 ≤ r → r < 10 →
      emit (s c r) (a c r) (s (c+1) r).high = a c (r+1))
    (_hp : ThirdPorts (s 0)) (_hH : (s 0 6).high = 0)
    (_hG : a 0 7 = 9)
    (_hbinary : ∀ c, c < 2 → a c 10 = 0 ∨ a c 10 = 11),
    HighTrapped (s 2 6) (s 2 7) ∨ NineSurvivor (s 2) :=
  @Direct196Overflow.AZeroLowGThirdNine.third_ports_low_H_nine_successor_cases

#print axioms Direct196Overflow.AZeroLowGThirdNine.third_ports_low_H_nine_successor_cases

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, 1 ≤ r → r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, 1 ≤ r → r < 10 →
      emit (s r) (a r) (t r).high = a (r+1))
    (_hp : ThirdPorts s) (_hH : (s 6).high = 0)
    (_hG : a 7 = 9) (_hb : a 10 = 0 ∨ a 10 = 11),
    FirstNinePorts t :=
  @Direct196Overflow.AZeroLowGThirdNine.third_ports_low_H_nine_first_ports

#print axioms Direct196Overflow.AZeroLowGThirdNine.third_ports_low_H_nine_first_ports
