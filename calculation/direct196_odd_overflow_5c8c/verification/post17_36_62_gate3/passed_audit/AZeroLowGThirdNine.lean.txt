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

example : ∀ (s t : Nat → State) (a : Nat → Nat)
    (_ht : ∀ r, r < 10 → Transition (s r) (a r) (t r))
    (_he : ∀ r, r < 10 → emit (s r) (a r) (t r).high = a (r+1))
    (_hp : NineSurvivor s) (_hb : a 10 = 0 ∨ a 10 = 11),
    a 2 = 8+(s 6).high ∧ a 3 = 17+(s 6).high ∧
    a 4 = 16+2*(s 6).high ∧ a 5 = 12+4*(s 6).high ∧
    a 6 = 4+9*(s 6).high ∧ a 7 = 9 ∧ a 8 = 9 ∧
    a 9 = 0 ∧ a 10 = 0 ∧
    (t 2).high+(s 6).high = 1 ∧ (t 3).high = 1 ∧
    (t 4).high = 0 ∧ (t 5).high = (s 6).high ∧
    (t 7).high = 1 ∧ (t 8).high = 1 ∧ (t 9).high = 0 :=
  @Direct196Overflow.AZeroLowGThirdNine.nine_survivor_next_inputs

#print axioms Direct196Overflow.AZeroLowGThirdNine.nine_survivor_next_inputs

example : ∀ (g f e d bg bf be : Nat)
    (_hf : f ≤ 18) (_hbg : bg ≤ 1) (_hbf : bf ≤ 1) (_hbe : be ≤ 1)
    (_hgmax : g ≤ 14)
    (_qg : (g+bg)/10 = 1) (_qf : (f+bf)/10 = 1)
    (_qe : (e+be)/10 = 0)
    (_eg : g%10+(g+bg)%10 = f) (_ef : (f+1)%10 = e)
    (_ee : e%10+(e+be)%10 = d) (_hd : d = 0 ∨ d = 11),
    (g = 9 ∨ g = 14) ∧ f = 9 ∧ e = 0 ∧ bg = 1 ∧ bf = 1 ∧ be = 0 :=
  @Direct196Overflow.AZeroLowGThirdNine.bounded_zero_one_tail

#print axioms Direct196Overflow.AZeroLowGThirdNine.bounded_zero_one_tail


example : ∀ (q b eta g : Nat)
    (_hq : q ≤ 17) (_hb : b ≤ 1) (_heta : eta ≤ 1)
    (_hdiv : (q+b)/10 = eta)
    (_he : (q+1)%10+(4+eta) = g) (_hg : g = 9 ∨ g = 14),
    g = 9 ∧ q = 4+9*eta :=
  @Direct196Overflow.AZeroLowGThirdNine.bounded_low_one_H_nine

#print axioms Direct196Overflow.AZeroLowGThirdNine.bounded_low_one_H_nine
