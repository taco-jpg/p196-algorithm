import P196.Direct196Nongrowth.OuterOneSupportScalar
open P196.Direct196Nongrowth.OuterOneSupport
set_option autoImplicit false

example : ∀ (x c u : Nat)
    (_hx : x ≤ 18) (_hc : c ≤ 1) (_hu : u < 10),
    Support (scalarFirst x c) (scalarSecond x c u) :=
  P196.Direct196Nongrowth.OuterOneSupport.scalar_sound

example : ∀ (a b : Nat) (_h : Support a b),
    ∃ x c u : Nat, x ≤ 18 ∧ c ≤ 1 ∧ u < 10 ∧
      a = scalarFirst x c ∧ b = scalarSecond x c u :=
  P196.Direct196Nongrowth.OuterOneSupport.scalar_complete

example : supportedPairs.length = 128 :=
  P196.Direct196Nongrowth.OuterOneSupport.supportedPairs_count

#print axioms P196.Direct196Nongrowth.OuterOneSupport.scalar_sound
#print axioms P196.Direct196Nongrowth.OuterOneSupport.scalar_complete
#print axioms P196.Direct196Nongrowth.OuterOneSupport.supportedPairs_count
