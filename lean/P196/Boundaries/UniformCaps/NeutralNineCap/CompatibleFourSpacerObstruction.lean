import P196.Boundaries.UniformCaps.NeutralNineCap.FixedCarryFourSpacerTerminal

/-!
Feed the all-length spacer obstruction back into the original compatible
LEFT/RIGHT construction. The suffix alternatives are derived from the actual
LEFT caps and the same actual transmitted carry. They are not extra premises.
The chosen fixedCarry 0 condition remains explicit at every original edge.
-/
namespace NeutralNineCompatiblePair

open NeutralNineCap NeutralNineLeftCharge
open NeutralNineRightWidthSevenConstruction

set_option autoImplicit false
set_option Elab.async false

/-- No compatible original construction with the prescribed actual carry can
have this head-four spacer root, at any length and with any terminal d,u.
The root-suffix restrictions come from the original compatibility theorem. -/
theorem compatible_fixed_zero_no_four_spacer
    (P R : Nat → List Nat) (hL : LeftCaps228 P)
    (hR : ReturningNeutralRightCap (fun t => leftCarry (P t) t) R)
    (hcarry : ∀ t, t<228 → leftCarry (P t) t=fixedCarry 0 t)
    (m d u : Nat) :
    R 0≠4::(List.replicate m 9++[d,u,4]) := by
  intro hroot
  have hchoices := FourSpacerReturn.compatible_four_spacer_root_choices
    P R hL hR ⟨0,by decide⟩ m d u hroot
  have hu : u=1 ∨ u=10 := by
    rcases hchoices.2 with hh|hh|hh|hh <;> omega
  have hd : d=1 ∨ d=3 ∨ d=5 ∨ d=10 ∨ d=12 ∨ d=14 := by
    rcases hchoices.2 with hh|hh|hh|hh <;> omega
  have hR0 : ReturningNeutralRightCap (fixedCarry 0) R := by
    intro t ht
    simpa only [hcarry t ht] using hR t ht
  exact FixedCarryFourSpacerTerminal.fixed_zero_four_spacer_no_returning
    R m d u hu hd hroot hR0

#print axioms compatible_fixed_zero_no_four_spacer

end NeutralNineCompatiblePair
