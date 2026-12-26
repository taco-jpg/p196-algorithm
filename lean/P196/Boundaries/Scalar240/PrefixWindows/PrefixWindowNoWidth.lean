import P196.Boundaries.Scalar240.WidthBounds.WidthFour
import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowCaps

/-! The established minimum width discharges the physical prefix classifier's
width premise. The original rows, phase restrictions, and finite domains stay
unchanged. -/
namespace W20ScalarT240.PrefixWindow45
set_option autoImplicit false
set_option Elab.async false

theorem caps_phase45_prefix_of_caps (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240)
    (hp : t % 80 = 45) :
    (rows.getD t []).take 4 ∈ domain45 :=
  caps_phase45_prefix width rows (caps_width_four width rows hc) hc t ht hp

theorem caps_phase45_triples_of_caps (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240)
    (hp : t % 80 = 45) :
    (rows.getD t []).take 3 ∈ triples45 :=
  caps_phase45_triples width rows (caps_width_four width rows hc) hc t ht hp

#print axioms caps_phase45_prefix_of_caps
#print axioms caps_phase45_triples_of_caps
end W20ScalarT240.PrefixWindow45

