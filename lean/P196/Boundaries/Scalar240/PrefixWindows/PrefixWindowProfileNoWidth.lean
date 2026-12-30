import P196.Boundaries.Scalar240.WidthBounds.WidthFour
import P196.Boundaries.Scalar240.PrefixWindows.PrefixWindowCaps

/-! The established width bound makes all intermediate physical profile
memberships available directly from the original accepted capsB. -/
namespace W20ScalarT240.PrefixWindow45
set_option autoImplicit false
set_option Elab.async false

theorem caps_offset_profile_of_caps (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) : OffsetProfile rows b :=
  caps_offset_profile width rows (caps_width_four width rows hc) hc b hb

theorem caps_phase_window_of_caps (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240)
    (hs0 : 45 ≤ t % 80) (hs1 : t % 80 ≤ 53) :
    (rows.getD t []).take (profileWidth (t % 80)) ∈
      profileDomain (t % 80) :=
  caps_phase_window width rows (caps_width_four width rows hc) hc t ht hs0 hs1

#print axioms caps_offset_profile_of_caps
#print axioms caps_phase_window_of_caps
end W20ScalarT240.PrefixWindow45

