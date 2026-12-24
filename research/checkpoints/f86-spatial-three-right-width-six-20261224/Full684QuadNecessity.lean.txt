import P196.PeriodicCapReturn.RightWidthSix
import P196.PeriodicCapReturn.Full684RetainedPrefix

/-! Unconditional four-cell necessary graph for original cut-two right caps.
The width needed for the physical projection follows from accepted root,
exterior and charge restrictions via RightWidthSix; it is not an extra premise.
No abstract graph cycle is asserted to reconstruct a complete cap. -/
namespace PeriodicCapReturn.Full684QuadNecessity
open N228SpatialThreeBulk
set_option autoImplicit false
set_option Elab.async false

theorem cycle_of_right_caps (R : Nat → List Nat)
    (h : RightCaps 684 (fun t=>tile t 2) R) :
    Full684RetainedPrefix.Cycle684 4 2 (Full684RetainedPrefix.capPrefixes 4 R) := by
  have hw := RightWidthSix.returning_cut2_width_ge_six684 R h
  exact Full684RetainedPrefix.cycle_four_of_right_caps 2 R (by omega) h

theorem cycle_of_checked (left right : List (List Nat))
    (h : capsB 684 (fun t=>tile t 2) left right=true) :
    Full684RetainedPrefix.Cycle684 4 2
      (Full684RetainedPrefix.capPrefixes 4 (fun t=>right.getD t [])) :=
  cycle_of_right_caps (fun t=>right.getD t [])
    (capsB_sound 684 (fun t=>tile t 2) left right h).2

#print axioms cycle_of_right_caps
#print axioms cycle_of_checked
end PeriodicCapReturn.Full684QuadNecessity
