import P196.UniformCapLeftTailDynamics.RootFifteenOpeningSeed
import P196.UniformCapLeftTailDynamics.OpeningCommonObstruction

/-! A thin actual-family consumer of the common phase-two obstruction.
All acceptance, widths, and carries belong to the original returning
family. No root replacement or independent phase rows are introduced. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapAccounting

set_option autoImplicit false
set_option Elab.async false

/-- Conditional on the imported, separately gated actual-row obstruction,
a genuine returning cap cannot have root suffix [15,6,2]. -/
theorem returning_left_root_fifteen_excluded
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[15,6,2]) : False := by
  obtain ⟨P,n,hrow⟩ :=
    returning_left_root_fifteen_common_phase2 Q h P0 hroot
  exact returning_phase2_common_rejected Q h P n hrow

#print axioms returning_left_root_fifteen_excluded
end UniformCapLeftTailDynamics
