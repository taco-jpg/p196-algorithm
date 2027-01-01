import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootThirdSeventeenExclusion
import Lean.PrivateName

/-! Public reuse of the existing scalar closing-pair theorem.
The declaration is referenced directly; its proof is not recomputed.
The importing gate must first accept the exact RootThirdSeventeenExclusion
dependency. This does not assert physical sufficiency of TwoTailStep. -/
namespace UniformCapLeftTailDynamics
open N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false

macro "existingUniformSixClosingPair62" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootThirdSeventeenExclusion
    `UniformCapLeftTailDynamics.closing_pair62_forces_last_twelve))

/-- The already declared closing-pair arithmetic, exposed without a new
normalizer proof or finite certificate. Physical callers supply the
TwoTailStep from the same actual closing source word. -/
theorem closing_pair62_actual (w z x k : Nat)
    (h : TwoTailStep false true 10 z x w k 6 2) :
    x=12 ∧ (z+(w+k)/10)/10=1 :=
  existingUniformSixClosingPair62 w z x k h

#print axioms closing_pair62_actual
end UniformCapLeftTailDynamics
