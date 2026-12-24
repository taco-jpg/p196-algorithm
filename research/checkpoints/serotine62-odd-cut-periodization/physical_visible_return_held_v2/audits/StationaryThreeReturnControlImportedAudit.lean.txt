import P196.UniformSixRelaxationProbe.StationaryThreeReturnControl

/-! Full intended-type assertion for the exact future imported object.
Source only; no compilation or imported audit has yet been performed. -/
namespace UniformSixRelaxationProbe.StationaryThreeReturnControlImportedAudit

open N76UniformCapGluing (sixValue)
open UniformCapLeftTailTriples (ThreeTailStep)
open StationaryTripleCycle (lowWCarry)
open StationaryThreeReturnControl (row)

set_option autoImplicit false
set_option Elab.async false

example :
    (∀ t : Fin 6,
      ThreeTailStep (decide (t.val%2=0)) false (sixValue 0 t.val)
        (row t.val).v (row t.val).w (row t.val).z (row t.val).x
        (row t.val).inlet
        (row (t.val+1)).w (row (t.val+1)).z (row (t.val+1)).x) ∧
    (row 6).w=(row 0).w ∧
    (row 6).z=(row 0).z ∧
    (row 6).x=(row 0).x ∧
    lowWCarry (row 6)≠lowWCarry (row 0) :=
  @UniformSixRelaxationProbe.StationaryThreeReturnControl.three_return_without_quotient_return

#print axioms UniformSixRelaxationProbe.StationaryThreeReturnControl.three_return_without_quotient_return

end UniformSixRelaxationProbe.StationaryThreeReturnControlImportedAudit
