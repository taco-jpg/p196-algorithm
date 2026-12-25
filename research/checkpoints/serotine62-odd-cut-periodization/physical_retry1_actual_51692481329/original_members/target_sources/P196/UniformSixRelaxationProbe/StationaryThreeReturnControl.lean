import P196.UniformCapLeftTailDynamics.TripleCountermodel
import P196.UniformSixRelaxationProbe.StationaryTripleCycle

/-! A specification control for the three-visible-return consumer.
This finite algebraic stream returns w/z/x after six edges, while its
terminal source quotient differs. No physical stream or P196 orbit is
constructed. This source is excluded from the active clock gate. -/
namespace UniformSixRelaxationProbe.StationaryThreeReturnControl
open N76UniformCapGluing N76UniformLeftTailTemporal
open UniformCapLeftTailTriples (ThreeTailStep)
open StationaryTripleCycle

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def row (t : Nat) : Row :=
  let u := sixValue 0 t
  ⟨u,u,u,if t=6 then 11 else u,0⟩

/-- The three-return premise alone does not identify the terminal quotient.
All six edges retain their actual source coefficient and inlet. -/
theorem three_return_without_quotient_return :
    (∀ t : Fin 6,
      ThreeTailStep (decide (t.val%2=0)) false (sixValue 0 t.val)
        (row t.val).v (row t.val).w (row t.val).z (row t.val).x
        (row t.val).inlet
        (row (t.val+1)).w (row (t.val+1)).z (row (t.val+1)).x) ∧
    (row 6).w=(row 0).w ∧
    (row 6).z=(row 0).z ∧
    (row 6).x=(row 0).x ∧
    lowWCarry (row 6)≠lowWCarry (row 0) := by
  unfold row ThreeTailStep TwoTailStep lowWCarry
  decide +kernel

#print axioms three_return_without_quotient_return
end UniformSixRelaxationProbe.StationaryThreeReturnControl
