import Std
import Lean.Elab.Tactic.Omega

/-! Scalar form of the remaining raw3 sixth source coefficient.
The source-tail and image-tail carries are independent.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawThreeSixthScalar

theorem zero_source_boundary_nine
    (x s u : Nat) (hx : x≤8) (hs : s≤1) (hu : u≤1)
    (hHead : (2*x+1+s)%10+(1+(2*x+1+s+u)/10)=10) :
    (x=4 ∧ s=0 ∧ u=0) ∨ (x=8 ∧ s=1) := by
  omega

#print axioms zero_source_boundary_nine
end B537Q9RawThreeSixthScalar
end UniformCapLeftTailDynamics
