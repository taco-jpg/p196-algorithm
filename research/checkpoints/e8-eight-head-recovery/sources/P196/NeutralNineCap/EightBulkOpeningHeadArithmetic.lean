import Lean.Elab.Tactic.Omega

/-! Scalar consequences used by the actual opening eight-edge right-cap
adapter. The carry is explicitly the carry through the source coefficient;
the physical module must supply it from the same reverse normalization.
These statements alone do not assert an accepted cap or a periodic orbit.
-/
namespace NeutralNineCap.EightBulkOpeningHeadArithmetic

set_option Elab.async false

/-- At an uncropped even edge, target head10 and actual bulk carry0
force source head0. No return condition is present. -/
theorem even_back_zero (x c u : Nat)
    (hx : x<19) (hc : c<2) (hk : (x+c)/10=0)
    (hu : u=9+(x+1)%10) (htarget : u=10) : x=0 := by
  omega

/-- At an odd edge, zero raw output with actual bulk carry1 forces
source head10 and the same source tail's reverse carry0. -/
theorem odd_back_zero (x c v : Nat)
    (_hx : x<19) (hc : c<2) (hk : (x+c)/10=1)
    (hv : v=x%10+(x+c)%10) (htarget : v=0) : x=10 ∧ c=0 := by
  omega

#print axioms even_back_zero
#print axioms odd_back_zero

end NeutralNineCap.EightBulkOpeningHeadArithmetic
