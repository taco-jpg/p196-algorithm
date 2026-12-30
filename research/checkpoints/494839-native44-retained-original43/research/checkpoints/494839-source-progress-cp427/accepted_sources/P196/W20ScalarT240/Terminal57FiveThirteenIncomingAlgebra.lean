import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal57FiveThirteenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def image57 (u a : Nat) : List Nat :=
  (step 56 [14,12,15,9,3,u] a).take 5

theorem image_fifth (u a : Nat) :
    (image57 u a).getD 4 0=u%10+(3+(u+a)/10)%10 := by
  rfl

theorem image_fifth_lower (u a : Nat) (hu : u≤18) (ha : a≤1) :
    3≤(image57 u a).getD 4 0 := by
  rw [image_fifth]
  have carry : (u+a)/10≤1 := by omega
  have small : (3+(u+a)/10)%10=3+(u+a)/10 := by omega
  rw [small]
  omega

#print axioms image_fifth
#print axioms image_fifth_lower
end W20ScalarT240.Terminal57FiveThirteenIncoming
