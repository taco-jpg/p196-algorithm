import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal61FourteenSixZeroProfile
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (a : Fin 2) : List Nat :=
  (step 61 [7,6,8,14,6,0] a.val).take 6
def row63 (a b : Fin 2) : List Nat :=
  (step 62 (row62 a) b.val).take 6
def row64 (a b c : Fin 2) : List Nat :=
  (step 63 (row63 a b) c.val).take 6
def row65 (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 a b c) d.val).take 5
def row66 (a b c d e : Fin 2) : List Nat :=
  (step 65 (row65 a b c d) e.val).take 5

def Joint (a c x : Nat) : Prop :=
  (a,c,x)∈[(0,1,6),(1,0,7),(1,1,8)]

theorem row64_literal : ∀ a b c : Fin 2,
    row64 a b c=[15,9,3,14,5,9+2*a.val+c.val] := by
  decide +kernel

theorem row65_literal : ∀ a b c d : Fin 2,
    row65 a b c d=[5,13,8,10,
      (9+2*a.val+c.val)%10+
        (5+(9+2*a.val+c.val+d.val)/10)%10] := by
  decide +kernel

theorem shared_selection : ∀ a b c d e : Fin 2,
    ((row65 a b c d).getD 4 0+e.val)/10=0 →
    Joint a.val c.val ((row65 a b c d).getD 4 0) ∧
      (9+2*a.val+c.val+d.val)/10=1 := by
  unfold Joint
  decide +kernel

#print axioms row64_literal
#print axioms row65_literal
#print axioms shared_selection
end W20ScalarT240.Terminal61FourteenSixZeroProfile
