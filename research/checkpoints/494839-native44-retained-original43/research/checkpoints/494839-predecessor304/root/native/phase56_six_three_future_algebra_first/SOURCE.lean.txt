import P196.W20ScalarT240.Terminal56SixSixthAlgebra

namespace W20ScalarT240.Terminal56SixThreeFuture
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row57 (i : Fin 2) (u : Fin 19) (h : Fin 2) : List Nat :=
  (step 56 [14,12,6,10,6+9*i.val,3,u.val] h.val).take 6

/-- One new moving56 column with an actual source coefficient and suffix bit. -/
theorem moving_bound : ∀ i : Fin 2, ∀ u : Fin 19, ∀ h : Fin 2,
    (row57 i u h).getD 5 0≤13 := by
  decide +kernel

/-- A structural projection of the already accepted sixth56 profile. -/
theorem profile_three (y k a : Nat) (q57 : List Nat)
    (p : Terminal56SixSixth.Profile y k a q57) (hy : y=3) :
    a=1 ∧ q57=[8,9,7,7,9] := by
  rcases p with p | p | p
  · exact p.2
  · rcases p.1 with ⟨yy,_⟩ | ⟨yy,_⟩ <;> omega
  · rcases p.1 with ⟨yy,_⟩ | ⟨yy,_⟩ <;> omega

#print axioms moving_bound
#print axioms profile_three
end W20ScalarT240.Terminal56SixThreeFuture
