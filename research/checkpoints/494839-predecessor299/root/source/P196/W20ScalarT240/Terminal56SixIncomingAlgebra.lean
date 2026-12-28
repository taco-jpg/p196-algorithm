import P196.W20ScalarT240.Terminal56SixProfileAlgebra

namespace W20ScalarT240.Terminal56SixIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The actual55 pair selects both possible actual54 pairs. -/
theorem pair_inverse : ∀ y : Fin 19, ∀ b : Fin 2,
    (step 54 [5,y.val] b.val).take 2=[7,6] →
    y.val=1 ∨ y.val=10 := by
  decide +kernel

private theorem zero_checked : ∀ i : Fin 2, ∀ z v : Fin 19, ∀ b : Fin 2,
    (step 54 [5,1+9*i.val,z.val,v.val] b.val).take 4=[7,6,3,0] →
    False := by
  decide +kernel

/-- Both actual54 pairs are retained; no unique pair54 is presumed. -/
theorem zero_excluded (y : Nat) (z v : Fin 19) (b : Fin 2)
    (hy : y=1 ∨ y=10)
    (hout : (step 54 [5,y,z.val,v.val] b.val).take 4=[7,6,3,0]) : False := by
  rcases hy with rfl | rfl
  · exact zero_checked 0 z v b hout
  · exact zero_checked 1 z v b hout

/-- The bound on z is supplied by the same actual55 cut2-zero recurrence. -/
theorem one_inverse : ∀ z v : Fin 19, ∀ a : Fin 2,
    z.val≤9 →
    (step 55 [7,6,z.val,v.val] a.val).take 4=[14,12,6,1] →
    z.val=3 ∧ v.val=0 ∧ a.val=1 := by
  decide +kernel

theorem ten_inverse : ∀ z v : Fin 19, ∀ a : Fin 2,
    z.val≤9 →
    (step 55 [7,6,z.val,v.val] a.val).take 4=[14,12,6,10] →
    z.val=3 ∧ v.val=5 ∧ a.val=0 := by
  decide +kernel

#print axioms pair_inverse
#print axioms zero_excluded
#print axioms one_inverse
#print axioms ten_inverse
end W20ScalarT240.Terminal56SixIncoming
