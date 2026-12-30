import P196.W20ScalarT240.Terminal57SevenFourthFifthAlgebra

namespace W20ScalarT240.Terminal57SevenNineNineClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Only the two new source60 cut6 literals are reduced here. -/
theorem literal_rows (d : Fin 2) :
    (step 57 [8,9,7,7,9,9] 1).take 6=[16,18,14,15,9,9] ∧
    (step 58 [16,18,14,15,9,9] 0).take 6=[15,16,14,11,5,9] ∧
    (step 59 [15,16,14,11,5,9] 1).take 6=[11,14,10,3,12,9] ∧
    (step 60 [11,14,10,3,12,9] d.val).take 5=[7,6,4,6,2+d.val] := by
  have fixed : ∀ e : Fin 2,
      (step 57 [8,9,7,7,9,9] 1).take 6=[16,18,14,15,9,9] ∧
      (step 58 [16,18,14,15,9,9] 0).take 6=[15,16,14,11,5,9] ∧
      (step 59 [15,16,14,11,5,9] 1).take 6=[11,14,10,3,12,9] ∧
      (step 60 [11,14,10,3,12,9] e.val).take 5=[7,6,4,6,2+e.val] := by
    decide +kernel
  exact fixed d

#print axioms literal_rows
end W20ScalarT240.Terminal57SevenNineNineClosed
