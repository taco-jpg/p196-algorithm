import P196.W20ScalarT240.Terminal57FiveHighAlgebra

namespace W20ScalarT240.Terminal60SeventeenLower
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Eight new identities for the remaining high fourth-column sources. -/
theorem source_row60 : ∀ i b c : Fin 2,
    Terminal57FiveHigh.row60 (13+4*i.val) i b c=[11,14,3,17+c.val] := by
  decide +kernel

/-- Seventy-six new moving-row cases; the suffix inlet remains independent. -/
theorem fourth_lower : ∀ i : Fin 2, ∀ x : Fin 19, ∀ d : Fin 2,
    7≤((step 60 [11,14,3,17+i.val,x.val] d.val).take 4).getD 3 0 := by
  decide +kernel

#print axioms source_row60
#print axioms fourth_lower
end W20ScalarT240.Terminal60SeventeenLower
