import P196.Boundaries.V3Junctions.FiniteReturnBridge.Definitions

namespace V3FiniteReturnBridge
open Agent120.Neutral LatticeBand V3JunctionClosure
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem bands_absorbing : ∀ t : Fin 24,
    (norm 10 (U t.val) 1).2 = (norm 10 (U t.val) 0).2 ∧
    (norm 10 (U t.val).reverse 1).2 = (norm 10 (U t.val).reverse 0).2 ∧
    (norm 10 (V t.val) 1).2 = (norm 10 (V t.val) 0).2 ∧
    (norm 10 (V t.val).reverse 1).2 = (norm 10 (V t.val).reverse 0).2 := by
  decide +kernel

#print axioms bands_absorbing
end V3FiniteReturnBridge
