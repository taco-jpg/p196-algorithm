import P196.Boundaries.V3Junctions.FiniteReturnBridge.Definitions

namespace V3FiniteReturnBridge
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure P8SharpShield
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem core_initial :
    coreRow 0 = rp (V 0) 32 ++ ([10, 10] ++ rp (V 0).reverse 32) := by
  decide +kernel

theorem core_rows : ∀ t : Fin 73, rowFacts t.val := by
  decide +kernel

theorem core_steps : ∀ t : Fin 72,
    coreStep (growth t.val) (coreRow t.val) = coreRow (t.val + 1) := by
  decide +kernel

theorem outer_rows : ∀ t : Fin 73, outerFacts t.val := by
  decide +kernel

#print axioms core_initial
#print axioms core_rows
#print axioms core_steps
#print axioms outer_rows
end V3FiniteReturnBridge
