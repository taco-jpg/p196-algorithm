import P196.N76LiteralBridge.FlatValuation
import P196.N76LiteralBridge.FrozenVectorExclusion

namespace N76LiteralBridge.FlatValuation
set_option Elab.async false
set_option maxHeartbeats 8000000

/-- The complete addressed row constraints are incompatible with the eight
original owned assignments. The same total valuation supplies every q cell,
both carry blocks, all65 output columns, and the actual227-to0 wrap.
This is a mathematical constraint contradiction, not a runtime-model proof. -/
theorem flat_owned_impossible (z : Nat → Nat)
    (hrows : FlatRows z) (hown : FlatOwned174 z) : False := by
  exact N76LiteralBridge.FrozenVector.owned_vector_impossible (decode z)
    (flat_rows_vector_rows z hrows) (flat_owned_vector z hown)

#print axioms flat_owned_impossible
end N76LiteralBridge.FlatValuation
