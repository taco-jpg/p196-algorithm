import P196.Agent124ForwardInvariant.A124W3Tree

/-! SOURCE_ONLY_UNCOMPILED. Existing invariant lookup for the four retained
B growing-source heads. Their membership supplies no exclusion or orbit
occurrence. No invariant is regenerated. -/
namespace P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenInvariantReuse
open Agent124.CodeCert Agent124.FwdW3 SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem retained_b_source_heads_mem
    (p z : Nat) (hp : p<2) (hz : z<2) :
    lookupC fset (wordCode [14,2+9*p,7+9*z]) = some 0 := by
  have pp : p=0 ∨ p=1 := by omega
  have zz : z=0 ∨ z=1 := by omega
  rcases pp with rfl | rfl <;> rcases zz with rfl | rfl
  all_goals decide

#print axioms retained_b_source_heads_mem
end P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenInvariantReuse
