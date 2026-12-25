import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L001G000000
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L001G000001
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 200000 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L001G000000.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 200000 19488 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L001G000001.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 219488 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 200000 19488
    (leaf_000000) (leaf_000001)

theorem full_range : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 219488 :=
  join_000000_000002

theorem full_fin :
    ∀ i : Fin 219488, NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck i.val=true :=
  ValidRange.fin NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck (full_range)

#print axioms full_range
#print axioms full_fin
end NeutralNineCap.RangeAssemblies.DepthTwoSource
