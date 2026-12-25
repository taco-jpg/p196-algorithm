import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000016
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000017
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L001G000001

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 200000 16384 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000016.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 216384 3104 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000017.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 200000 19488 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 200000 16384 3104
    (leaf_000000) (leaf_000001)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 200000 19488 :=
  join_000000_000002

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L001G000001
