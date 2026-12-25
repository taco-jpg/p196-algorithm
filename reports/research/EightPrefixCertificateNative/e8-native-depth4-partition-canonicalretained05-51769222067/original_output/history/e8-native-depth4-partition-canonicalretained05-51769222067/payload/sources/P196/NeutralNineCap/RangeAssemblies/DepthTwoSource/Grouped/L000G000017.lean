import P196.NeutralNineCap.DepthTwoProduction.Source216384Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source217408Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source218432Count000448
import P196.NeutralNineCap.DepthTwoProduction.Source218880Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source218944Count000544
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000017

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 216384 1024 :=
  NeutralNineCap.DepthTwoProduction.Source216384Count001024.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 217408 1024 :=
  NeutralNineCap.DepthTwoProduction.Source217408Count001024.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 218432 448 :=
  NeutralNineCap.DepthTwoProduction.Source218432Count000448.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 218880 64 :=
  NeutralNineCap.DepthTwoProduction.Source218880Count000064.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 218944 544 :=
  NeutralNineCap.DepthTwoProduction.Source218944Count000544.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 216384 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 216384 1024 1024
    (leaf_000000) (leaf_000001)

private theorem join_000003_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 218880 608 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 218880 64 544
    (leaf_000003) (leaf_000004)

private theorem join_000002_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 218432 1056 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 218432 448 608
    (leaf_000002) (join_000003_000005)

private theorem join_000000_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 216384 3104 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 216384 2048 1056
    (join_000000_000002) (join_000002_000005)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 216384 3104 :=
  join_000000_000005

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000017
