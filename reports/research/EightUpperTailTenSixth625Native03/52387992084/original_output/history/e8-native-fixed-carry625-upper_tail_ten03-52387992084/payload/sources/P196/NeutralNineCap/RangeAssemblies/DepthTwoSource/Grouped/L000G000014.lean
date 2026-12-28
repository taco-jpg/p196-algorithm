import P196.NeutralNineCap.DepthTwoProduction.Source168256Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source169280Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source170304Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source171328Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source172352Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source173376Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source174400Count000960
import P196.NeutralNineCap.DepthTwoProduction.Source175360Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source175424Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source176448Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source177472Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source178496Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source179520Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source180544Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source181568Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source182592Count001024
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000014

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 1024 :=
  NeutralNineCap.DepthTwoProduction.Source168256Count001024.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 169280 1024 :=
  NeutralNineCap.DepthTwoProduction.Source169280Count001024.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 170304 1024 :=
  NeutralNineCap.DepthTwoProduction.Source170304Count001024.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 171328 1024 :=
  NeutralNineCap.DepthTwoProduction.Source171328Count001024.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 172352 1024 :=
  NeutralNineCap.DepthTwoProduction.Source172352Count001024.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 173376 1024 :=
  NeutralNineCap.DepthTwoProduction.Source173376Count001024.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 174400 960 :=
  NeutralNineCap.DepthTwoProduction.Source174400Count000960.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 175360 64 :=
  NeutralNineCap.DepthTwoProduction.Source175360Count000064.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 175424 1024 :=
  NeutralNineCap.DepthTwoProduction.Source175424Count001024.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 176448 1024 :=
  NeutralNineCap.DepthTwoProduction.Source176448Count001024.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 177472 1024 :=
  NeutralNineCap.DepthTwoProduction.Source177472Count001024.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 178496 1024 :=
  NeutralNineCap.DepthTwoProduction.Source178496Count001024.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 179520 1024 :=
  NeutralNineCap.DepthTwoProduction.Source179520Count001024.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 180544 1024 :=
  NeutralNineCap.DepthTwoProduction.Source180544Count001024.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 181568 1024 :=
  NeutralNineCap.DepthTwoProduction.Source181568Count001024.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 182592 1024 :=
  NeutralNineCap.DepthTwoProduction.Source182592Count001024.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 1024 1024
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 170304 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 170304 1024 1024
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 2048 2048
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 172352 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 172352 1024 1024
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 174400 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 174400 960 64
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 172352 3072 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 172352 2048 1024
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 7168 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 4096 3072
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 175424 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 175424 1024 1024
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 177472 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 177472 1024 1024
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 175424 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 175424 2048 2048
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 179520 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 179520 1024 1024
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 181568 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 181568 1024 1024
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 179520 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 179520 2048 2048
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 175424 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 175424 4096 4096
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 15360 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 7168 8192
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 15360 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000014
