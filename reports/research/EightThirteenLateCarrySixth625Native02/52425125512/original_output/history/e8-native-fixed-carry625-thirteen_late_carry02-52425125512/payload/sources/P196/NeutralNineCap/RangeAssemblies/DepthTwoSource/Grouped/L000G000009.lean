import P196.NeutralNineCap.DepthTwoProduction.Source091328Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source092352Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source093376Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source094400Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source095424Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source096448Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source097472Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source098496Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source099520Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source100544Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source101568Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source102592Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source103616Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source104640Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source105664Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source106688Count001024
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000009

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 1024 :=
  NeutralNineCap.DepthTwoProduction.Source091328Count001024.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 92352 1024 :=
  NeutralNineCap.DepthTwoProduction.Source092352Count001024.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 93376 1024 :=
  NeutralNineCap.DepthTwoProduction.Source093376Count001024.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 94400 1024 :=
  NeutralNineCap.DepthTwoProduction.Source094400Count001024.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 95424 1024 :=
  NeutralNineCap.DepthTwoProduction.Source095424Count001024.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 96448 1024 :=
  NeutralNineCap.DepthTwoProduction.Source096448Count001024.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 97472 1024 :=
  NeutralNineCap.DepthTwoProduction.Source097472Count001024.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 98496 1024 :=
  NeutralNineCap.DepthTwoProduction.Source098496Count001024.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 99520 1024 :=
  NeutralNineCap.DepthTwoProduction.Source099520Count001024.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 100544 1024 :=
  NeutralNineCap.DepthTwoProduction.Source100544Count001024.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 101568 1024 :=
  NeutralNineCap.DepthTwoProduction.Source101568Count001024.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 102592 1024 :=
  NeutralNineCap.DepthTwoProduction.Source102592Count001024.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 103616 1024 :=
  NeutralNineCap.DepthTwoProduction.Source103616Count001024.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 104640 1024 :=
  NeutralNineCap.DepthTwoProduction.Source104640Count001024.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 105664 1024 :=
  NeutralNineCap.DepthTwoProduction.Source105664Count001024.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 106688 1024 :=
  NeutralNineCap.DepthTwoProduction.Source106688Count001024.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 1024 1024
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 93376 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 93376 1024 1024
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 2048 2048
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 95424 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 95424 1024 1024
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 97472 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 97472 1024 1024
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 95424 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 95424 2048 2048
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 4096 4096
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 99520 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 99520 1024 1024
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 101568 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 101568 1024 1024
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 99520 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 99520 2048 2048
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 103616 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 103616 1024 1024
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 105664 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 105664 1024 1024
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 103616 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 103616 2048 2048
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 99520 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 99520 4096 4096
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 16384 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 8192 8192
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 16384 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000009
