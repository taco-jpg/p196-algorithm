import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000000
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000001
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000002
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000003
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000004
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000005
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000006
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000007
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000008
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000009
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000010
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000011
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000012
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000013
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000014
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000015
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L001G000000

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 3520 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000000.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 3776 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000001.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 3968 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000002.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 4096 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000003.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 11520 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000004.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 26880 16384 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000005.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 15296 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000006.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 58560 16384 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000007.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 74944 16384 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000008.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 91328 16384 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000009.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 13440 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000010.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 16384 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000011.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 137536 16384 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000012.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 14336 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000013.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 15360 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000014.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 16384 :=
  NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000015.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 7296 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 3520 3776
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 8064 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 3968 4096
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 15360 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 7296 8064
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 27904 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 11520 16384
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 31680 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 15296 16384
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 59584 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 27904 31680
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 74944 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 15360 59584
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 74944 32768 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 74944 16384 16384
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 29824 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 13440 16384
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 74944 62592 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 74944 32768 29824
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 137536 30720 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 137536 16384 14336
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 31744 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 168256 15360 16384
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 137536 62464 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 137536 30720 31744
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 74944 125056 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 74944 62592 62464
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 200000 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 74944 125056
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 200000 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L001G000000
