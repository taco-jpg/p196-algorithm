import P196.NeutralNineCap.DepthTwoProduction.Source107712Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source108736Count000768
import P196.NeutralNineCap.DepthTwoProduction.Source109504Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source109568Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source109824Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source109888Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source110912Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source111936Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source112960Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source113984Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source115008Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source116032Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source117056Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source118080Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source119104Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source120128Count001024
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000010

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 1024 :=
  NeutralNineCap.DepthTwoProduction.Source107712Count001024.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 108736 768 :=
  NeutralNineCap.DepthTwoProduction.Source108736Count000768.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 109504 64 :=
  NeutralNineCap.DepthTwoProduction.Source109504Count000064.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 109568 256 :=
  NeutralNineCap.DepthTwoProduction.Source109568Count000256.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 109824 64 :=
  NeutralNineCap.DepthTwoProduction.Source109824Count000064.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 109888 1024 :=
  NeutralNineCap.DepthTwoProduction.Source109888Count001024.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 110912 1024 :=
  NeutralNineCap.DepthTwoProduction.Source110912Count001024.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 111936 1024 :=
  NeutralNineCap.DepthTwoProduction.Source111936Count001024.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 112960 1024 :=
  NeutralNineCap.DepthTwoProduction.Source112960Count001024.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 113984 1024 :=
  NeutralNineCap.DepthTwoProduction.Source113984Count001024.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 115008 1024 :=
  NeutralNineCap.DepthTwoProduction.Source115008Count001024.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 116032 1024 :=
  NeutralNineCap.DepthTwoProduction.Source116032Count001024.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 117056 1024 :=
  NeutralNineCap.DepthTwoProduction.Source117056Count001024.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 118080 1024 :=
  NeutralNineCap.DepthTwoProduction.Source118080Count001024.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 119104 1024 :=
  NeutralNineCap.DepthTwoProduction.Source119104Count001024.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 120128 1024 :=
  NeutralNineCap.DepthTwoProduction.Source120128Count001024.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 1792 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 1024 768
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 109504 320 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 109504 64 256
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 2112 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 1792 320
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 109824 1088 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 109824 64 1024
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 110912 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 110912 1024 1024
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 109824 3136 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 109824 1088 2048
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 5248 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 2112 3136
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 112960 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 112960 1024 1024
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 115008 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 115008 1024 1024
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 112960 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 112960 2048 2048
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 117056 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 117056 1024 1024
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 119104 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 119104 1024 1024
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 117056 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 117056 2048 2048
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 112960 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 112960 4096 4096
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 13440 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 5248 8192
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 107712 13440 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000010
