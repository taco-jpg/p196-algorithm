import P196.NeutralNineCap.DepthTwoProduction.Source007296Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source007552Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source007808Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source008064Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source008320Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source008576Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source008832Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source009088Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source009344Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source009600Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source009856Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source010112Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source010368Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source010624Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source010880Count000128
import P196.NeutralNineCap.DepthTwoProduction.Source011008Count000256
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000002

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 256 :=
  NeutralNineCap.DepthTwoProduction.Source007296Count000256.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7552 256 :=
  NeutralNineCap.DepthTwoProduction.Source007552Count000256.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7808 256 :=
  NeutralNineCap.DepthTwoProduction.Source007808Count000256.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 8064 256 :=
  NeutralNineCap.DepthTwoProduction.Source008064Count000256.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 8320 256 :=
  NeutralNineCap.DepthTwoProduction.Source008320Count000256.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 8576 256 :=
  NeutralNineCap.DepthTwoProduction.Source008576Count000256.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 8832 256 :=
  NeutralNineCap.DepthTwoProduction.Source008832Count000256.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9088 256 :=
  NeutralNineCap.DepthTwoProduction.Source009088Count000256.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9344 256 :=
  NeutralNineCap.DepthTwoProduction.Source009344Count000256.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9600 256 :=
  NeutralNineCap.DepthTwoProduction.Source009600Count000256.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9856 256 :=
  NeutralNineCap.DepthTwoProduction.Source009856Count000256.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 10112 256 :=
  NeutralNineCap.DepthTwoProduction.Source010112Count000256.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 10368 256 :=
  NeutralNineCap.DepthTwoProduction.Source010368Count000256.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 10624 256 :=
  NeutralNineCap.DepthTwoProduction.Source010624Count000256.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 10880 128 :=
  NeutralNineCap.DepthTwoProduction.Source010880Count000128.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11008 256 :=
  NeutralNineCap.DepthTwoProduction.Source011008Count000256.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 256 256
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7808 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7808 256 256
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 512 512
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 8320 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 8320 256 256
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 8832 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 8832 256 256
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 8320 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 8320 512 512
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 1024 1024
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9344 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9344 256 256
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9856 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9856 256 256
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9344 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9344 512 512
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 10368 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 10368 256 256
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 10880 384 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 10880 128 256
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 10368 896 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 10368 512 384
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9344 1920 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 9344 1024 896
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 3968 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 2048 1920
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7296 3968 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000002
