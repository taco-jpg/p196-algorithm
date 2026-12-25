import P196.NeutralNineCap.DepthTwoProduction.Source000000Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source000064Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source000320Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source000576Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source000832Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source001088Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source001152Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source001408Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source001664Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source001920Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source002176Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source002432Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source002496Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source002752Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source003008Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source003264Count000256
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000000

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 64 :=
  NeutralNineCap.DepthTwoProduction.Source000000Count000064.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 64 256 :=
  NeutralNineCap.DepthTwoProduction.Source000064Count000256.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 320 256 :=
  NeutralNineCap.DepthTwoProduction.Source000320Count000256.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 576 256 :=
  NeutralNineCap.DepthTwoProduction.Source000576Count000256.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 832 256 :=
  NeutralNineCap.DepthTwoProduction.Source000832Count000256.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1088 64 :=
  NeutralNineCap.DepthTwoProduction.Source001088Count000064.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1152 256 :=
  NeutralNineCap.DepthTwoProduction.Source001152Count000256.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1408 256 :=
  NeutralNineCap.DepthTwoProduction.Source001408Count000256.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1664 256 :=
  NeutralNineCap.DepthTwoProduction.Source001664Count000256.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1920 256 :=
  NeutralNineCap.DepthTwoProduction.Source001920Count000256.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 2176 256 :=
  NeutralNineCap.DepthTwoProduction.Source002176Count000256.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 2432 64 :=
  NeutralNineCap.DepthTwoProduction.Source002432Count000064.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 2496 256 :=
  NeutralNineCap.DepthTwoProduction.Source002496Count000256.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 2752 256 :=
  NeutralNineCap.DepthTwoProduction.Source002752Count000256.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3008 256 :=
  NeutralNineCap.DepthTwoProduction.Source003008Count000256.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3264 256 :=
  NeutralNineCap.DepthTwoProduction.Source003264Count000256.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 320 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 64 256
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 320 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 320 256 256
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 832 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 320 512
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 832 320 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 832 256 64
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1152 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1152 256 256
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 832 832 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 832 320 512
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 1664 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 832 832
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1664 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1664 256 256
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 2176 320 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 2176 256 64
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1664 832 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1664 512 320
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 2496 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 2496 256 256
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3008 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3008 256 256
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 2496 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 2496 512 512
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1664 1856 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 1664 832 1024
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 3520 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 1664 1856
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 0 3520 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000000
