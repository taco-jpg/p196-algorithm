import P196.NeutralNineCap.DepthTwoProduction.Source003520Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source003776Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source004032Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source004288Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source004544Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source004800Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source005056Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source005312Count000128
import P196.NeutralNineCap.DepthTwoProduction.Source005440Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source005504Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source005760Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source006016Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source006272Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source006528Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source006784Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source007040Count000256
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000001

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 256 :=
  NeutralNineCap.DepthTwoProduction.Source003520Count000256.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3776 256 :=
  NeutralNineCap.DepthTwoProduction.Source003776Count000256.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 4032 256 :=
  NeutralNineCap.DepthTwoProduction.Source004032Count000256.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 4288 256 :=
  NeutralNineCap.DepthTwoProduction.Source004288Count000256.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 4544 256 :=
  NeutralNineCap.DepthTwoProduction.Source004544Count000256.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 4800 256 :=
  NeutralNineCap.DepthTwoProduction.Source004800Count000256.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5056 256 :=
  NeutralNineCap.DepthTwoProduction.Source005056Count000256.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5312 128 :=
  NeutralNineCap.DepthTwoProduction.Source005312Count000128.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5440 64 :=
  NeutralNineCap.DepthTwoProduction.Source005440Count000064.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5504 256 :=
  NeutralNineCap.DepthTwoProduction.Source005504Count000256.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5760 256 :=
  NeutralNineCap.DepthTwoProduction.Source005760Count000256.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 6016 256 :=
  NeutralNineCap.DepthTwoProduction.Source006016Count000256.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 6272 256 :=
  NeutralNineCap.DepthTwoProduction.Source006272Count000256.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 6528 256 :=
  NeutralNineCap.DepthTwoProduction.Source006528Count000256.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 6784 256 :=
  NeutralNineCap.DepthTwoProduction.Source006784Count000256.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 7040 256 :=
  NeutralNineCap.DepthTwoProduction.Source007040Count000256.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 256 256
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 4032 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 4032 256 256
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 512 512
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 4544 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 4544 256 256
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5056 384 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5056 256 128
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 4544 896 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 4544 512 384
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 1920 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 1024 896
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5440 320 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5440 64 256
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5760 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5760 256 256
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5440 832 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5440 320 512
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 6272 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 6272 256 256
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 6784 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 6784 256 256
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 6272 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 6272 512 512
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5440 1856 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 5440 832 1024
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 3776 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 1920 1856
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 3520 3776 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000001
