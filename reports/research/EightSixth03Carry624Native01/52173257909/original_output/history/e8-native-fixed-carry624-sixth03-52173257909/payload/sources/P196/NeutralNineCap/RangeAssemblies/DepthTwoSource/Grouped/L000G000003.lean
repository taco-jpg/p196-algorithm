import P196.NeutralNineCap.DepthTwoProduction.Source011264Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source011520Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source011776Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source012032Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source012288Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source012544Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source012800Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source013056Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source013312Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source013568Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source013824Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source014080Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source014336Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source014592Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source014848Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source015104Count000256
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000003

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 256 :=
  NeutralNineCap.DepthTwoProduction.Source011264Count000256.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11520 256 :=
  NeutralNineCap.DepthTwoProduction.Source011520Count000256.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11776 256 :=
  NeutralNineCap.DepthTwoProduction.Source011776Count000256.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 12032 256 :=
  NeutralNineCap.DepthTwoProduction.Source012032Count000256.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 12288 256 :=
  NeutralNineCap.DepthTwoProduction.Source012288Count000256.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 12544 256 :=
  NeutralNineCap.DepthTwoProduction.Source012544Count000256.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 12800 256 :=
  NeutralNineCap.DepthTwoProduction.Source012800Count000256.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13056 256 :=
  NeutralNineCap.DepthTwoProduction.Source013056Count000256.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13312 256 :=
  NeutralNineCap.DepthTwoProduction.Source013312Count000256.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13568 256 :=
  NeutralNineCap.DepthTwoProduction.Source013568Count000256.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13824 256 :=
  NeutralNineCap.DepthTwoProduction.Source013824Count000256.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 14080 256 :=
  NeutralNineCap.DepthTwoProduction.Source014080Count000256.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 14336 256 :=
  NeutralNineCap.DepthTwoProduction.Source014336Count000256.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 14592 256 :=
  NeutralNineCap.DepthTwoProduction.Source014592Count000256.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 14848 256 :=
  NeutralNineCap.DepthTwoProduction.Source014848Count000256.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15104 256 :=
  NeutralNineCap.DepthTwoProduction.Source015104Count000256.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 256 256
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11776 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11776 256 256
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 512 512
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 12288 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 12288 256 256
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 12800 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 12800 256 256
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 12288 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 12288 512 512
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 1024 1024
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13312 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13312 256 256
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13824 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13824 256 256
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13312 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13312 512 512
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 14336 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 14336 256 256
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 14848 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 14848 256 256
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 14336 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 14336 512 512
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13312 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 13312 1024 1024
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 2048 2048
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 11264 4096 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000003
