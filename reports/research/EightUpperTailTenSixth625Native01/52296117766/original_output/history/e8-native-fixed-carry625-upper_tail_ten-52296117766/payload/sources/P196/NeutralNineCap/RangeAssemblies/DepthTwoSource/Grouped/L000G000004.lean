import P196.NeutralNineCap.DepthTwoProduction.Source015360Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source015616Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source015872Count000192
import P196.NeutralNineCap.DepthTwoProduction.Source016064Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source016128Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source016384Count000256
import P196.NeutralNineCap.DepthTwoProduction.Source016640Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source017664Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source018688Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source019712Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source020736Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source021760Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source022784Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source023808Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source024832Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source025856Count001024
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000004

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 256 :=
  NeutralNineCap.DepthTwoProduction.Source015360Count000256.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15616 256 :=
  NeutralNineCap.DepthTwoProduction.Source015616Count000256.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15872 192 :=
  NeutralNineCap.DepthTwoProduction.Source015872Count000192.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16064 64 :=
  NeutralNineCap.DepthTwoProduction.Source016064Count000064.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16128 256 :=
  NeutralNineCap.DepthTwoProduction.Source016128Count000256.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16384 256 :=
  NeutralNineCap.DepthTwoProduction.Source016384Count000256.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16640 1024 :=
  NeutralNineCap.DepthTwoProduction.Source016640Count001024.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 17664 1024 :=
  NeutralNineCap.DepthTwoProduction.Source017664Count001024.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 18688 1024 :=
  NeutralNineCap.DepthTwoProduction.Source018688Count001024.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 19712 1024 :=
  NeutralNineCap.DepthTwoProduction.Source019712Count001024.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 20736 1024 :=
  NeutralNineCap.DepthTwoProduction.Source020736Count001024.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 21760 1024 :=
  NeutralNineCap.DepthTwoProduction.Source021760Count001024.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 22784 1024 :=
  NeutralNineCap.DepthTwoProduction.Source022784Count001024.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 23808 1024 :=
  NeutralNineCap.DepthTwoProduction.Source023808Count001024.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 24832 1024 :=
  NeutralNineCap.DepthTwoProduction.Source024832Count001024.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 25856 1024 :=
  NeutralNineCap.DepthTwoProduction.Source025856Count001024.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 256 256
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15872 256 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15872 192 64
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 768 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 512 256
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16128 512 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16128 256 256
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16640 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16640 1024 1024
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16128 2560 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 16128 512 2048
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 3328 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 768 2560
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 18688 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 18688 1024 1024
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 20736 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 20736 1024 1024
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 18688 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 18688 2048 2048
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 22784 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 22784 1024 1024
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 24832 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 24832 1024 1024
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 22784 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 22784 2048 2048
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 18688 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 18688 4096 4096
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 11520 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 3328 8192
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 15360 11520 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000004
