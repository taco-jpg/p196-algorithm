import P196.NeutralNineCap.DepthTwoProduction.Source043264Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source044288Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source045312Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source046336Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source047360Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source048384Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source049408Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source050432Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source051456Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source052480Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source053504Count000896
import P196.NeutralNineCap.DepthTwoProduction.Source054400Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source054464Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source055488Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source056512Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source057536Count001024
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000006

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 1024 :=
  NeutralNineCap.DepthTwoProduction.Source043264Count001024.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 44288 1024 :=
  NeutralNineCap.DepthTwoProduction.Source044288Count001024.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 45312 1024 :=
  NeutralNineCap.DepthTwoProduction.Source045312Count001024.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 46336 1024 :=
  NeutralNineCap.DepthTwoProduction.Source046336Count001024.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 47360 1024 :=
  NeutralNineCap.DepthTwoProduction.Source047360Count001024.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 48384 1024 :=
  NeutralNineCap.DepthTwoProduction.Source048384Count001024.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 49408 1024 :=
  NeutralNineCap.DepthTwoProduction.Source049408Count001024.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 50432 1024 :=
  NeutralNineCap.DepthTwoProduction.Source050432Count001024.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 51456 1024 :=
  NeutralNineCap.DepthTwoProduction.Source051456Count001024.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 52480 1024 :=
  NeutralNineCap.DepthTwoProduction.Source052480Count001024.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 53504 896 :=
  NeutralNineCap.DepthTwoProduction.Source053504Count000896.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 54400 64 :=
  NeutralNineCap.DepthTwoProduction.Source054400Count000064.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 54464 1024 :=
  NeutralNineCap.DepthTwoProduction.Source054464Count001024.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 55488 1024 :=
  NeutralNineCap.DepthTwoProduction.Source055488Count001024.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 56512 1024 :=
  NeutralNineCap.DepthTwoProduction.Source056512Count001024.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 57536 1024 :=
  NeutralNineCap.DepthTwoProduction.Source057536Count001024.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 1024 1024
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 45312 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 45312 1024 1024
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 2048 2048
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 47360 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 47360 1024 1024
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 49408 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 49408 1024 1024
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 47360 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 47360 2048 2048
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 4096 4096
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 51456 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 51456 1024 1024
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 53504 960 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 53504 896 64
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 51456 3008 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 51456 2048 960
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 54464 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 54464 1024 1024
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 56512 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 56512 1024 1024
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 54464 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 54464 2048 2048
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 51456 7104 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 51456 3008 4096
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 15296 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 8192 7104
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 43264 15296 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000006
