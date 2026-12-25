import P196.NeutralNineCap.DepthTwoProduction.Source153920Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source154944Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source155968Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source156992Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source158016Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source159040Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source160064Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source161088Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source162112Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source163136Count000960
import P196.NeutralNineCap.DepthTwoProduction.Source164096Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source164160Count000960
import P196.NeutralNineCap.DepthTwoProduction.Source165120Count000064
import P196.NeutralNineCap.DepthTwoProduction.Source165184Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source166208Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source167232Count001024
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000013

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 1024 :=
  NeutralNineCap.DepthTwoProduction.Source153920Count001024.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 154944 1024 :=
  NeutralNineCap.DepthTwoProduction.Source154944Count001024.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 155968 1024 :=
  NeutralNineCap.DepthTwoProduction.Source155968Count001024.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 156992 1024 :=
  NeutralNineCap.DepthTwoProduction.Source156992Count001024.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 158016 1024 :=
  NeutralNineCap.DepthTwoProduction.Source158016Count001024.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 159040 1024 :=
  NeutralNineCap.DepthTwoProduction.Source159040Count001024.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 160064 1024 :=
  NeutralNineCap.DepthTwoProduction.Source160064Count001024.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 161088 1024 :=
  NeutralNineCap.DepthTwoProduction.Source161088Count001024.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 162112 1024 :=
  NeutralNineCap.DepthTwoProduction.Source162112Count001024.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 163136 960 :=
  NeutralNineCap.DepthTwoProduction.Source163136Count000960.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 164096 64 :=
  NeutralNineCap.DepthTwoProduction.Source164096Count000064.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 164160 960 :=
  NeutralNineCap.DepthTwoProduction.Source164160Count000960.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 165120 64 :=
  NeutralNineCap.DepthTwoProduction.Source165120Count000064.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 165184 1024 :=
  NeutralNineCap.DepthTwoProduction.Source165184Count001024.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 166208 1024 :=
  NeutralNineCap.DepthTwoProduction.Source166208Count001024.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 167232 1024 :=
  NeutralNineCap.DepthTwoProduction.Source167232Count001024.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 1024 1024
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 155968 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 155968 1024 1024
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 2048 2048
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 158016 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 158016 1024 1024
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 160064 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 160064 1024 1024
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 158016 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 158016 2048 2048
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 4096 4096
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 162112 1984 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 162112 1024 960
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 164096 1024 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 164096 64 960
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 162112 3008 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 162112 1984 1024
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 165120 1088 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 165120 64 1024
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 166208 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 166208 1024 1024
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 165120 3136 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 165120 1088 2048
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 162112 6144 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 162112 3008 3136
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 14336 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 8192 6144
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 153920 14336 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000013
