import P196.NeutralNineCap.DepthTwoProduction.Source121152Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source122176Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source123200Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source124224Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source125248Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source126272Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source127296Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source128320Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source129344Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source130368Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source131392Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source132416Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source133440Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source134464Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source135488Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source136512Count001024
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000011

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 1024 :=
  NeutralNineCap.DepthTwoProduction.Source121152Count001024.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 122176 1024 :=
  NeutralNineCap.DepthTwoProduction.Source122176Count001024.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 123200 1024 :=
  NeutralNineCap.DepthTwoProduction.Source123200Count001024.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 124224 1024 :=
  NeutralNineCap.DepthTwoProduction.Source124224Count001024.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 125248 1024 :=
  NeutralNineCap.DepthTwoProduction.Source125248Count001024.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 126272 1024 :=
  NeutralNineCap.DepthTwoProduction.Source126272Count001024.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 127296 1024 :=
  NeutralNineCap.DepthTwoProduction.Source127296Count001024.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 128320 1024 :=
  NeutralNineCap.DepthTwoProduction.Source128320Count001024.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 129344 1024 :=
  NeutralNineCap.DepthTwoProduction.Source129344Count001024.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 130368 1024 :=
  NeutralNineCap.DepthTwoProduction.Source130368Count001024.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 131392 1024 :=
  NeutralNineCap.DepthTwoProduction.Source131392Count001024.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 132416 1024 :=
  NeutralNineCap.DepthTwoProduction.Source132416Count001024.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 133440 1024 :=
  NeutralNineCap.DepthTwoProduction.Source133440Count001024.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 134464 1024 :=
  NeutralNineCap.DepthTwoProduction.Source134464Count001024.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 135488 1024 :=
  NeutralNineCap.DepthTwoProduction.Source135488Count001024.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 136512 1024 :=
  NeutralNineCap.DepthTwoProduction.Source136512Count001024.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 1024 1024
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 123200 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 123200 1024 1024
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 2048 2048
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 125248 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 125248 1024 1024
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 127296 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 127296 1024 1024
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 125248 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 125248 2048 2048
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 4096 4096
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 129344 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 129344 1024 1024
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 131392 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 131392 1024 1024
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 129344 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 129344 2048 2048
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 133440 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 133440 1024 1024
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 135488 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 135488 1024 1024
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 133440 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 133440 2048 2048
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 129344 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 129344 4096 4096
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 16384 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 8192 8192
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 121152 16384 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000011
