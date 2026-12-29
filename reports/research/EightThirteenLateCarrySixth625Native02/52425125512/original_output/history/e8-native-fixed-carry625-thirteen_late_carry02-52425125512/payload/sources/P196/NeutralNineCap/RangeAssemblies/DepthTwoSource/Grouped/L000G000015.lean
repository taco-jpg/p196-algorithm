import P196.NeutralNineCap.DepthTwoProduction.Source183616Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source184640Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source185664Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source186688Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source187712Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source188736Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source189760Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source190784Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source191808Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source192832Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source193856Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source194880Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source195904Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source196928Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source197952Count001024
import P196.NeutralNineCap.DepthTwoProduction.Source198976Count001024
import P196.NeutralNineCap.EightBulkDepthTwoProduction
import P196.PackedRankData

/-! Assembly of imported interval endpoints.
No finite predicate is evaluated in this module.
Generated predecessors require their own successful strict gates. -/
namespace NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000015

open P196.PackedRankData

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000

private theorem leaf_000000 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 1024 :=
  NeutralNineCap.DepthTwoProduction.Source183616Count001024.valid

private theorem leaf_000001 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 184640 1024 :=
  NeutralNineCap.DepthTwoProduction.Source184640Count001024.valid

private theorem leaf_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 185664 1024 :=
  NeutralNineCap.DepthTwoProduction.Source185664Count001024.valid

private theorem leaf_000003 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 186688 1024 :=
  NeutralNineCap.DepthTwoProduction.Source186688Count001024.valid

private theorem leaf_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 187712 1024 :=
  NeutralNineCap.DepthTwoProduction.Source187712Count001024.valid

private theorem leaf_000005 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 188736 1024 :=
  NeutralNineCap.DepthTwoProduction.Source188736Count001024.valid

private theorem leaf_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 189760 1024 :=
  NeutralNineCap.DepthTwoProduction.Source189760Count001024.valid

private theorem leaf_000007 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 190784 1024 :=
  NeutralNineCap.DepthTwoProduction.Source190784Count001024.valid

private theorem leaf_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 191808 1024 :=
  NeutralNineCap.DepthTwoProduction.Source191808Count001024.valid

private theorem leaf_000009 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 192832 1024 :=
  NeutralNineCap.DepthTwoProduction.Source192832Count001024.valid

private theorem leaf_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 193856 1024 :=
  NeutralNineCap.DepthTwoProduction.Source193856Count001024.valid

private theorem leaf_000011 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 194880 1024 :=
  NeutralNineCap.DepthTwoProduction.Source194880Count001024.valid

private theorem leaf_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 195904 1024 :=
  NeutralNineCap.DepthTwoProduction.Source195904Count001024.valid

private theorem leaf_000013 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 196928 1024 :=
  NeutralNineCap.DepthTwoProduction.Source196928Count001024.valid

private theorem leaf_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 197952 1024 :=
  NeutralNineCap.DepthTwoProduction.Source197952Count001024.valid

private theorem leaf_000015 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 198976 1024 :=
  NeutralNineCap.DepthTwoProduction.Source198976Count001024.valid

private theorem join_000000_000002 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 1024 1024
    (leaf_000000) (leaf_000001)

private theorem join_000002_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 185664 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 185664 1024 1024
    (leaf_000002) (leaf_000003)

private theorem join_000000_000004 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 2048 2048
    (join_000000_000002) (join_000002_000004)

private theorem join_000004_000006 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 187712 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 187712 1024 1024
    (leaf_000004) (leaf_000005)

private theorem join_000006_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 189760 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 189760 1024 1024
    (leaf_000006) (leaf_000007)

private theorem join_000004_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 187712 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 187712 2048 2048
    (join_000004_000006) (join_000006_000008)

private theorem join_000000_000008 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 4096 4096
    (join_000000_000004) (join_000004_000008)

private theorem join_000008_000010 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 191808 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 191808 1024 1024
    (leaf_000008) (leaf_000009)

private theorem join_000010_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 193856 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 193856 1024 1024
    (leaf_000010) (leaf_000011)

private theorem join_000008_000012 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 191808 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 191808 2048 2048
    (join_000008_000010) (join_000010_000012)

private theorem join_000012_000014 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 195904 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 195904 1024 1024
    (leaf_000012) (leaf_000013)

private theorem join_000014_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 197952 2048 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 197952 1024 1024
    (leaf_000014) (leaf_000015)

private theorem join_000012_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 195904 4096 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 195904 2048 2048
    (join_000012_000014) (join_000014_000016)

private theorem join_000008_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 191808 8192 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 191808 4096 4096
    (join_000008_000012) (join_000012_000016)

private theorem join_000000_000016 :
    ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 16384 :=
  ValidRange.join NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 8192 8192
    (join_000000_000008) (join_000008_000016)

theorem valid : ValidRange NeutralNineCap.EightBulkDepthTwoProduction.sourceCheck 183616 16384 :=
  join_000000_000016

#print axioms valid
end NeutralNineCap.RangeAssemblies.DepthTwoSource.Grouped.L000G000015
