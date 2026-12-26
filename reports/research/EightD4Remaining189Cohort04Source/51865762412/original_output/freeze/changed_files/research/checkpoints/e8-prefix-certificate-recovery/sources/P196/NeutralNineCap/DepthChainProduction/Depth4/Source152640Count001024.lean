import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source152640Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source152768Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source152896Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source153024Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source153152Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source153280Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source153408Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source153536Count000128

/-! Typed assembly of eight independent 128-index source certificates.
The original public 1024-range theorem, universal D2 inverse parameter,
and exact production predicate are preserved. No kernel decision is made here.
This source is a source-only candidate and has not been compiled. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Source152640Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem quarter_0 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 152640 256 :=
  ValidRange.join (sourceCheck4 hI) 152640 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source152640Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source152768Count000128.valid hI)

private theorem quarter_1 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 152896 256 :=
  ValidRange.join (sourceCheck4 hI) 152896 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source152896Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source153024Count000128.valid hI)

private theorem quarter_2 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 153152 256 :=
  ValidRange.join (sourceCheck4 hI) 153152 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source153152Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source153280Count000128.valid hI)

private theorem quarter_3 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 153408 256 :=
  ValidRange.join (sourceCheck4 hI) 153408 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source153408Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source153536Count000128.valid hI)

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 152640 512 :=
  ValidRange.join (sourceCheck4 hI) 152640 256 256
    (quarter_0 hI)
    (quarter_1 hI)

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 153152 512 :=
  ValidRange.join (sourceCheck4 hI) 153152 256 256
    (quarter_2 hI)
    (quarter_3 hI)

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 152640 1024 :=
  ValidRange.join (sourceCheck4 hI) 152640 512 512 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Source152640Count001024
