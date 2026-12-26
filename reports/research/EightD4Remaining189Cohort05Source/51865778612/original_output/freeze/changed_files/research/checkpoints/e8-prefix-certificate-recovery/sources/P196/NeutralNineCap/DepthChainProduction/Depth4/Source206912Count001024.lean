import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source206912Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207040Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207168Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207296Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207424Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207552Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207680Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207808Count000128

/-! Typed assembly of eight independent 128-index source certificates.
The original public 1024-range theorem, universal D2 inverse parameter,
and exact production predicate are preserved. No kernel decision is made here.
This source is a source-only candidate and has not been compiled. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Source206912Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem quarter_0 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 206912 256 :=
  ValidRange.join (sourceCheck4 hI) 206912 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source206912Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207040Count000128.valid hI)

private theorem quarter_1 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 207168 256 :=
  ValidRange.join (sourceCheck4 hI) 207168 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207168Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207296Count000128.valid hI)

private theorem quarter_2 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 207424 256 :=
  ValidRange.join (sourceCheck4 hI) 207424 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207424Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207552Count000128.valid hI)

private theorem quarter_3 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 207680 256 :=
  ValidRange.join (sourceCheck4 hI) 207680 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207680Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source207808Count000128.valid hI)

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 206912 512 :=
  ValidRange.join (sourceCheck4 hI) 206912 256 256
    (quarter_0 hI)
    (quarter_1 hI)

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 207424 512 :=
  ValidRange.join (sourceCheck4 hI) 207424 256 256
    (quarter_2 hI)
    (quarter_3 hI)

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 206912 1024 :=
  ValidRange.join (sourceCheck4 hI) 206912 512 512 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Source206912Count001024
