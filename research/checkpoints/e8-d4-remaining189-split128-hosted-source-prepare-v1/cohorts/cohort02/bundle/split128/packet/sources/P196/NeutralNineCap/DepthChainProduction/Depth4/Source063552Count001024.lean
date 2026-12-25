import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063552Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063680Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063808Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063936Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064064Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064192Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064320Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064448Count000128

/-! Typed assembly of eight independent 128-index source certificates.
The original public 1024-range theorem, universal D2 inverse parameter,
and exact production predicate are preserved. No kernel decision is made here.
This source is a source-only candidate and has not been compiled. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Source063552Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem quarter_0 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 63552 256 :=
  ValidRange.join (sourceCheck4 hI) 63552 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063552Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063680Count000128.valid hI)

private theorem quarter_1 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 63808 256 :=
  ValidRange.join (sourceCheck4 hI) 63808 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063808Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source063936Count000128.valid hI)

private theorem quarter_2 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 64064 256 :=
  ValidRange.join (sourceCheck4 hI) 64064 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064064Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064192Count000128.valid hI)

private theorem quarter_3 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 64320 256 :=
  ValidRange.join (sourceCheck4 hI) 64320 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064320Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source064448Count000128.valid hI)

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 63552 512 :=
  ValidRange.join (sourceCheck4 hI) 63552 256 256
    (quarter_0 hI)
    (quarter_1 hI)

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 64064 512 :=
  ValidRange.join (sourceCheck4 hI) 64064 256 256
    (quarter_2 hI)
    (quarter_3 hI)

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 63552 1024 :=
  ValidRange.join (sourceCheck4 hI) 63552 512 512 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Source063552Count001024
