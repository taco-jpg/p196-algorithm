import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060480Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060608Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060736Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060864Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060992Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061120Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061248Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061376Count000128

/-! Typed assembly of eight independent 128-index source certificates.
The original public 1024-range theorem, universal D2 inverse parameter,
and exact production predicate are preserved. No kernel decision is made here.
This source is a source-only candidate and has not been compiled. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Source060480Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem quarter_0 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 60480 256 :=
  ValidRange.join (sourceCheck4 hI) 60480 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060480Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060608Count000128.valid hI)

private theorem quarter_1 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 60736 256 :=
  ValidRange.join (sourceCheck4 hI) 60736 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060736Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060864Count000128.valid hI)

private theorem quarter_2 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 60992 256 :=
  ValidRange.join (sourceCheck4 hI) 60992 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source060992Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061120Count000128.valid hI)

private theorem quarter_3 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 61248 256 :=
  ValidRange.join (sourceCheck4 hI) 61248 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061248Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source061376Count000128.valid hI)

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 60480 512 :=
  ValidRange.join (sourceCheck4 hI) 60480 256 256
    (quarter_0 hI)
    (quarter_1 hI)

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 60992 512 :=
  ValidRange.join (sourceCheck4 hI) 60992 256 256
    (quarter_2 hI)
    (quarter_3 hI)

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 60480 1024 :=
  ValidRange.join (sourceCheck4 hI) 60480 512 512 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Source060480Count001024
