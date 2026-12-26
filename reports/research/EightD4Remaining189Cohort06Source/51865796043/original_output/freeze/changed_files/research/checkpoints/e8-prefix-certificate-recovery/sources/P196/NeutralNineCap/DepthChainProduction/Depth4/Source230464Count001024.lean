import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source230464Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source230592Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source230720Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source230848Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source230976Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source231104Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source231232Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source231360Count000128

/-! Typed assembly of eight independent 128-index source certificates.
The original public 1024-range theorem, universal D2 inverse parameter,
and exact production predicate are preserved. No kernel decision is made here.
This source is a source-only candidate and has not been compiled. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Source230464Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem quarter_0 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 230464 256 :=
  ValidRange.join (sourceCheck4 hI) 230464 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source230464Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source230592Count000128.valid hI)

private theorem quarter_1 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 230720 256 :=
  ValidRange.join (sourceCheck4 hI) 230720 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source230720Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source230848Count000128.valid hI)

private theorem quarter_2 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 230976 256 :=
  ValidRange.join (sourceCheck4 hI) 230976 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source230976Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source231104Count000128.valid hI)

private theorem quarter_3 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 231232 256 :=
  ValidRange.join (sourceCheck4 hI) 231232 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source231232Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source231360Count000128.valid hI)

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 230464 512 :=
  ValidRange.join (sourceCheck4 hI) 230464 256 256
    (quarter_0 hI)
    (quarter_1 hI)

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 230976 512 :=
  ValidRange.join (sourceCheck4 hI) 230976 256 256
    (quarter_2 hI)
    (quarter_3 hI)

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 230464 1024 :=
  ValidRange.join (sourceCheck4 hI) 230464 512 512 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Source230464Count001024
