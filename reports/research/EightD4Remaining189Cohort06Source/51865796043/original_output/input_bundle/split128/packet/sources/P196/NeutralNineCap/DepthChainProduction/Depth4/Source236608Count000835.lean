import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source236608Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source236736Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source236864Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source236992Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source237120Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source237248Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source237376Count000067

/-! Typed assembly of six independent 128-index source certificates and one 67-index certificate.
The original public 835-range theorem, universal D2 inverse parameter,
and exact production predicate are preserved. No kernel decision is made here.
This source is a source-only candidate and has not been compiled. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Source236608Count000835

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem quarter_0 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 236608 256 :=
  ValidRange.join (sourceCheck4 hI) 236608 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source236608Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source236736Count000128.valid hI)

private theorem quarter_1 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 236864 256 :=
  ValidRange.join (sourceCheck4 hI) 236864 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source236864Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source236992Count000128.valid hI)

private theorem quarter_2 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 237120 256 :=
  ValidRange.join (sourceCheck4 hI) 237120 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source237120Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source237248Count000128.valid hI)

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 236608 512 :=
  ValidRange.join (sourceCheck4 hI) 236608 256 256
    (quarter_0 hI)
    (quarter_1 hI)

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 237120 323 :=
  ValidRange.join (sourceCheck4 hI) 237120 256 67
    (quarter_2 hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source237376Count000067.valid hI)

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 236608 835 :=
  ValidRange.join (sourceCheck4 hI) 236608 512 323 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Source236608Count000835
