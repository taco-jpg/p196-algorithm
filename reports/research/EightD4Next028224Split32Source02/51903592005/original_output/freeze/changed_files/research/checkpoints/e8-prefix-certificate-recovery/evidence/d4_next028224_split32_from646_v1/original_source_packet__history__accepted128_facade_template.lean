import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028096Count000032
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028128Count000032
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028160Count000032
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028192Count000032

/-! Typed assembly of four independent 32-index repair certificates.
The original public 128-range theorem, universal D2 inverse parameter,
and exact production predicate are preserved. No kernel decision is made here.
This source is uncompiled; all original accepted and unstarted sources remain unchanged. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028096Count000128

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 28096 64 :=
  ValidRange.join (sourceCheck4 hI) 28096 32 32
    (NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028096Count000032.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028128Count000032.valid hI)

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 28160 64 :=
  ValidRange.join (sourceCheck4 hI) 28160 32 32
    (NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028160Count000032.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source028192Count000032.valid hI)

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 28096 128 :=
  ValidRange.join (sourceCheck4 hI) 28096 64 64 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source028096Count000128
