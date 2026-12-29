import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source120128Count000032
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source120160Count000032
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source120192Count000032
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source120224Count000032

/-! Typed assembly repairing an observed 128-index strict-build memory failure.
The original public 128-range theorem, universal D2 inverse parameter,
and exact production predicate are preserved. No kernel decision is made here.
This replacement source is uncompiled; the failed original remains immutable history. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source120128Count000128

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 120128 64 :=
  ValidRange.join (sourceCheck4 hI) 120128 32 32
    (NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source120128Count000032.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source120160Count000032.valid hI)

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 120192 64 :=
  ValidRange.join (sourceCheck4 hI) 120192 32 32
    (NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source120192Count000032.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split32V1.Source120224Count000032.valid hI)

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 120128 128 :=
  ValidRange.join (sourceCheck4 hI) 120128 64 64 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source120128Count000128
