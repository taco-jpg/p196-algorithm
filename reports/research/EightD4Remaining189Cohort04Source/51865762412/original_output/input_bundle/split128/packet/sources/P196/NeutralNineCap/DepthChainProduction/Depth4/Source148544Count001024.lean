import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4
import P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source148544Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source148672Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source148800Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source148928Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source149056Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source149184Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source149312Count000128
import P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source149440Count000128

/-! Typed assembly of eight independent 128-index source certificates.
The original public 1024-range theorem, universal D2 inverse parameter,
and exact production predicate are preserved. No kernel decision is made here.
This source is a source-only candidate and has not been compiled. -/
namespace NeutralNineCap.DepthChainProduction.Depth4.Source148544Count001024

open P196.PackedRankData
open NeutralNineCap.EightBulkDepthChainProduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 1000

private theorem quarter_0 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 148544 256 :=
  ValidRange.join (sourceCheck4 hI) 148544 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source148544Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source148672Count000128.valid hI)

private theorem quarter_1 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 148800 256 :=
  ValidRange.join (sourceCheck4 hI) 148800 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source148800Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source148928Count000128.valid hI)

private theorem quarter_2 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 149056 256 :=
  ValidRange.join (sourceCheck4 hI) 149056 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source149056Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source149184Count000128.valid hI)

private theorem quarter_3 (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 149312 256 :=
  ValidRange.join (sourceCheck4 hI) 149312 128 128
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source149312Count000128.valid hI)
    (NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source149440Count000128.valid hI)

private theorem left_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 148544 512 :=
  ValidRange.join (sourceCheck4 hI) 148544 256 256
    (quarter_0 hI)
    (quarter_1 hI)

private theorem right_half (hI : D2Inverse) :
    ValidRange (sourceCheck4 hI) 149056 512 :=
  ValidRange.join (sourceCheck4 hI) 149056 256 256
    (quarter_2 hI)
    (quarter_3 hI)

theorem valid (hI : D2Inverse) : ValidRange (sourceCheck4 hI) 148544 1024 :=
  ValidRange.join (sourceCheck4 hI) 148544 512 512 (left_half hI) (right_half hI)

#print axioms valid
end NeutralNineCap.DepthChainProduction.Depth4.Source148544Count001024
