import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelvePreimage

/-! A concrete bounded compatibility witness with the full phase28 predecessor
and the complete phase30/32/34/36 residual words. The two terminal-bearing
maps into B and E retain16 and10; the next scan retains4 and both actual D
ports. This is a raw word model, not a ReturningLeftCap model. No phase26
extension or exhaustive phase26 obstruction is asserted. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyThreeTwelvePreimage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyEightThirtySixHighThreeCompatibility

def earlierSource : List Nat := [1,1,11,0,11,11,1,9,6,4,12,16,16]
def earlierAligned : List Nat := [3,3,2,2,3,3,3,18,12,9,5,14,14]
def earlierTarget : List Nat := [10,6,5,4,5,6,6,12,12,2,15,10,10]
def modelS : List Nat := [12,2,15,10,10]
def modelL : List Nat := [5,6,11,2,2]
def modelP : List Nat := [10,11,8,4,4,4]
def modelV : List Nat := [1,3,17,8,8,8]
def modelB : List Nat := [11,4,11,16,16,16]
def modelF : List Nat := [2,10,3,14,14,14]
def modelE : List Nat := [5,3,4,8,10,10]
def modelZ : List Nat := [10,6,8,17,1,2]
def modelD : List Nat := [7,7,14,16,9,3]

/-- All maps use the same concrete words. The phase28 source has its actual
reverse0 / forward1 exits at inlet1; the phase36 output D has reverse0 and
forward0 exits at inlets0 and1 respectively. -/
theorem augmented_high_three_terminal_compatibility :
    bounded earlierSource ∧ bounded earlierAligned ∧ bounded earlierTarget ∧
    bounded modelS ∧ bounded modelL ∧ bounded modelP ∧ bounded modelV ∧
    bounded modelB ∧ bounded modelF ∧ bounded modelE ∧
    bounded modelZ ∧ bounded modelD ∧
    earlierTarget=[10,6,5,4,5,6,6,12]++modelS ∧
    exitCarry earlierSource.reverse 1=0 ∧ exitCarry earlierSource 1=1 ∧
    earlierAligned=aligned earlierSource 1 1 ∧
    exitCarry earlierAligned.reverse 1=0 ∧
    paddedScan earlierAligned 0 1 (7+exitCarry earlierAligned.reverse 1) 4=
      earlierTarget++[10] ∧
    exitCarry modelS.reverse 1=1 ∧ exitCarry modelS 1=1 ∧
    exitCarry modelP.reverse 0=1 ∧ exitCarry modelP 0=0 ∧
    exitCarry modelV.reverse 0=0 ∧ exitCarry modelB.reverse 1=1 ∧
    exitCarry modelE.reverse 1=0 ∧ exitCarry modelE 0=1 ∧
    exitCarry modelD.reverse 0=0 ∧ exitCarry modelD 1=0 ∧
    modelL=aligned modelS 1 1 ∧
    paddedScan modelL 0 0 (5+exitCarry modelL.reverse 0) 2=modelP ∧
    modelV=aligned modelP 0 0 ∧
    phase32AfterSecond modelV 9 1=modelB++[16] ∧
    modelF=aligned modelB 0 1 ∧
    paddedScan modelF 1 1 ((12+exitCarry modelF.reverse 1)%10) 4=modelE++[10] ∧
    modelZ=aligned modelE 0 1 ∧
    paddedScan modelZ 0 0 ((6+exitCarry modelZ.reverse 0)%10) 2=modelD++[4] ∧
    modelS.headD 0=12 ∧ exitCarry modelS.tail.reverse 1=0 ∧
    modelL.headD 0=5 ∧ modelP.headD 0=10 ∧
    exitCarry modelP.tail.reverse 0=1 ∧
    modelB.headD 0=11 ∧ exitCarry modelB.tail.reverse 1=0 ∧
    modelE.headD 0=5 ∧ modelD≠[] := by
  decide

#print axioms augmented_high_three_terminal_compatibility
end PhaseTwentyEightThirtySixHighThreeCompatibility
end UniformCapLeftTailDynamics
