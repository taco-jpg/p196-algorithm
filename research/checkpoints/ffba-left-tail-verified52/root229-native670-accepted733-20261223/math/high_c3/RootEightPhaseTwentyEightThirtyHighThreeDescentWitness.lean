import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelvePreimage

/-! A bounded compatibility witness for one retained high-c3 raw row.
It satisfies the complete phase30/32/34 residual cuts and both endpoint ports.
It is not a ReturningLeftCap witness. Proper suffixes do not inherit the
original six-row family or the original phase32 inlet. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThirtyThreeTwelvePreimage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyEightThirtyHighThreeDescentWitness

def modelS : List Nat := [12,2,6,15]
def modelL : List Nat := [5,5,13,11]
def modelP : List Nat := [10,10,9,6,4]
def modelV : List Nat := [1,1,9,13,8]
def modelB : List Nat := [11,2,11,3,12]
def modelF : List Nat := [2,6,2,8,5]
def modelE : List Nat := [5,8,8,10,13]

/-- The phase30 scan is written with its literal terminal2, so the witness
depends only on already accepted defining modules. -/
theorem high_three_raw_terminal_compatibility :
    bounded modelS ∧ bounded modelL ∧ bounded modelP ∧
    bounded modelV ∧ bounded modelB ∧ bounded modelF ∧ bounded modelE ∧
    exitCarry modelS.reverse 1=1 ∧ exitCarry modelS 1=1 ∧
    exitCarry modelP.reverse 0=1 ∧ exitCarry modelP 0=0 ∧
    exitCarry modelV.reverse 0=0 ∧ exitCarry modelB.reverse 1=1 ∧
    exitCarry modelE.reverse 1=0 ∧ exitCarry modelE 0=1 ∧
    modelL=aligned modelS 1 1 ∧
    paddedScan modelL 0 0 (5+exitCarry modelL.reverse 0) 2=modelP ∧
    modelV=aligned modelP 0 0 ∧
    phase32AfterSecond modelV 9 1=modelB++[16] ∧
    modelF=aligned modelB 0 1 ∧
    paddedScan modelF 1 1 ((12+exitCarry modelF.reverse 1)%10) 4=modelE++[10] ∧
    modelS.headD 0=12 ∧ exitCarry modelS.tail.reverse 1=0 ∧
    modelL.headD 0=5 ∧ modelP.headD 0=10 ∧
    exitCarry modelP.tail.reverse 0=1 ∧
    modelB.headD 0=11 ∧ exitCarry modelB.tail.reverse 1=0 ∧
    modelE.headD 0=5 := by
  decide

/-- Removing the first actual P/V cells changes the forward aligned inlet
from0 to1. Replacing it by0 gives a different complete word. -/
theorem high_three_one_cell_tail_inlet :
    modelV.tail=aligned modelP.tail 1 0 ∧
    modelV.tail≠aligned modelP.tail 0 0 := by
  decide

/-- The actual residual phase32 state is previous coefficient1/inlet0,
not the original previous coefficient9/inlet1. Both comparisons retain16. -/
theorem high_three_one_cell_phase32_cut :
    phase32AfterSecond modelV.tail 1 0=modelB.tail++[16] ∧
    phase32AfterSecond modelV.tail 9 1≠modelB.tail++[16] := by
  decide

/-- Every proper nonempty source suffix of this raw model has a head outside
the four source heads represented in the retained six-row family. -/
theorem high_three_proper_source_suffix_heads :
    ∀ k : Fin 3,
      ¬ ((modelS.drop (k.val+1)).headD 0=12 ∨
        (modelS.drop (k.val+1)).headD 0=13 ∨
        (modelS.drop (k.val+1)).headD 0=16 ∨
        (modelS.drop (k.val+1)).headD 0=17) := by
  decide

#print axioms high_three_raw_terminal_compatibility
#print axioms high_three_one_cell_tail_inlet
#print axioms high_three_one_cell_phase32_cut
#print axioms high_three_proper_source_suffix_heads
end PhaseTwentyEightThirtyHighThreeDescentWitness
end UniformCapLeftTailDynamics
