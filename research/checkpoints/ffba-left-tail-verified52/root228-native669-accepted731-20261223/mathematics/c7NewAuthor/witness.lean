import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondTailSources

/-! One explicit finite residual witness for the c7 second-row r=1 arm.
The displayed whole phase28/30/32/34/36 cuts all coexist, including
the actual H/P1 suffix relation and both zero P1 ports. This theorem
supplies only these displayed residual constraints. It makes no
ReturningLeftCap assertion or global orbit claim.
SOURCE_ONLY_UNCOMPILED; no finite search or accepted proof replay. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyThreeTwelvePreimage PhaseTwentyEightPrefix
open PhaseThirtyFourThirtySixCommonSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
open PhaseThirtyThirtyTwoSevenSecondTailSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondResidualWitness

abbrev residualD : List Nat := [3,3,2,2,3,3,3,9,13,6,5,14]
abbrev residualT : List Nat := [4,5,6,6,13,3,10,11,10]
abbrev residualU : List Nat := [8,10,12,13,6,8,1,4,2]
abbrev residualS : List Nat := [3,10,11,10]
abbrev residualL : List Nat := [8,1,4,2]
abbrev residualK : List Nat := [13,6,5,14]
abbrev residualR : List Nat := [11,10]
abbrev residualH : List Nat := [4,2]
abbrev residualA : List Nat := [6,5,14]
abbrev residualP1 : List Nat := [5,6,4]
abbrev residualP : List Nat := [9,5,6,4]
abbrev residualV : List Nat := [9,11,12,8]
abbrev residualB : List Nat := [9,1,5,11]

theorem c7_second_r_one_complete_residual_words :
    bounded residualD ∧
    bounded residualT ∧
    bounded residualU ∧
    bounded residualS ∧
    bounded residualL ∧
    bounded residualK ∧
    bounded residualR ∧
    bounded residualH ∧
    bounded residualA ∧
    bounded residualP1 ∧
    bounded residualP ∧
    bounded residualV ∧
    bounded residualB ∧
    exitCarry residualR.reverse 1=1 ∧
    exitCarry residualR 1=1 ∧
    exitCarry residualP1.reverse 0=0 ∧
    exitCarry residualP1 1=0 ∧
    exitCarry residualP.reverse 0=0 ∧
    exitCarry residualP 1=0 ∧
    exitCarry residualV.reverse 0=1 ∧
    exitCarry residualS.reverse 1=0 ∧
    exitCarry residualS 1=1 ∧
    exitCarry residualK.reverse 1=1 ∧
    exitCarry residualT.reverse 1=0 ∧
    exitCarry residualT 0=1 ∧
    residualH=aligned residualR 1 1 ∧
    residualL=aligned residualS 1 1 ∧
    residualU=aligned residualT 0 1 ∧
    residualV=aligned residualP 1 0 ∧
    residualS=3::10::residualR ∧
    residualL=8::1::residualH ∧
    residualK=13::residualA ∧
    residualP=9::residualP1 ∧
    residualT=4::5::6::6::13::residualS ∧
    residualU=8::10::12::13::6::residualL ∧
    phase36Scan residualH 0 (1+exitCarry residualH.reverse 0)=residualP1 ∧
    phase36Scan residualL 0 (6+exitCarry residualL.reverse 0)=14::residualP ∧
    phase36Scan residualU 1 (exitCarry residualU.reverse 0)=9::9::4::7::10::14::residualP ∧
    phase34Scan residualA 1 (3+exitCarry residualA.reverse 1)=(10::residualR)++[10] ∧
    phase34Scan residualK 0 0=residualS++[10] ∧
    phase28Prefix residualD=(10::6::5::residualT)++[10] ∧
    phase32AfterSecond residualV 9 0=residualB++[16] := by
  decide

theorem c7_second_r_one_complete_terminal_shape :
    C7SecondTerminalShape residualS residualL residualK residualP := by
  refine ⟨residualR,residualH,residualA,1,residualP1,?_⟩
  decide

#print axioms c7_second_r_one_complete_residual_words
#print axioms c7_second_r_one_complete_terminal_shape

end PhaseThirtyThirtyTwoSevenSecondResidualWitness
end UniformCapLeftTailDynamics
