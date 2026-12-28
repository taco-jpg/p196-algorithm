import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyTwoSevenSecondResidualWitness
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyTwoPrefix

/-! Compatibility boundary of the fixed c7 r=1 residual witness.
The same displayed tuple passes the determined full maps through phase32
and the full Q33 carry ports. Its next whole phase34 image ends8.
The actual parent's terminal10 requirement therefore excludes this
particular tuple. No general r=1 exclusion or ReturningLeftCap witness
is asserted. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseTwentyEightPrefix PhaseThirtyTwoPrefix
open PhaseThirtyThirtyTwoSevenSecondResidualWitness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThirtyTwoSevenSecondResidualCompatibility

abbrev residualQ29 : List Nat := [10,6,5,4,5,6,6,13,3,10,11,10]
abbrev residualQ30 : List Nat := [0,13,10,8,10,12,13,6,8,1,4,2]
abbrev residualQ31 : List Nat := [4,5,9,9,4,7,10,14,9,5,6,4]
abbrev residualQ32 : List Nat := [8,10,18,18,8,15,1,9,9,11,12,8]
abbrev residualQ33 : List Nat := [12,9,10,18,17,14,7,11,9,1,5,11]
abbrev residualQ34 : List Nat := [5,0,2,18,16,9,16,2,9,3,11,3]

theorem c7_second_r_one_determined_parent_words :
    residualQ29=10::6::5::residualT ∧
    residualQ30=0::13::10::residualU ∧
    residualQ31=4::5::9::9::4::7::10::14::residualP ∧
    residualQ32=8::10::18::18::8::15::1::9::residualV ∧
    residualQ33=12::9::10::18::17::14::7::11::residualB ∧
    residualQ30=aligned residualQ29 0 1 ∧
    exitCarry residualQ29 0=1 ∧
    exitCarry residualQ29.reverse 1=1 ∧
    exitCarry residualQ29.tail.reverse 1=0 ∧
    phase30Prefix residualQ30=6::residualQ31 ∧
    exitCarry residualQ31 0=0 ∧
    exitCarry residualQ31.reverse 0=0 ∧
    residualQ32=aligned residualQ31 0 0 ∧
    phase32Prefix residualQ32=residualQ33++[16] ∧
    exitCarry residualQ33 0=1 ∧
    exitCarry residualQ33.reverse 1=1 ∧
    residualQ34=aligned residualQ33 0 1 ∧
    exitCarry residualQ34 1=0 ∧
    exitCarry residualQ34.reverse 1=0 ∧
    phase34Prefix residualQ34=[7,5,2,11,16,7,7,9,11,12,5,5,8] := by
  decide

theorem c7_second_r_one_next34_terminal_impossible (W : List Nat)
    (hCut : phase34Prefix residualQ34=W++[10]) : False := by
  have hValue : phase34Prefix residualQ34=
      [7,5,2,11,16,7,7,9,11,12,5,5,8] := by decide
  have hWord : ([7,5,2,11,16,7,7,9,11,12,5,5,8] : List Nat)=W++[10] :=
    hValue.symm.trans hCut
  have hBad : (8:Nat)=10 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.headD_cons] using
      congrArg (fun X : List Nat => X.reverse.headD 0) hWord
  exact (by decide : (8:Nat)≠10) hBad

theorem c7_second_r_one_displayed_parent_impossible
    (Q : Nat → List Nat) (hParent : PhaseThirtyOneThirtyEightTrace Q)
    (h33 : Q 33=residualQ33) : False := by
  obtain ⟨h31,h31f,h31r,h32,h32B,h32cut,h33B,h34,h33f,h33r,h34B,
    h34cut,hRest⟩ := hParent
  have h34exact : Q 34=residualQ34 := by
    rw [h34,h33]
    rfl
  exact c7_second_r_one_next34_terminal_impossible (Q 35)
    (by simpa only [h34exact] using h34cut)

#print axioms c7_second_r_one_determined_parent_words
#print axioms c7_second_r_one_next34_terminal_impossible
#print axioms c7_second_r_one_displayed_parent_impossible

end PhaseThirtyThirtyTwoSevenSecondResidualCompatibility
end UniformCapLeftTailDynamics
