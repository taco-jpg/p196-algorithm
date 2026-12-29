import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A finite local compatibility witness for the two Q1 terminal suffixes.
It retains the same complete closing and opening word equations and Q1 ports.
It does not assert a full ReturningLeftCap trace or the later phase3 port.
No inverse family is generated or evaluated.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingOpeningJointStateCompatibility

theorem local_joint_terminal_suffixes_compatible :
    ∃ P M A Z Y : List Nat,
      bounded P ∧ bounded M ∧ bounded A ∧ bounded Z ∧ bounded Y ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned M 0 1 ∧ Z=A++[2] ∧
      Z.headD 0=8 ∧ Y.headD 0=12 ∧
      exitCarry M 0=1 ∧ exitCarry M.reverse 1=0 ∧
      paddedScan P 0 1 (5+exitCarry P.reverse 1) 4=(6::M)++[10] ∧
      N152CarrySeparation.NeutralRunInverse.aligned (6::M) 1 1++
        [exitCarry (6::M) 1+1]=13::Z ∧
      paddedScan A 1 0 (3+exitCarry A.reverse 0) 2=Y ∧
      paddedScan Z 1 0 (3+exitCarry Z.reverse 0) 2=Y++[4] ∧
      Terminal16State (M++[10,13]) 1 ∧
      exitCarry Y 1=0 ∧ exitCarry Y.reverse 0=1 ∧
      Terminal16State (Y++[10]) 4 ∧ Terminal16State (Y++[4,10]) 4 := by
  let P : List Nat := [1,3,4,7,5]
  let M : List Nat := [4,7,11,12]
  let A : List Nat := [8,15,3,6]
  let Z : List Nat := A++[2]
  let Y : List Nat := [12,14,9,9,8]
  have hP : bounded P := by simp [P,bounded]
  have hM : bounded M := by simp [M,bounded]
  have hA : bounded A := by simp [A,bounded]
  have hZ : bounded Z := by simp [Z,A,bounded]
  have hY : bounded Y := by simp [Y,bounded]
  have hPMap :
      paddedScan P 0 1 (5+exitCarry P.reverse 1) 4=(6::M)++[10] := by
    decide
  have hNew : paddedScan A 1 0 (3+exitCarry A.reverse 0) 2=Y := by decide
  have hOld : paddedScan Z 1 0 (3+exitCarry Z.reverse 0) 2=Y++[4] := by decide
  have hLState : Terminal16State (6::(M++[10,13])) 5 := by
    have hs := padded_terminal16_state P ((6::M)++[10])
      0 1 (5+exitCarry P.reverse 1) 4 5 hP
      (by decide) (by decide) (by decide)
      (Nat.add_zero (5+exitCarry P.reverse 1)) hPMap.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs
  have hTerminalM : Terminal16State (M++[10,13]) 1 :=
    terminal16_normal_step (M++[10,13]) 5 6 hLState (by decide) (by decide)
  have hShort : Terminal16State (Y++[10]) 4 :=
    padded_terminal16_state A Y 1 0 (3+exitCarry A.reverse 0) 2 4 hA
      (by decide) (by decide) (by decide)
      (Nat.add_right_comm 3 (exitCarry A.reverse 0) 1) hNew.symm
  have hLong : Terminal16State (Y++[4,10]) 4 := by
    have hs := padded_terminal16_state Z (Y++[4])
      1 0 (3+exitCarry Z.reverse 0) 2 4 hZ
      (by decide) (by decide) (by decide)
      (Nat.add_right_comm 3 (exitCarry Z.reverse 0) 1) hOld.symm
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs
  refine ⟨P,M,A,Z,Y,hP,hM,hA,hZ,hY,?_,rfl,?_,?_,?_,?_,hPMap,?_,
    hNew,hOld,hTerminalM,?_,?_,hShort,hLong⟩ <;> decide

#print axioms UniformCapLeftTailDynamics.ClosingOpeningJointStateCompatibility.local_joint_terminal_suffixes_compatible
end ClosingOpeningJointStateCompatibility
end UniformCapLeftTailDynamics
