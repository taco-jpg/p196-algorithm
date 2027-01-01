import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Concrete limitation of the joint phase50/52 remainder constraints,
including the original54 map and terminal-state witnesses.
The required original56 terminal16 still fails. No actual196 occurrence
or complete D504 instance is asserted. SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyFiftyTwoJointBoundaryWitness

structure JointOriginalRemainderData (V W C2 D2 : List Nat) : Prop where
  boundedV : bounded V
  boundedW : bounded W
  boundedC : bounded C2
  boundedD : bounded D2
  reverseV : exitCarry V.reverse 0=0
  forwardV : exitCarry V 0=0
  reverseW : exitCarry W.reverse 1=0
  forwardW : exitCarry W 1=1
  reverseC : exitCarry C2.reverse 1=1
  stateV : Terminal16State (V++[4,10]) 3
  stateW : Terminal16State (W++[16,16]) 1
  stateC : Terminal16State (C2++[10,13]) 0
  stateD : Terminal16State (D2++[10]) 7
  map50 : paddedScan (aligned V 0 0) 1 0
    (exitCarry (aligned V 0 0).reverse 0) 8=W++[16]
  head53 : C2.headD 0=9+exitCarry (aligned W 1 1).reverse 1
  map52 : paddedScan (aligned W 1 1) 0 1
    ((9+exitCarry (aligned W 1 1).reverse 1)%10) 4=C2.tail++[10]
  map54 : paddedScan (aligned C2 0 1) 1 0
    (6+exitCarry (aligned C2 0 1).reverse 0) 2=D2
  head55 : D2.headD 0=7
  reverse55tail : exitCarry D2.tail.reverse 0=0

theorem joint_original_remainder_example :
    JointOriginalRemainderData [2,16,8,4] [6,8,11,16]
      [10,3,12,11,8] [7,8,13,8,12,11] := by
  have hV : bounded [2,16,8,4] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide
  have hW : bounded [6,8,11,16] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> decide
  have hC : bounded [10,3,12,11,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide
  have hD : bounded [7,8,13,8,12,11] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hFV : bounded [9,6,2,2,2,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSV : Terminal16State ([2,16,8,4]++[4,10]) 3 := by
    exact ⟨[9,6,2,2,2,8],1,2,hFV,by decide,by decide,by decide⟩
  have hFW : bounded [5,3,8,8,8,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSW : Terminal16State ([6,8,11,16]++[16,16]) 1 := by
    exact ⟨[5,3,8,8,8,8],0,1,hFW,by decide,by decide,by decide⟩
  have hFC : bounded [9,13,8,3,5,5,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSC : Terminal16State ([10,3,12,11,8]++[10,13]) 0 := by
    exact ⟨[9,13,8,3,5,5,8],0,1,hFC,by decide,by decide,by decide⟩
  have hFD : bounded [0,8,5,3,9,2,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSD : Terminal16State ([7,8,13,8,12,11]++[10]) 7 := by
    exact ⟨[0,8,5,3,9,2,8],0,7,hFD,by decide,by decide,by decide⟩
  exact {
    boundedV := hV
    boundedW := hW
    boundedC := hC
    boundedD := hD
    reverseV := by decide
    forwardV := by decide
    reverseW := by decide
    forwardW := by decide
    reverseC := by decide
    stateV := hSV
    stateW := hSW
    stateC := hSC
    stateD := hSD
    map50 := by decide
    head53 := by decide
    map52 := by decide
    map54 := by decide
    head55 := by decide
    reverse55tail := by decide
  }

theorem displayed_example_fails_original56 (E2 : List Nat) :
    paddedScan (aligned [7,8,13,8,12,11] 0 0) 1 0
      (4+exitCarry (aligned [7,8,13,8,12,11] 0 0).reverse 0) 8≠E2++[16] := by
  intro h
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  have hLast :
      (paddedScan (aligned [7,8,13,8,12,11] 0 0) 1 0
        (4+exitCarry (aligned [7,8,13,8,12,11] 0 0).reverse 0) 8).getLastD 0=11 := by
    decide
  change (paddedScan (aligned [7,8,13,8,12,11] 0 0) 1 0
    (4+exitCarry (aligned [7,8,13,8,12,11] 0 0).reverse 0) 8).getLastD 0 =
      (E2++[16]).getLastD 0 at hh
  rw [hLast,List.getLastD_concat] at hh
  omega

#print axioms joint_original_remainder_example
#print axioms displayed_example_fails_original56
end PhaseFiftyFiftyTwoJointBoundaryWitness
end UniformCapLeftTailDynamics
