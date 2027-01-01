import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFiftyTwoJointBoundaryWitness

/-! A concrete original-map remainder satisfies all retained phase50/52/54/56
conditions below, including five literal terminal-state witnesses, but fails
original58's final10. No full D504 history or actual196 occurrence is asserted.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyFiftyTwoJointBoundaryWitness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFiftyThroughFiftySixJointWitness

structure Through56Data (V W C2 D2 E2 : List Nat) : Prop where
  earlier : JointOriginalRemainderData V W C2 D2
  boundedE : bounded E2
  imageV : bounded (aligned V 0 0)
  imageW : bounded (aligned W 1 1)
  imageC : bounded (aligned C2 0 1)
  imageD : bounded (aligned D2 0 0)
  imageE : bounded (aligned E2 0 1)
  state57tail : Terminal16State (E2.tail++[16,16]) 5
  map56 : paddedScan (aligned D2 0 0) 1 0
    (4+exitCarry (aligned D2 0 0).reverse 0) 8=E2++[16]
  head57 : E2.headD 0=10
  reverse57tail : exitCarry E2.tail.reverse 1=1

theorem joint_through56_example :
    Through56Data [8,8,9,12,13,14,17,8,18,18,18,18,18,15,8,4]
      [8,15,7,15,13,9,7,15,17,17,18,18,18,11,10,16]
      [10,8,10,8,9,9,17,6,9,9,14,16,18,18,13,6,7]
      [7,9,9,9,9,0,5,10,5,0,0,5,14,18,16,11,10,8]
      [10,14,18,18,18,9,2,2,2,2,0,2,2,9,14,9,5,9] := by
  have hV : bounded [8,8,9,12,13,14,17,8,18,18,18,18,18,15,8,4] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hW : bounded [8,15,7,15,13,9,7,15,17,17,18,18,18,11,10,16] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hC : bounded [10,8,10,8,9,9,17,6,9,9,14,16,18,18,13,6,7] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hD : bounded [7,9,9,9,9,0,5,10,5,0,0,5,14,18,16,11,10,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hE : bounded [10,14,18,18,18,9,2,2,2,2,0,2,2,9,14,9,5,9] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hI : bounded [16,17,9,5,8,10,15,18,17,18,18,18,18,11,17,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hJ : bounded [18,10,16,11,7,9,16,11,16,16,18,18,18,4,2,14] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hK : bounded [0,18,0,18,9,9,14,14,9,9,9,14,18,18,7,13,15] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hL : bounded [14,18,18,18,18,0,11,0,11,0,0,11,9,18,14,4,1,17] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hM : bounded [1,10,18,18,17,9,5,4,4,4,0,4,5,9,8,9,12,9] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hFV : bounded [5,3,6,6,7,7,9,18,18,18,18,18,18,6,2,2,2,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSV : Terminal16State [8,8,9,12,13,14,17,8,18,18,18,18,18,15,8,4,4,10] 3 := by
    exact ⟨[5,3,6,6,7,7,9,18,18,18,18,18,18,6,2,2,2,8],0,3,hFV,by decide,by decide,by decide⟩
  have hFW : bounded [7,17,9,5,8,1,6,9,8,9,9,9,9,2,8,8,8,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSW : Terminal16State [8,15,7,15,13,9,7,15,17,17,18,18,18,11,10,16,16,16] 1 := by
    exact ⟨[7,17,9,5,8,1,6,9,8,9,9,9,9,2,8,8,8,8],0,1,hFW,by decide,by decide,by decide⟩
  have hFC : bounded [9,18,1,7,2,7,9,16,2,7,7,9,9,9,4,2,5,5,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSC : Terminal16State [10,8,10,8,9,9,17,6,9,9,14,16,18,18,13,6,7,10,13] 0 := by
    exact ⟨[9,18,1,7,2,7,9,16,2,7,7,9,9,9,4,2,5,5,8],0,1,hFC,by decide,by decide,by decide⟩
  have hFD : bounded [0,9,0,9,0,0,5,5,0,0,0,5,9,9,7,4,6,2,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSD : Terminal16State [7,9,9,9,9,0,5,10,5,0,0,5,14,18,16,11,10,8,10] 7 := by
    exact ⟨[0,9,0,9,0,0,5,5,0,0,0,5,9,9,7,4,6,2,8],0,7,hFD,by decide,by decide,by decide⟩
  have hFE : bounded [9,9,9,9,0,2,0,2,0,0,2,0,9,5,4,1,8,8,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSE : Terminal16State [14,18,18,18,9,2,2,2,2,0,2,2,9,14,9,5,9,16,16] 5 := by
    exact ⟨[9,9,9,9,0,2,0,2,0,0,2,0,9,5,4,1,8,8,8],0,5,hFE,by decide,by decide,by decide⟩
  exact {
    earlier := {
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
    boundedE := hE
    imageV := hI
    imageW := hJ
    imageC := hK
    imageD := hL
    imageE := hM
    state57tail := hSE
    map56 := by decide
    head57 := by decide
    reverse57tail := by decide
  }

theorem displayed_through56_example_fails_original58 (T : List Nat) :
    paddedScan (aligned [10,14,18,18,18,9,2,2,2,2,0,2,2,9,14,9,5,9] 0 1) 1 1
      (8+exitCarry (aligned [10,14,18,18,18,9,2,2,2,2,0,2,2,9,14,9,5,9] 0 1).reverse 1) 4≠T++[10] := by
  intro h
  have hh := congrArg (fun U : List Nat => U.getLastD 0) h
  change (paddedScan (aligned [10,14,18,18,18,9,2,2,2,2,0,2,2,9,14,9,5,9] 0 1) 1 1
    (8+exitCarry (aligned [10,14,18,18,18,9,2,2,2,2,0,2,2,9,14,9,5,9] 0 1).reverse 1) 4).getLastD 0=(T++[10]).getLastD 0 at hh
  have hLast :
      (paddedScan (aligned [10,14,18,18,18,9,2,2,2,2,0,2,2,9,14,9,5,9] 0 1) 1 1
        (8+exitCarry (aligned [10,14,18,18,18,9,2,2,2,2,0,2,2,9,14,9,5,9] 0 1).reverse 1) 4).getLastD 0=5 := by
    decide
  rw [hLast,List.getLastD_concat] at hh
  omega

#print axioms joint_through56_example
#print axioms displayed_through56_example_fails_original58
end PhaseFiftyThroughFiftySixJointWitness
end UniformCapLeftTailDynamics
