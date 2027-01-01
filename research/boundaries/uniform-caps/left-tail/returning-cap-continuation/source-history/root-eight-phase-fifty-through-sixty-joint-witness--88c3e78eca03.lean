import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThroughFiftySixJointWitness

/-! A concrete retained remainder satisfies the original50/52/54/56/58/60
maps and the stated literal terminal states. It fails original62's ending16.
No complete D504 history or actual196 occurrence is asserted.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyFiftyTwoJointBoundaryWitness PhaseFiftyThroughFiftySixJointWitness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFiftyThroughSixtyJointWitness

structure Through60Data (V W C2 D2 E2 T U : List Nat) : Prop where
  earlier : Through56Data V W C2 D2 E2
  boundedT : bounded T
  boundedU : bounded U
  imageT : bounded (aligned T 1 1)
  imageU : bounded (aligned U 1 0)
  stateE : Terminal16State (E2++[16,16]) 5
  stateT : Terminal16State (T++[10,13]) 9
  stateTtail : Terminal16State (T.tail++[10,13]) 1
  stateU : Terminal16State (U++[10]) 5
  reverseT : exitCarry T.reverse 1=1
  reverseU : exitCarry U.reverse 0=0
  map58 : paddedScan (aligned E2 0 1) 1 1
    (8+exitCarry (aligned E2 0 1).reverse 1) 4=T++[10]
  map60 : paddedScan (aligned T 1 1) 0 0
    (5+exitCarry (aligned T 1 1).reverse 0) 2=U
  head59 : T.headD 0=10

theorem joint_through60_example :
    Through60Data [8,8,9,12,13,14,17,8,18,18,18,18,13,10,8,4]
      [8,15,7,15,13,9,7,15,17,17,18,18,17,9,9,16]
      [10,8,10,8,9,9,17,6,9,9,14,16,18,16,7,0,5]
      [7,9,9,9,9,0,5,10,5,0,0,5,14,13,10,6,2,4]
      [10,14,18,18,18,9,2,2,2,2,0,2,1,18,9,5,8,12]
      [10,2,10,18,17,7,15,9,8,8,4,4,7,10,7,2,10,13]
      [6,7,7,10,15,13,8,1,8,15,15,16,14,6,6,11,6,9,10] := by
  have hV : bounded [8,8,9,12,13,14,17,8,18,18,18,18,13,10,8,4] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hW : bounded [8,15,7,15,13,9,7,15,17,17,18,18,17,9,9,16] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hC : bounded [10,8,10,8,9,9,17,6,9,9,14,16,18,16,7,0,5] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hD : bounded [7,9,9,9,9,0,5,10,5,0,0,5,14,13,10,6,2,4] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hE : bounded [10,14,18,18,18,9,2,2,2,2,0,2,1,18,9,5,8,12] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hT : bounded [10,2,10,18,17,7,15,9,8,8,4,4,7,10,7,2,10,13] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hU : bounded [6,7,7,10,15,13,8,1,8,15,15,16,14,6,6,11,6,9,10] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hI : bounded [16,17,9,5,8,10,15,18,17,18,18,18,8,1,17,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hJ : bounded [18,10,16,11,7,9,16,11,16,16,18,18,16,0,0,14] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hK : bounded [0,18,0,18,9,9,14,14,9,9,9,14,18,13,15,0,11] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hL : bounded [14,18,18,18,18,0,11,0,11,0,0,11,9,8,1,13,4,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hM : bounded [1,10,18,18,17,9,5,4,4,4,0,4,3,16,9,11,17,5] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hN : bounded [1,6,1,18,15,16,10,9,17,16,8,8,15,0,15,5,1,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hP : bounded [13,14,15,1,12,7,17,2,17,11,12,14,9,13,13,2,14,9,0] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hFV : bounded [5,3,6,6,7,7,9,18,18,18,18,18,4,6,2,2,2,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSV : Terminal16State [8,8,9,12,13,14,17,8,18,18,18,18,13,10,8,4,4,10] 3 := by
    exact ⟨[5,3,6,6,7,7,9,18,18,18,18,18,4,6,2,2,2,8],0,3,hFV,by decide,by decide,by decide⟩
  have hFW : bounded [7,17,9,5,8,1,6,9,8,9,9,9,8,1,8,8,8,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSW : Terminal16State [8,15,7,15,13,9,7,15,17,17,18,18,17,9,9,16,16,16] 1 := by
    exact ⟨[7,17,9,5,8,1,6,9,8,9,9,9,8,1,8,8,8,8],0,1,hFW,by decide,by decide,by decide⟩
  have hFC : bounded [9,18,1,7,2,7,9,16,2,7,7,9,9,7,0,0,5,5,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSC : Terminal16State [10,8,10,8,9,9,17,6,9,9,14,16,18,16,7,0,5,10,13] 0 := by
    exact ⟨[9,18,1,7,2,7,9,16,2,7,7,9,9,7,0,0,5,5,8],0,1,hFC,by decide,by decide,by decide⟩
  have hFD : bounded [0,9,0,9,0,0,5,5,0,0,0,5,9,4,6,0,2,2,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSD : Terminal16State [7,9,9,9,9,0,5,10,5,0,0,5,14,13,10,6,2,4,10] 7 := by
    exact ⟨[0,9,0,9,0,0,5,5,0,0,0,5,9,4,6,0,2,2,8],0,7,hFD,by decide,by decide,by decide⟩
  have hFE : bounded [9,9,9,9,0,2,0,2,0,0,11,9,8,1,4,4,8,8,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSE : Terminal16State [14,18,18,18,9,2,2,2,2,0,2,1,18,9,5,8,12,16,16] 5 := by
    exact ⟨[9,9,9,9,0,2,0,2,0,0,11,9,8,1,4,4,8,8,8],0,5,hFE,by decide,by decide,by decide⟩
  have hFEFull : bounded [5,9,9,9,9,0,2,0,2,0,0,11,9,8,1,4,4,8,8,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSEFull : Terminal16State [10,14,18,18,18,9,2,2,2,2,0,2,1,18,9,5,8,12,16,16] 5 := by
    exact ⟨[5,9,9,9,9,0,2,0,2,0,0,11,9,8,1,4,4,8,8,8],0,5,hFEFull,by decide,by decide,by decide⟩
  have hFTtail : bounded [1,18,18,17,9,5,4,4,4,0,4,3,7,0,2,8,5,5,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSTtail : Terminal16State [2,10,18,17,7,15,9,8,8,4,4,7,10,7,2,10,13,10,13] 1 := by
    exact ⟨[1,18,18,17,9,5,4,4,4,0,4,3,7,0,2,8,5,5,8],0,1,hFTtail,by decide,by decide,by decide⟩
  have hFT : bounded [1,1,18,18,17,9,5,4,4,4,0,4,3,7,0,2,8,5,5,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hST : Terminal16State [10,2,10,18,17,7,15,9,8,8,4,4,7,10,7,2,10,13,10,13] 9 := by
    exact ⟨[1,1,18,18,17,9,5,4,4,4,0,4,3,7,0,2,8,5,5,8],0,9,hFT,by decide,by decide,by decide⟩
  have hFU : bounded [1,6,1,9,6,7,1,0,8,7,8,8,6,0,6,5,1,8,2,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSU : Terminal16State [6,7,7,10,15,13,8,1,8,15,15,16,14,6,6,11,6,9,10,10] 5 := by
    exact ⟨[1,6,1,9,6,7,1,0,8,7,8,8,6,0,6,5,1,8,2,8],0,5,hFU,by decide,by decide,by decide⟩
  exact {
    earlier := {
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
    boundedT := hT
    boundedU := hU
    imageT := hN
    imageU := hP
    stateE := hSEFull
    stateT := hST
    stateTtail := hSTtail
    stateU := hSU
    reverseT := by decide
    reverseU := by decide
    map58 := by decide
    map60 := by decide
    head59 := by decide
  }

theorem displayed_through60_example_fails_original62 (Z : List Nat) :
    paddedScan (aligned [6,7,7,10,15,13,8,1,8,15,15,16,14,6,6,11,6,9,10] 1 0) 0 0
      (exitCarry (aligned [6,7,7,10,15,13,8,1,8,15,15,16,14,6,6,11,6,9,10] 1 0).reverse 0) 8≠Z++[16] := by
  intro h
  have hh := congrArg (fun A : List Nat => A.getLastD 0) h
  change (paddedScan (aligned [6,7,7,10,15,13,8,1,8,15,15,16,14,6,6,11,6,9,10] 1 0) 0 0
    (exitCarry (aligned [6,7,7,10,15,13,8,1,8,15,15,16,14,6,6,11,6,9,10] 1 0).reverse 0) 8).getLastD 0=(Z++[16]).getLastD 0 at hh
  have hLast :
      (paddedScan (aligned [6,7,7,10,15,13,8,1,8,15,15,16,14,6,6,11,6,9,10] 1 0) 0 0
        (exitCarry (aligned [6,7,7,10,15,13,8,1,8,15,15,16,14,6,6,11,6,9,10] 1 0).reverse 0) 8).getLastD 0=8 := by
    decide
  rw [hLast,List.getLastD_concat] at hh
  omega

#print axioms joint_through60_example
#print axioms displayed_through60_example_fails_original62
end PhaseFiftyThroughSixtyJointWitness
end UniformCapLeftTailDynamics
