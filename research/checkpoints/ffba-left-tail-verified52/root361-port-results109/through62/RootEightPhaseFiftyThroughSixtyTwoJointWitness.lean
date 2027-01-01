import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThroughSixtyJointWitness

/-! One finite tuple satisfies the selected full50/52/54/56/58/60/62 maps
and the retained literal states. Its full64 output ends6 instead of10.
No complete ReturningLeftCap, D504, or actual196 realization is asserted.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyFiftyTwoJointBoundaryWitness PhaseFiftyThroughFiftySixJointWitness
open PhaseFiftyThroughSixtyJointWitness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
namespace PhaseFiftyThroughSixtyTwoJointWitness

structure Through62Data (V W C2 D2 E2 T U Z : List Nat) : Prop where
  earlier : Through60Data V W C2 D2 E2 T U
  boundedZ : bounded Z
  imageZ : bounded (aligned Z 1 1)
  stateZ : Terminal16State Z 0
  reverseZ : exitCarry Z.reverse 1=0
  imageReverseZ : exitCarry (aligned Z 1 1).reverse 1=1
  map62 : paddedScan (aligned U 1 0) 0 0
    (exitCarry (aligned U 1 0).reverse 0) 8=Z++[16]

theorem joint_through62_example :
    Through62Data [8,8,9,12,13,14,17,8,18,18,18,18,8,16,8,4,4]
      [8,15,7,15,13,9,7,15,17,17,18,17,17,12,11,16,16]
      [10,8,10,8,9,9,17,6,9,9,14,16,16,14,13,10,9,10]
      [7,9,9,9,9,0,5,10,5,0,0,5,10,6,9,10,2,2,4]
      [10,14,18,18,18,9,2,2,2,2,0,2,2,5,4,10,5,9,12]
      [10,2,10,18,17,7,15,9,8,8,4,4,8,5,0,10,3,2,15]
      [6,7,7,10,15,13,8,1,8,15,15,16,15,8,2,1,7,12,7,4]
      [4,9,11,7,4,10,15,10,10,10,5,8,7,10,12,6,8,10,10,14] := by
  have hV : bounded [8,8,9,12,13,14,17,8,18,18,18,18,8,16,8,4,4] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hW : bounded [8,15,7,15,13,9,7,15,17,17,18,17,17,12,11,16,16] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hC : bounded [10,8,10,8,9,9,17,6,9,9,14,16,16,14,13,10,9,10] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hD : bounded [7,9,9,9,9,0,5,10,5,0,0,5,10,6,9,10,2,2,4] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hE : bounded [10,14,18,18,18,9,2,2,2,2,0,2,2,5,4,10,5,9,12] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hT : bounded [10,2,10,18,17,7,15,9,8,8,4,4,8,5,0,10,3,2,15] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hU : bounded [6,7,7,10,15,13,8,1,8,15,15,16,15,8,2,1,7,12,7,4] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hI : bounded [16,17,9,5,8,10,15,18,17,18,18,17,18,12,17,8,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hJ : bounded [18,10,16,11,7,9,16,11,16,16,18,16,16,6,4,14,14] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hK : bounded [0,18,0,18,9,9,14,14,9,9,9,14,14,10,8,2,0,2] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hL : bounded [14,18,18,18,18,0,11,0,11,0,0,11,0,14,9,0,5,4,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hM : bounded [1,10,18,18,17,9,5,4,4,4,0,4,4,10,9,0,12,9,5] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hN : bounded [1,6,1,18,15,16,10,9,17,16,8,8,16,10,1,0,7,5,11] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hP : bounded [13,14,15,1,12,7,17,2,17,11,12,14,11,17,4,2,15,4,15,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hFV : bounded [5,3,6,6,7,7,9,18,18,18,18,18,9,6,2,2,2,2,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSV : Terminal16State [8,8,9,12,13,14,17,8,18,18,18,18,8,16,8,4,4,4,10] 3 := by
    exact ⟨[5,3,6,6,7,7,9,18,18,18,18,18,9,6,2,2,2,2,8],0,3,hFV,by decide,by decide,by decide⟩
  have hFW : bounded [7,17,9,5,8,1,6,9,8,9,9,8,9,3,8,8,8,8,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSW : Terminal16State [8,15,7,15,13,9,7,15,17,17,18,17,17,12,11,16,16,16,16] 1 := by
    exact ⟨[7,17,9,5,8,1,6,9,8,9,9,8,9,3,8,8,8,8,8],0,1,hFW,by decide,by decide,by decide⟩
  have hFC : bounded [9,18,1,7,2,7,9,16,2,7,7,9,7,7,6,4,5,5,5,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSC : Terminal16State [10,8,10,8,9,9,17,6,9,9,14,16,16,14,13,10,9,10,10,13] 0 := by
    exact ⟨[9,18,1,7,2,7,9,16,2,7,7,9,7,7,6,4,5,5,5,8],0,1,hFC,by decide,by decide,by decide⟩
  have hFD : bounded [0,9,0,9,0,0,5,5,0,0,0,5,5,1,8,2,0,2,2,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSD : Terminal16State [7,9,9,9,9,0,5,10,5,0,0,5,10,6,9,10,2,2,4,10] 7 := by
    exact ⟨[0,9,0,9,0,0,5,5,0,0,0,5,5,1,8,2,0,2,2,8],0,7,hFD,by decide,by decide,by decide⟩
  have hFE : bounded [9,9,9,9,0,2,0,2,0,0,2,0,14,9,0,5,4,8,8,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSE : Terminal16State [14,18,18,18,9,2,2,2,2,0,2,2,5,4,10,5,9,12,16,16] 5 := by
    exact ⟨[9,9,9,9,0,2,0,2,0,0,2,0,14,9,0,5,4,8,8,8],0,5,hFE,by decide,by decide,by decide⟩
  have hFEFull : bounded [5,9,9,9,9,0,2,0,2,0,0,2,0,14,9,0,5,4,8,8,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSEFull : Terminal16State [10,14,18,18,18,9,2,2,2,2,0,2,2,5,4,10,5,9,12,16,16] 5 := by
    exact ⟨[5,9,9,9,9,0,2,0,2,0,0,2,0,14,9,0,5,4,8,8,8],0,5,hFEFull,by decide,by decide,by decide⟩
  have hFTtail : bounded [1,18,18,17,9,5,4,4,4,0,4,4,10,9,0,12,9,5,5,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSTtail : Terminal16State [2,10,18,17,7,15,9,8,8,4,4,8,5,0,10,3,2,15,10,13] 1 := by
    exact ⟨[1,18,18,17,9,5,4,4,4,0,4,4,10,9,0,12,9,5,5,8],0,1,hFTtail,by decide,by decide,by decide⟩
  have hFT : bounded [1,1,18,18,17,9,5,4,4,4,0,4,4,10,9,0,12,9,5,5,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hST : Terminal16State [10,2,10,18,17,7,15,9,8,8,4,4,8,5,0,10,3,2,15,10,13] 9 := by
    exact ⟨[1,1,18,18,17,9,5,4,4,4,0,4,4,10,9,0,12,9,5,5,8],0,9,hFT,by decide,by decide,by decide⟩
  have hFU : bounded [1,6,1,9,6,7,1,0,8,7,8,8,7,1,1,0,7,5,2,2,8] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hSU : Terminal16State [6,7,7,10,15,13,8,1,8,15,15,16,15,8,2,1,7,12,7,4,10] 5 := by
    exact ⟨[1,6,1,9,6,7,1,0,8,7,8,8,7,1,1,0,7,5,2,2,8],0,5,hFU,by decide,by decide,by decide⟩
  have h60 : Through60Data [8,8,9,12,13,14,17,8,18,18,18,18,8,16,8,4,4]
      [8,15,7,15,13,9,7,15,17,17,18,17,17,12,11,16,16]
      [10,8,10,8,9,9,17,6,9,9,14,16,16,14,13,10,9,10]
      [7,9,9,9,9,0,5,10,5,0,0,5,10,6,9,10,2,2,4]
      [10,14,18,18,18,9,2,2,2,2,0,2,2,5,4,10,5,9,12]
      [10,2,10,18,17,7,15,9,8,8,4,4,8,5,0,10,3,2,15]
      [6,7,7,10,15,13,8,1,8,15,15,16,15,8,2,1,7,12,7,4] := {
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
  have hZ : bounded [4,9,11,7,4,10,15,10,10,10,5,8,7,10,12,6,8,10,10,14] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hImageZ : bounded [10,9,2,15,9,1,12,2,2,1,11,16,15,1,5,13,17,1,2,10] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hStateZ : Terminal16State [4,9,11,7,4,10,15,10,10,10,5,8,7,10,12,6,8,10,10,14] 0 := by
    exact ⟨[13,14,15,1,12,7,17,2,17,11,12,14,11,17,4,2,15,4,15,8],0,1,hP,by decide,by decide,by decide⟩
  exact {
    earlier := h60
    boundedZ := hZ
    imageZ := hImageZ
    stateZ := hStateZ
    reverseZ := by decide
    imageReverseZ := by decide
    map62 := by decide
  }


theorem displayed_through62_example_fails_original64 (A1 : List Nat) :
    paddedScan (aligned [4,9,11,7,4,10,15,10,10,10,5,8,7,10,12,6,8,10,10,14] 1 1) 1 1 0 4≠A1++[10] := by
  intro h
  have hh := congrArg (fun A : List Nat => A.getLastD 0) h
  change (paddedScan (aligned [4,9,11,7,4,10,15,10,10,10,5,8,7,10,12,6,8,10,10,14] 1 1) 1 1 0 4).getLastD 0=(A1++[10]).getLastD 0 at hh
  have hLast : (paddedScan (aligned [4,9,11,7,4,10,15,10,10,10,5,8,7,10,12,6,8,10,10,14] 1 1) 1 1 0 4).getLastD 0=6 := by
    decide
  rw [hLast,List.getLastD_concat] at hh
  omega

#print axioms joint_through62_example
#print axioms displayed_through62_example_fails_original64
end PhaseFiftyThroughSixtyTwoJointWitness
end UniformCapLeftTailDynamics
